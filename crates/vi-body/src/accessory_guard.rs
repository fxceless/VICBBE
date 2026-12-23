//! Preserve player accessories on save reload and guard direct automatic take-offs.
//! The game's outfit requests must still run, including during mission streaming.
//!
//! Verified 1.0.2.1 `game_scarlett_master.exe` hooks (all caught live or disassembled):
//! - `0x01AD_8E10` (`REQ_ATTACH`): read-only tracking of which request IDs belong to `player_ped`.
//! - `0x0277_82F0` (`REQ_APPLY`): read-only detection of save-game outfit loads (`title+0x2772214`)
//!   so any save-loaded accessories dropped by a post-load script (`title+0x3eb92a7`) can be
//!   restored directly from what the actual game save file loaded (zero fake disk stand-ins).
//! - `0x02F7_FB70` (`RemoveItemFromPedAndInventory`): blocks automatic animation/task/interior
//!   accessory removal from `player_ped` + `CInventory` outside Wardrobe/Shop/Wheel.
//! - `0x02F7_BDC0` (`TakeOffSlotSafe`): blocks automatic slot take-off on `player_ped`.
//! - `0x01CF_4740` (`RemoveHeadphones`): blocks automatic headphone/earbud stripping on `player_ped`.
//! - `0x0277_7040` (`REQ_REMOVE`): observe successful mod removals for save restoration.
//!
//! Leave REQ_REMOVE_SLOT and REQ_REMOVE_BY_TAG unhooked (#79). The outfit builder at
//! title+0x1AD862A passes an output vector in R8 and folds AL into its commit decision.
//! A veto skips both the removal record and the request mutation. The script adapters
//! at +0x3E8F0DB and +0x3E8F19B also forward the native result to the script VM.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use crate::detour;
use crate::{rva, state};
use crate::wardrobe_naked::{self, Step, WornPiece};
use crate::wardrobe_studio;

// Verified 1.0.2.1 `game_scarlett_master.exe` `.text` bounds (`VirtualAddress = 0x1000`,
// `VirtualSize = 0x05F4_0000`). Used to distinguish vanilla game callers from mod DLL callers
// (`vi_body.dll`, `bbc_mods.dll`, `salon_plus.dll`).
const GAME_TEXT_START_RVA: usize = 0x0000_1000;
const GAME_TEXT_END_RVA: usize = 0x05F4_1000;

// Verified 1.0.2.1 `REQ_APPLY` caller RVA inside `0x142772140` (engine save-game `CInventory`
// outfit applicator queued by `0x1427718B0` -> `0x142772240`).
const RVA_SAVE_LOAD_REQ_APPLY_RET: usize = 0x0277_2214;

// Verified 1.0.2.1 prologues (zero RIP-relative instructions in displaced bytes).
const RVA_REQ_ATTACH: usize = 0x01AD_8E10;
const ENTRY_REQ_ATTACH: &[u8] = &[0x41, 0x57, 0x41, 0x56, 0x41, 0x55];

const RVA_REQ_APPLY: usize = 0x0277_82F0;
const ENTRY_REQ_APPLY: &[u8] = &[0x41, 0x56, 0x56, 0x57, 0x55];

const RVA_REMOVE_ITEM_PED_INV: usize = 0x02F7_FB70;
const ENTRY_REMOVE_ITEM_PED_INV: &[u8] = &[0x56, 0x57, 0x55, 0x53, 0x48, 0x83, 0xEC, 0x38];

const RVA_TAKE_OFF_SLOT_SAFE: usize = 0x02F7_BDC0;
const ENTRY_TAKE_OFF_SLOT_SAFE: &[u8] = &[0x56, 0x57, 0x53, 0x48, 0x83, 0xEC, 0x30];

const RVA_RM_HEADPHONES: usize = 0x01CF_4740;
const ENTRY_RM_HEADPHONES: &[u8] = &[0x41, 0x57, 0x41, 0x56, 0x56];

const RVA_REQ_REMOVE: usize = 0x0277_7040;
const ENTRY_REQ_REMOVE: &[u8] = &[0x56, 0x57, 0x53, 0x48, 0x83, 0xEC, 0x20];

const RVA_ITEM_DEF: usize = 0x0006_5FB0;

/// Grace window (ms) after Wardrobe/Shop UI activity so final commit-on-exit removals always pass.
const SHOP_EXIT_GRACE_MS: u64 = 1_500;
/// Grace window (ms) after `WeaponWheelRoot` UI activity so the player's manual Hat / Glasses /
/// Earbuds / Mask take-off animation (`0x142F7FB70` clip event tag) finishes uninterrupted.
const WHEEL_ACTION_GRACE_MS: u64 = 4_500;
/// Delay (ms) after save-load `REQ_APPLY` (`title+0x2772214`) before capturing save-loaded
/// accessories on the script thread (if no later script `REQ_APPLY` triggers immediate capture first).
const SAVE_CAPTURE_DELAY_MS: u64 = 100;
/// Post-save-load window (ms) during which dropped save-loaded accessories are restored if a
/// post-load script overwrites the outfit wholesale without calling `REQ_REMOVE*`.
const SAVE_RESTORE_WINDOW_MS: u64 = 12_000;
const SAVE_RESTORE_MAX_ATTEMPTS: u8 = 3;

#[unsafe(no_mangle)]
static VI_ACC_GUARD_ORIG_REQ_ATTACH: AtomicUsize = AtomicUsize::new(0);
#[unsafe(no_mangle)]
static VI_ACC_GUARD_ORIG_REQ_APPLY: AtomicUsize = AtomicUsize::new(0);
static ORIG_REMOVE_ITEM_PED_INV: AtomicUsize = AtomicUsize::new(0);
static ORIG_TAKE_OFF_SLOT_SAFE: AtomicUsize = AtomicUsize::new(0);
static ORIG_RM_HEADPHONES: AtomicUsize = AtomicUsize::new(0);
static ORIG_REQ_REMOVE: AtomicUsize = AtomicUsize::new(0);

/// Lock-free ring of recent `req_id`s attached to `player_ped` (stored as `req_id + 1`).
static PLAYER_REQS: [AtomicU32; 32] = [const { AtomicU32::new(0) }; 32];
static PLAYER_REQ_CURSOR: AtomicU32 = AtomicU32::new(0);

/// Timestamps (ms since init) of most recent Wardrobe/Shop and Weapon Wheel UI refreshes.
static LAST_SHOP_UI_MS: AtomicU64 = AtomicU64::new(0);
static LAST_WHEEL_UI_MS: AtomicU64 = AtomicU64::new(0);

/// Save-load capture trigger set atomically from `REQ_APPLY` (`title+0x2772214`).
static PENDING_SAVE_PED: AtomicUsize = AtomicUsize::new(0);
static PENDING_SAVE_AT_MS: AtomicU64 = AtomicU64::new(0);
static PENDING_SAVE_CAPTURED: AtomicBool = AtomicBool::new(false);

#[derive(Clone, Debug, Default)]
struct SaveLoadAccessoryState {
    ped: usize,
    captured_at_ms: u64,
    attempts: u8,
    last_attempt_ms: u64,
    pieces: Vec<WornPiece>,
}

static SAVE_LOAD_STATE: Mutex<SaveLoadAccessoryState> = Mutex::new(SaveLoadAccessoryState {
    ped: 0,
    captured_at_ms: 0,
    attempts: 0,
    last_attempt_ms: 0,
    pieces: Vec::new(),
});

unsafe extern "C" {
    fn vi_acc_guard_req_attach_stub();
    fn vi_acc_guard_req_apply_stub();
    fn vi_acc_guard_req_remove_shim();
}

std::arch::global_asm!(
    // Transparent read-only pre-call stub for REQ_ATTACH (0x01AD_8E10).
    // Preserves ALL volatile GP + XMM0..3 registers and jumps cleanly to original.
    ".p2align 4",
    ".globl vi_acc_guard_req_attach_stub",
    "vi_acc_guard_req_attach_stub:",
    "push rcx",
    "push rdx",
    "push r8",
    "push r9",
    "push rax",
    "push r10",
    "push r11",
    "sub rsp, 0x60",
    "movups [rsp + 0x20], xmm0",
    "movups [rsp + 0x30], xmm1",
    "movups [rsp + 0x40], xmm2",
    "movups [rsp + 0x50], xmm3",
    // rcx = ped (still intact), edx = req_id (still intact)
    "call {on_req_attach}",
    "movups xmm0, [rsp + 0x20]",
    "movups xmm1, [rsp + 0x30]",
    "movups xmm2, [rsp + 0x40]",
    "movups xmm3, [rsp + 0x50]",
    "add rsp, 0x60",
    "pop r11",
    "pop r10",
    "pop rax",
    "pop r9",
    "pop r8",
    "pop rdx",
    "pop rcx",
    "jmp qword ptr [rip + VI_ACC_GUARD_ORIG_REQ_ATTACH]",

    // Transparent read-only pre-call stub for REQ_APPLY (0x0277_82F0).
    // Stack layout after 7 pushes + sub rsp, 0x60:
    //   [rsp + 0x98] = caller return address (7*8 = 0x38, 0x38 + 0x60 = 0x98).
    ".p2align 4",
    ".globl vi_acc_guard_req_apply_stub",
    "vi_acc_guard_req_apply_stub:",
    "push rcx",
    "push rdx",
    "push r8",
    "push r9",
    "push rax",
    "push r10",
    "push r11",
    "sub rsp, 0x60",
    "movups [rsp + 0x20], xmm0",
    "movups [rsp + 0x30], xmm1",
    "movups [rsp + 0x40], xmm2",
    "movups [rsp + 0x50], xmm3",
    // rcx = ped, edx = req_id, r8 = caller return address
    "mov r8, [rsp + 0x98]",
    "call {on_req_apply}",
    "movups xmm0, [rsp + 0x20]",
    "movups xmm1, [rsp + 0x30]",
    "movups xmm2, [rsp + 0x40]",
    "movups xmm3, [rsp + 0x50]",
    "add rsp, 0x60",
    "pop r11",
    "pop r10",
    "pop rax",
    "pop r9",
    "pop r8",
    "pop rdx",
    "pop rcx",
    "jmp qword ptr [rip + VI_ACC_GUARD_ORIG_REQ_APPLY]",

    // REQ_REMOVE(ecx, edx) does not read r8. Pass the caller's return address there.
    ".p2align 4",
    ".globl vi_acc_guard_req_remove_shim",
    "vi_acc_guard_req_remove_shim:",
    "mov r8, [rsp]",
    "jmp {hook_req_remove}",

    on_req_attach = sym on_req_attach_cb,
    on_req_apply = sym on_req_apply_cb,
    hook_req_remove = sym hook_req_remove,
);

/// Verified wearable accessory / headwear / eyewear / jewelry slots that the base game strips
/// automatically in safehouses, interiors, vehicles, animations, or post-reload scripts.
///
/// NEVER includes clothing (shirts/pants/shoes/underwear), body/skin/head, hair, nails,
/// piercings, or tattoos.
#[inline]
pub(crate) fn is_protected_accessory_slot(slot: u32) -> bool {
    matches!(
        slot,
        0xBCC9_A791 // Headphones / Earbuds
            | 0x45A9_7776 // Earbuds (headphonesinner)
            | 0xB2AD_C02D // Over-ear Headphones (headphonesover)
            | 0xA6AD_4665 // Earpieces
            | 0xD49A_5421 // Shades / Sunglasses
            | 0x05CB_9F45 // Glasses
            | 0xAA76_2282 // Specs / Eyeglasses
            | 0x9925_C067 // Hats
            | 0x7505_EF42 // Masks
            | 0xB8F8_D0AE // Bandanas
            | 0x284F_1925 // Necklaces
            | 0xE42F_A6F7 // Bracelets
            | 0x7FE8_4E9E // Watches
            | 0x7939_AA29 // Rings
            | 0x2A22_B906 // Scarves
            | 0xEABE_0032 // Gloves
            | 0xC612_EE21 // Anklets
            | 0x5FC2_9285 // Neckwear (ties/bowties)
            | 0x6BC9_3976 // Bags / Backpacks
            | 0xA6D1_34C6 // Belts
    )
}

#[inline]
fn is_game_text_caller(ret_addr: usize, base: usize) -> bool {
    base != 0
        && ret_addr >= base + GAME_TEXT_START_RVA
        && ret_addr < base + GAME_TEXT_END_RVA
}

#[inline]
fn is_player_menu_editing_at(
    in_wardrobe: bool,
    active_shop_cat: u32,
    last_shop_ui_ms: u64,
    last_wheel_ui_ms: u64,
    now_ms: u64,
) -> bool {
    if in_wardrobe || active_shop_cat != 0 {
        return true;
    }
    if last_shop_ui_ms != 0 && now_ms.saturating_sub(last_shop_ui_ms) <= SHOP_EXIT_GRACE_MS {
        return true;
    }
    if last_wheel_ui_ms != 0 && now_ms.saturating_sub(last_wheel_ui_ms) <= WHEEL_ACTION_GRACE_MS {
        return true;
    }
    false
}

fn is_player_menu_editing(now_ms: u64) -> bool {
    is_player_menu_editing_at(
        wardrobe_studio::in_wardrobe(),
        wardrobe_studio::active_shop_catalog(),
        LAST_SHOP_UI_MS.load(Ordering::Acquire),
        LAST_WHEEL_UI_MS.load(Ordering::Acquire),
        now_ms,
    )
}

/// Called from `wardrobe_studio::on_ui_event_cb` whenever `SHOP_ROOT` (`0x37A2_5411`) updates.
pub(crate) fn note_shop_ui() {
    LAST_SHOP_UI_MS.store(crate::now_ms(), Ordering::Release);
    clear_save_load_restore("shop_ui");
}

/// True while any native `SHOP_ROOT` UI (tattoo parlor, salon, clothing store, wardrobe) is active.
pub(crate) fn is_shop_ui_active(now_ms: u64) -> bool {
    let t = LAST_SHOP_UI_MS.load(Ordering::Acquire);
    t != 0 && now_ms.saturating_sub(t) <= SHOP_EXIT_GRACE_MS
}

/// Called from `wardrobe_studio::on_ui_event_cb` whenever `WeaponWheelRoot` (`0xAAE9_639C`) updates.
/// Ignores HUD initialization bursts within 2.5 s of a save-load `REQ_APPLY` (`title+0x2772214`)
/// so load-screen HUD setup never spoofs an intentional Weapon Wheel action.
pub(crate) fn note_weapon_wheel_ui() {
    let now = crate::now_ms();
    let save_at = PENDING_SAVE_AT_MS.load(Ordering::Acquire);
    if save_at != 0 && now.saturating_sub(save_at) < 2_500 {
        return;
    }
    LAST_WHEEL_UI_MS.store(now, Ordering::Release);
    clear_save_load_restore("weapon_wheel_ui");
}

fn clear_save_load_restore(reason: &str) {
    if let Ok(mut st) = SAVE_LOAD_STATE.try_lock() {
        if !st.pieces.is_empty() {
            tracing::info!(
                "vi_body [acc_guard]: cleared {} save-load accessory restore item(s) ({reason})",
                st.pieces.len()
            );
            st.pieces.clear();
            st.ped = 0;
        }
    }
}

fn prune_save_load_item(item_hash: u32) {
    if let Ok(mut st) = SAVE_LOAD_STATE.try_lock() {
        st.pieces.retain(|p| p.item != item_hash);
    }
}

fn record_player_req(req_id: u32) {
    if (req_id as u16) == 0xFFFF {
        return;
    }
    let idx = (PLAYER_REQ_CURSOR.fetch_add(1, Ordering::Relaxed) as usize) & 31;
    PLAYER_REQS[idx].store(req_id.wrapping_add(1), Ordering::Release);
}

fn is_player_req(req_id: u32) -> bool {
    if (req_id as u16) == 0xFFFF {
        return false;
    }
    let want = req_id.wrapping_add(1);
    PLAYER_REQS.iter().any(|a| a.load(Ordering::Acquire) == want)
}

fn resolve_item_slot(item_hash: u32, player_ped: usize) -> Option<u32> {
    if item_hash == 0 {
        return None;
    }
    if player_ped != 0 {
        for p in wardrobe_naked::worn_pieces(player_ped) {
            if p.item == item_hash && p.slot != 0 {
                return Some(p.slot);
            }
        }
    }
    let b = rva::base();
    if b != 0 {
        let f: extern "win64" fn(u32, u32) -> usize =
            unsafe { std::mem::transmute(b + RVA_ITEM_DEF) };
        let mut def = f(0, item_hash);
        if def == 0 {
            def = f(1, item_hash);
        }
        if rva::is_valid_ptr(def) {
            if let Some(slot) = unsafe { rva::rd::<u32>(def + 0x18) } {
                if slot != 0 {
                    return Some(slot);
                }
            }
        }
    }
    None
}

fn capture_save_loaded_accessories(ped: usize, now_ms: u64, trigger: &str) {
    if PENDING_SAVE_CAPTURED.swap(true, Ordering::AcqRel) {
        return;
    }
    let pieces: Vec<WornPiece> = wardrobe_naked::worn_pieces(ped)
        .into_iter()
        .filter(|p| p.item != 0 && is_protected_accessory_slot(p.slot))
        .collect();
    if let Ok(mut st) = SAVE_LOAD_STATE.try_lock() {
        st.ped = ped;
        st.captured_at_ms = now_ms;
        st.attempts = 0;
        st.last_attempt_ms = 0;
        st.pieces = pieces.clone();
    }
    if !pieces.is_empty() {
        let list: Vec<String> = pieces
            .iter()
            .map(|p| format!("{:#010x}:{:#010x}", p.slot, p.item))
            .collect();
        tracing::info!(
            "vi_body [acc_guard]: captured {} save-loaded accessory piece(s) for ped={:#x} via {trigger}: [{}]",
            pieces.len(),
            ped,
            list.join(", ")
        );
    }
}

extern "win64" fn on_req_attach_cb(ped: usize, req_id: u32) {
    crate::live_preview::attached(ped, req_id);
    if state::is_enabled() && ped != 0 && rva::local_player_ped() == Some(ped) {
        record_player_req(req_id);
    }
}

extern "win64" fn on_req_apply_cb(ped: usize, req_id: u32, ret_addr: usize) {
    crate::live_preview::trace_apply(ped, req_id, ret_addr);
    if !state::is_enabled() || ped == 0 || rva::local_player_ped() != Some(ped) {
        return;
    }
    let b = rva::base();
    if b == 0 {
        return;
    }
    let now = crate::now_ms();
    if ret_addr == b + RVA_SAVE_LOAD_REQ_APPLY_RET {
        // Engine's save-game `CInventory` outfit loader (`0x1427718B0` -> `0x142772214`) is about
        // to dress `player_ped` with the real saved outfit. Arm capture for right after it finishes.
        PENDING_SAVE_PED.store(ped, Ordering::Release);
        PENDING_SAVE_AT_MS.store(now, Ordering::Release);
        PENDING_SAVE_CAPTURED.store(false, Ordering::Release);
        if let Ok(mut st) = SAVE_LOAD_STATE.try_lock() {
            st.pieces.clear();
            st.ped = ped;
            st.attempts = 0;
        }
    } else if PENDING_SAVE_PED.load(Ordering::Acquire) == ped
        && !PENDING_SAVE_CAPTURED.load(Ordering::Acquire)
        && is_game_text_caller(ret_addr, b)
    {
        // A vanilla post-load script (`0x3eb92a7` / `req=0x10044`, etc.) is about to apply onto
        // `player_ped` before our 60Hz tick captured. Snapshot the save-loaded accessories right
        // now BEFORE `orig` overwrites them!
        capture_save_loaded_accessories(ped, now, "pre_post_load_script");
    }
}

fn guard_direct_takeoff(ped: usize) -> bool {
    state::is_enabled()
        && ped != 0
        && rva::local_player_ped() == Some(ped)
        && !is_player_menu_editing(crate::now_ms())
}

extern "win64" fn hook_remove_item_ped_inv(ped: usize, item_hash: u32, extra: usize) {
    if guard_direct_takeoff(ped) {
        if let Some(slot) = resolve_item_slot(item_hash, ped) {
            if is_protected_accessory_slot(slot) {
                tracing::info!(
                    "vi_body [acc_guard]: blocked auto-remove RemoveItemPedInv ped={ped:#x} item={item_hash:#010x} slot={slot:#010x}"
                );
                return;
            }
        }
    }
    let orig = ORIG_REMOVE_ITEM_PED_INV.load(Ordering::Acquire);
    if orig != 0 {
        let f: extern "win64" fn(usize, u32, usize) = unsafe { std::mem::transmute(orig) };
        f(ped, item_hash, extra);
    }
}

extern "win64" fn hook_take_off_slot_safe(ped: usize, slot_hash: u32) {
    if is_protected_accessory_slot(slot_hash) && guard_direct_takeoff(ped) {
        tracing::info!(
            "vi_body [acc_guard]: blocked auto-remove TakeOffSlotSafe ped={ped:#x} slot={slot_hash:#010x}"
        );
        return;
    }
    let orig = ORIG_TAKE_OFF_SLOT_SAFE.load(Ordering::Acquire);
    if orig != 0 {
        let f: extern "win64" fn(usize, u32) = unsafe { std::mem::transmute(orig) };
        f(ped, slot_hash);
    }
}

extern "win64" fn hook_rm_headphones(ped: usize, arg2: usize) {
    if guard_direct_takeoff(ped) {
        tracing::info!(
            "vi_body [acc_guard]: blocked auto-remove RemoveHeadphones ped={ped:#x}"
        );
        return;
    }
    let orig = ORIG_RM_HEADPHONES.load(Ordering::Acquire);
    if orig != 0 {
        let f: extern "win64" fn(usize, usize) = unsafe { std::mem::transmute(orig) };
        f(ped, arg2);
    }
}

fn observe_removal(
    result: u8,
    ret_addr: usize,
    base: usize,
    player_request: impl FnOnce() -> bool,
    prune: impl FnOnce(),
) -> u8 {
    // Only a successful strip by another mod cancels the pending save restoration.
    // Keep game scripts out of the player request lookup and the restore lock.
    if result != 0 && !is_game_text_caller(ret_addr, base) && player_request() {
        prune();
    }
    result
}

extern "win64" fn hook_req_remove(item_hash: u32, req_id: u32, ret_addr: usize) -> u8 {
    let orig = ORIG_REQ_REMOVE.load(Ordering::Acquire);
    if orig == 0 {
        return 0;
    }
    let remove: extern "win64" fn(u32, u32) -> u8 = unsafe { std::mem::transmute(orig) };
    observe_removal(
        remove(item_hash, req_id),
        ret_addr,
        rva::base(),
        || state::is_enabled() && is_player_req(req_id),
        || prune_save_load_item(item_hash),
    )
}

/// Runs at 60 Hz on the script thread (`hook_scr_update_all`).
/// Finishes capturing save-loaded accessories ~100ms after `title+0x2772214` (if not already
/// captured by a faster post-load script) and expires stale restore windows.
pub(crate) fn tick(now_ms: u64) {
    if !state::is_enabled() {
        PENDING_SAVE_PED.store(0, Ordering::Release);
        PENDING_SAVE_AT_MS.store(0, Ordering::Release);
        clear_save_load_restore("disabled");
        return;
    }
    if is_player_menu_editing(now_ms) {
        clear_save_load_restore("menu_editing");
        return;
    }
    let pend_ped = PENDING_SAVE_PED.load(Ordering::Acquire);
    if pend_ped != 0 && !PENDING_SAVE_CAPTURED.load(Ordering::Acquire) {
        let at = PENDING_SAVE_AT_MS.load(Ordering::Acquire);
        if now_ms.saturating_sub(at) >= SAVE_CAPTURE_DELAY_MS {
            if rva::local_player_ped() == Some(pend_ped) {
                capture_save_loaded_accessories(pend_ped, now_ms, "tick_after_save_load");
            } else {
                PENDING_SAVE_PED.store(0, Ordering::Release);
            }
        }
    }
    if let Ok(mut st) = SAVE_LOAD_STATE.try_lock() {
        if !st.pieces.is_empty()
            && (now_ms.saturating_sub(st.captured_at_ms) > SAVE_RESTORE_WINDOW_MS
                || st.attempts >= SAVE_RESTORE_MAX_ATTEMPTS)
        {
            st.pieces.clear();
            st.ped = 0;
        }
    }
}

pub(crate) fn has_pending_post_reload_restore(ped: usize, now_ms: u64) -> bool {
    if !state::is_enabled() || ped == 0 || is_player_menu_editing(now_ms) {
        return false;
    }
    let Ok(st) = SAVE_LOAD_STATE.try_lock() else {
        return false;
    };
    st.ped == ped
        && !st.pieces.is_empty()
        && st.attempts < SAVE_RESTORE_MAX_ATTEMPTS
        && now_ms.saturating_sub(st.captured_at_ms) <= SAVE_RESTORE_WINDOW_MS
        && now_ms.saturating_sub(st.last_attempt_ms) >= 450
}

fn compute_post_reload_restore_steps(
    saved_pieces: &[WornPiece],
    cur_worn: &[WornPiece],
) -> Vec<Step> {
    let mut out = Vec::new();
    for sp in saved_pieces {
        if sp.item == 0 || !is_protected_accessory_slot(sp.slot) {
            continue;
        }
        // Only restore if that exact accessory slot is now empty (never clobber an explicit
        // replacement item the player or outfit placed in the same slot).
        let slot_occupied = cur_worn.iter().any(|w| w.slot == sp.slot);
        if !slot_occupied {
            let variant = if sp.variant != 0 {
                sp.variant
            } else {
                wardrobe_naked::BASE_VARIANT
            };
            out.push(Step {
                item: sp.item,
                variant,
                add: true,
            });
        }
    }
    out
}

pub(crate) fn build_post_reload_restore_steps(
    ped: usize,
    cur_worn: &[WornPiece],
    now_ms: u64,
) -> Vec<Step> {
    if !has_pending_post_reload_restore(ped, now_ms) {
        return Vec::new();
    }
    let Ok(st) = SAVE_LOAD_STATE.try_lock() else {
        return Vec::new();
    };
    if st.ped != ped || st.pieces.is_empty() {
        return Vec::new();
    }
    let steps = compute_post_reload_restore_steps(&st.pieces, cur_worn);
    if !steps.is_empty() {
        let items: Vec<String> = steps
            .iter()
            .map(|s| format!("{:#010x}:{:#010x}", s.item, s.variant))
            .collect();
        tracing::info!(
            "vi_body [acc_guard]: restoring {} save-loaded accessory piece(s) dropped by post-load script: [{}]",
            steps.len(),
            items.join(", ")
        );
    }
    steps
}

pub(crate) fn mark_post_reload_restore_attempted(now_ms: u64) {
    if let Ok(mut st) = SAVE_LOAD_STATE.try_lock() {
        st.attempts = st.attempts.saturating_add(1);
        st.last_attempt_ms = now_ms;
    }
}

type Hook = (&'static str, usize, &'static [u8], usize, &'static AtomicUsize);

fn accessory_hooks() -> [Hook; 6] {
    [
        (
            "REQ_ATTACH",
            RVA_REQ_ATTACH,
            ENTRY_REQ_ATTACH,
            vi_acc_guard_req_attach_stub as *const () as usize,
            &VI_ACC_GUARD_ORIG_REQ_ATTACH,
        ),
        (
            "REQ_APPLY",
            RVA_REQ_APPLY,
            ENTRY_REQ_APPLY,
            vi_acc_guard_req_apply_stub as *const () as usize,
            &VI_ACC_GUARD_ORIG_REQ_APPLY,
        ),
        (
            "RemoveItemPedInv",
            RVA_REMOVE_ITEM_PED_INV,
            ENTRY_REMOVE_ITEM_PED_INV,
            hook_remove_item_ped_inv as *const () as usize,
            &ORIG_REMOVE_ITEM_PED_INV,
        ),
        (
            "TakeOffSlotSafe",
            RVA_TAKE_OFF_SLOT_SAFE,
            ENTRY_TAKE_OFF_SLOT_SAFE,
            hook_take_off_slot_safe as *const () as usize,
            &ORIG_TAKE_OFF_SLOT_SAFE,
        ),
        (
            "RemoveHeadphones",
            RVA_RM_HEADPHONES,
            ENTRY_RM_HEADPHONES,
            hook_rm_headphones as *const () as usize,
            &ORIG_RM_HEADPHONES,
        ),
        (
            "REQ_REMOVE",
            RVA_REQ_REMOVE,
            ENTRY_REQ_REMOVE,
            vi_acc_guard_req_remove_shim as *const () as usize,
            &ORIG_REQ_REMOVE,
        ),
    ]
}

pub fn install(base: usize) {
    let hooks = accessory_hooks();
    let mut placed = 0usize;
    for &(name, rva_off, entry, target, orig) in &hooks {
        match unsafe { detour::detour_or_chain(base + rva_off, entry, &[], target, orig) } {
            Ok(mode) => {
                placed += 1;
                tracing::info!("vi_body [acc_guard]: hooked {name} (+{rva_off:#x}) [{mode}]");
            }
            Err(e) => {
                tracing::warn!("vi_body [acc_guard]: failed to hook {name} (+{rva_off:#x}): {e}");
            }
        }
    }
    tracing::info!(
        "vi_body [acc_guard]: {placed}/{} hooks active, native outfit slot/tag removals untouched",
        hooks.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn engine_owns_slot_and_tag_removals() {
        let hooks = accessory_hooks();
        for native in [0x01AD_8AB0, 0x027A_4A80] {
            assert!(!hooks.iter().any(|h| h.1 == native));
        }
        // Preserve the hooks used by live previews and save reloads.
        for required in [RVA_REQ_ATTACH, RVA_REQ_APPLY, RVA_REQ_REMOVE] {
            assert_eq!(hooks.iter().filter(|h| h.1 == required).count(), 1);
        }
    }

    #[test]
    fn script_removals_return_the_native_result_without_consulting_the_guard() {
        let base = 0x1_4000_0000;
        for result in [0, 1, 0xff] {
            let observed = observe_removal(
                result,
                base + 0x03E8_F0DB,
                base,
                || panic!("script entered accessory lookup"),
                || panic!("script altered pending restoration"),
            );
            assert_eq!(observed, result);
        }
    }

    #[test]
    fn only_successful_manual_player_removals_cancel_restore() {
        let base = 0x1_4000_0000;
        for (result, player, expected) in [(0, true, false), (1, false, false), (1, true, true)] {
            let mut pruned = false;
            let observed = observe_removal(
                result,
                base + 0x0B1A_2974,
                base,
                || player,
                || pruned = true,
            );
            assert_eq!(observed, result);
            assert_eq!(pruned, expected);
        }
    }

    #[test]
    fn protected_accessory_slots_include_earbuds_and_glasses_only() {
        assert!(is_protected_accessory_slot(0xBCC9_A791)); // Earbuds / Headphones
        assert!(is_protected_accessory_slot(0x45A9_7776)); // Earbuds inner
        assert!(is_protected_accessory_slot(0xD49A_5421)); // Shades
        assert!(is_protected_accessory_slot(0x05CB_9F45)); // Glasses
        assert!(is_protected_accessory_slot(0xAA76_2282)); // Specs
        assert!(is_protected_accessory_slot(0x284F_1925)); // Necklaces
        assert!(is_protected_accessory_slot(0x9925_C067)); // Hats
        // Clothing & body/grooming slots must NOT be in this list.
        assert!(!is_protected_accessory_slot(0xB717_4333)); // T-Shirts
        assert!(!is_protected_accessory_slot(0x1D4C_528A)); // Pants
        assert!(!is_protected_accessory_slot(0xD7C6_BADD)); // Shoes
        assert!(!is_protected_accessory_slot(0x864B_03AE)); // Hair
        assert!(!is_protected_accessory_slot(0x0F53_3482)); // Piercings
    }

    #[test]
    fn game_text_caller_excludes_mod_dlls() {
        let base = 0x7FF9_6876_0000usize;
        assert!(is_game_text_caller(base + 0x03E8_F0DB, base));
        assert!(is_game_text_caller(base + 0x02F7_BF0F, base));
        // vi_body.dll loaded at +0x0B1A_2974 is OUTSIDE .text (0x05F4_1000).
        assert!(!is_game_text_caller(base + 0x0B1A_2974, base));
        // salon_plus.dll loaded far away.
        assert!(!is_game_text_caller(0x7FFA_38A7_122F, base));
        assert!(!is_game_text_caller(base + 0x100, base));
    }

    #[test]
    fn menu_editing_respects_wardrobe_and_wheel_grace_windows() {
        assert!(is_player_menu_editing_at(true, 0, 0, 0, 10_000));
        assert!(is_player_menu_editing_at(false, 0x1234, 0, 0, 10_000));
        assert!(is_player_menu_editing_at(false, 0, 9_000, 0, 10_000)); // 1.0s after shop
        assert!(!is_player_menu_editing_at(false, 0, 8_000, 0, 10_000)); // 2.0s after shop
        assert!(is_player_menu_editing_at(false, 0, 0, 6_000, 10_000)); // 4.0s after wheel
        assert!(!is_player_menu_editing_at(false, 0, 0, 5_000, 10_000)); // 5.0s after wheel
        assert!(!is_player_menu_editing_at(false, 0, 0, 0, 10_000));
    }

    #[test]
    fn post_reload_restore_only_readds_missing_accessory_slots() {
        let saved = vec![
            WornPiece {
                item: 0x946E_C35D,
                variant: 0x44E2_1C90,
                slot: 0xBCC9_A791,
            },
            WornPiece {
                item: 0x5EEF_21E2,
                variant: 0x44E2_1C90,
                slot: 0xD49A_5421,
            },
            WornPiece {
                item: 0xF454_BFE1,
                variant: 0x44E2_1C90,
                slot: 0x284F_1925,
            },
        ];
        // Necklace stayed, Shades replaced by another Shades item, Earbuds dropped.
        let cur = vec![
            WornPiece {
                item: 0xF454_BFE1,
                variant: 0x44E2_1C90,
                slot: 0x284F_1925,
            },
            WornPiece {
                item: 0x1111_2222,
                variant: 0x44E2_1C90,
                slot: 0xD49A_5421,
            },
        ];
        let steps = compute_post_reload_restore_steps(&saved, &cur);
        assert_eq!(steps.len(), 1);
        assert_eq!(steps[0].item, 0x946E_C35D);
        assert_eq!(steps[0].variant, 0x44E2_1C90);
        assert!(steps[0].add);
    }
}
