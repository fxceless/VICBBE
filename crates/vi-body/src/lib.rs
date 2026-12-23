//! `vi_body.dll` — Native CBBE / BodySlide Runtime Plugin for an Xbox title (LARP + VISF + BBC Mods).
//!
//! Loaded automatically by `xinput1_4.dll` from `<larp_root>\mods\vi_body.dll` right before the game's
//! entry point executes. Safely chains onto VISF & BBC Mods hooks with zero conflicts.
//!
//! Native in-game UI (Keyboard, Mouse, Xbox & DualSense — zero toast hacks):
//! 1. **Safehouse Wardrobe → `Body Studio` tab** (`wardrobe_studio.rs`): live body sliders & preset
//!    browser directly alongside the game's real rendered 3D player model and native Wardrobe camera.
//! 2. **Pause Menu → `Mod Settings` → `Body Studio`** (`mod_settings.rs`): 4 tabs of native Rockstar
//!    sliders & toggles for all 4 characters (`Mandy`, `Vicky`, `Lucia`, `Jason`) from anywhere.

mod accessory_guard;
mod live_preview;
mod body_details;
mod bones;
mod char_catalog;
mod char_mix;
mod detour;
mod face_lips;
mod female_skin_table;
mod hair_makeup;
mod mod_settings;
mod morphs;
mod obody_naked;
mod obody_target;
mod obody_ui;
mod rva;
mod sdk;
mod state;
mod wardrobe_cam;
mod wardrobe_naked;
mod wardrobe_studio;

use std::collections::HashMap;
use std::fs::OpenOptions;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, Once, OnceLock};
use std::time::Instant;

use body_core::{BodyDetails, BodyPreset, CharacterSlot, LipSculpt};

struct ShowerOutfitGuard {
    slot: Option<CharacterSlot>,
    last_clothed: Vec<wardrobe_naked::WornPiece>,
    pre_shower: Vec<wardrobe_naked::WornPiece>,
    restore_until_ms: u64,
}

static SHOWER_OUTFIT_GUARD: Mutex<ShowerOutfitGuard> = Mutex::new(ShowerOutfitGuard {
    slot: None,
    last_clothed: Vec::new(),
    pre_shower: Vec::new(),
    restore_until_ms: 0,
});

fn reset_shower_outfit_guard(clear_last_clothed: bool) {
    if let Ok(mut g) = SHOWER_OUTFIT_GUARD.lock() {
        g.pre_shower.clear();
        g.restore_until_ms = 0;
        if clear_last_clothed {
            g.slot = None;
            g.last_clothed.clear();
        }
    }
}

fn has_active_shower_outfit_restore(slot: CharacterSlot, now_ms: u64) -> bool {
    let Ok(mut g) = SHOWER_OUTFIT_GUARD.try_lock() else {
        return false;
    };
    if g.slot != Some(slot) || g.pre_shower.is_empty() {
        return false;
    }
    if g.restore_until_ms != 0 && now_ms >= g.restore_until_ms {
        g.pre_shower.clear();
        g.restore_until_ms = 0;
        return false;
    }
    g.restore_until_ms != 0 && now_ms < g.restore_until_ms
}

fn record_clothed_outfit_for_shower(slot: CharacterSlot, cur_worn: &[wardrobe_naked::WornPiece]) {
    let clothes: Vec<wardrobe_naked::WornPiece> = cur_worn
        .iter()
        .copied()
        .filter(|p| p.item != 0 && wardrobe_naked::FULL_NAKED_STRIP.contains(&p.slot))
        .collect();
    if clothes.is_empty() {
        return;
    }
    if let Ok(mut g) = SHOWER_OUTFIT_GUARD.lock() {
        g.slot = Some(slot);
        g.last_clothed = clothes;
    }
}

fn begin_shower_outfit_guard(slot: CharacterSlot) {
    if let Ok(mut g) = SHOWER_OUTFIT_GUARD.lock() {
        if g.slot == Some(slot) && !g.last_clothed.is_empty() {
            // Always snapshot the latest pre-shower clothed outfit (never reuse a stale
            // snapshot from an earlier shower if the player changed outfits in between).
            g.pre_shower = g.last_clothed.clone();
            g.restore_until_ms = 0;
            let list: Vec<String> = g
                .pre_shower
                .iter()
                .map(|p| format!("{:#010x}:{:#010x}", p.slot, p.item))
                .collect();
            tracing::info!(
                "vi_body [shower]: snapshotted {} pre-shower outfit piece(s) for {}: [{}]",
                g.pre_shower.len(),
                slot.display_name(),
                list.join(", ")
            );
        }
    }
}

fn arm_post_shower_outfit_restore(slot: CharacterSlot, now_ms: u64) {
    if let Ok(mut g) = SHOWER_OUTFIT_GUARD.lock() {
        if g.slot == Some(slot) && !g.pre_shower.is_empty() {
            g.restore_until_ms = now_ms.saturating_add(25_000);
        }
    }
}

/// Computes atomic `Step`s to restore the player's exact pre-shower outfit if the game's shower
/// script fell back to the protagonist's default outfit (e.g., because the pre-shower outfit was
/// a `DYNAMIC_OUTFIT_XX` or cross-character pin). Never touches hair, makeup, face, or skin tone.
fn build_shower_outfit_restore_steps_inner(
    pre_shower: &[wardrobe_naked::WornPiece],
    cur_worn: &[wardrobe_naked::WornPiece],
    item_exists_fn: impl Fn(u32) -> bool,
) -> Vec<wardrobe_naked::Step> {
    if pre_shower.is_empty() || cur_worn.is_empty() {
        return Vec::new();
    }
    let matches_want = |p: &wardrobe_naked::WornPiece, want: &wardrobe_naked::WornPiece| {
        p.slot == want.slot
            && p.item == want.item
            && (want.variant == 0
                || p.variant == want.variant
                || (p.variant == 0 && want.variant == wardrobe_naked::BASE_VARIANT))
    };
    let all_present = pre_shower
        .iter()
        .all(|want| cur_worn.iter().any(|p| matches_want(p, want)));
    let extra_garments = cur_worn.iter().any(|p| {
        p.item != 0
            && wardrobe_naked::FULL_NAKED_STRIP.contains(&p.slot)
            && !pre_shower.iter().any(|w| matches_want(p, w))
    });
    if all_present && !extra_garments {
        return Vec::new();
    }
    let mut steps = Vec::new();
    for p in cur_worn {
        if p.item != 0
            && wardrobe_naked::FULL_NAKED_STRIP.contains(&p.slot)
            && !pre_shower.iter().any(|w| matches_want(p, w))
        {
            if !steps
                .iter()
                .any(|s: &wardrobe_naked::Step| s.item == p.item && !s.add)
            {
                steps.push(wardrobe_naked::Step {
                    item: p.item,
                    variant: if p.variant != 0 {
                        p.variant
                    } else {
                        wardrobe_naked::BASE_VARIANT
                    },
                    add: false,
                });
            }
        }
    }
    for want in pre_shower {
        if want.item == 0 || !item_exists_fn(want.item) {
            continue;
        }
        let already = cur_worn.iter().any(|p| matches_want(p, want));
        if !already
            && !steps
                .iter()
                .any(|s: &wardrobe_naked::Step| s.item == want.item && s.add)
        {
            steps.push(wardrobe_naked::Step {
                item: want.item,
                variant: if want.variant != 0 {
                    want.variant
                } else {
                    wardrobe_naked::BASE_VARIANT
                },
                add: true,
            });
        }
    }
    steps
}

fn take_post_shower_outfit_restore_steps(
    slot: CharacterSlot,
    cur_worn: &[wardrobe_naked::WornPiece],
    now_ms: u64,
) -> Vec<wardrobe_naked::Step> {
    let pre = {
        let Ok(mut g) = SHOWER_OUTFIT_GUARD.lock() else {
            return Vec::new();
        };
        if g.slot != Some(slot) || g.pre_shower.is_empty() {
            return Vec::new();
        }
        if now_ms >= g.restore_until_ms {
            g.pre_shower.clear();
            g.restore_until_ms = 0;
            return Vec::new();
        }
        g.pre_shower.clone()
    };
    let steps = build_shower_outfit_restore_steps_inner(
        &pre,
        cur_worn,
        wardrobe_naked::item_def_exists,
    );
    if !steps.is_empty() {
        // Extend window cleanly if the game fires a delayed post-shower default-outfit snap.
        if let Ok(mut g) = SHOWER_OUTFIT_GUARD.lock() {
            if g.slot == Some(slot) && !g.pre_shower.is_empty() {
                g.restore_until_ms = g.restore_until_ms.max(now_ms.saturating_add(12_000));
            }
        }
        let desc: Vec<String> = steps
            .iter()
            .map(|s| {
                format!(
                    "{}{:#010x}:{:#010x}",
                    if s.add { "+" } else { "-" },
                    s.item,
                    s.variant
                )
            })
            .collect();
        tracing::info!(
            "vi_body [shower]: restoring pre-shower outfit ({} step(s)) for {}: [{}]",
            steps.len(),
            slot.display_name(),
            desc.join(", ")
        );
    }
    steps
}

fn steps_signature(steps: &[wardrobe_naked::Step]) -> u64 {
    let mut sig: u64 = 0xCBF2_9CE4_8422_2325;
    for s in steps {
        sig ^= ((s.item as u64) << 32) | ((s.variant as u64) << 1) | (s.add as u64);
        sig = sig.wrapping_mul(0x0000_0100_0000_01B3);
    }
    sig
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct AppliedPedState {
    applied_gen: u64,
    morphed: bool,
    tier: u32,
    details_bits: u64,
    facepaint_bits: u32,
    appearance_bits: u32,
    first_seen_ms: u64,
    last_skintone_sync_ms: u64,
    last_bodyhair_sync_ms: u64,
    last_groom_sync_ms: u64,
    last_mix_sync_ms: u64,
    last_composer_submit_ms: u64,
    hair_pending_stream: bool,
    hair_last_check_ms: u64,
    hair_outfit_sig: u64,
    hair_retry_count: u8,
    persist_mods_outfit_sig: u64,
    persist_mods_drift_sig: u64,
    persist_mods_retry_count: u8,
    persist_mods_initial_synced: bool,
    in_native_shower: bool,
    reload_settled_logged: bool,
}

impl AppliedPedState {
    /// Track writes to the expression and rig channels independently of face and bone edits.
    /// Keep a partial write pending until both components are ready or the game restores them.
    fn sync_shape(
        &mut self,
        generation: u64,
        shape: Option<&BodyPreset>,
        apply: impl FnOnce(&BodyPreset) -> (bool, bool),
        restore: impl FnOnce() -> bool,
    ) {
        if let Some(preset) = shape {
            if self.morphed && self.applied_gen == generation {
                return;
            }
            let (expr, rig) = apply(preset);
            self.morphed |= expr || rig;
            self.applied_gen = if expr && rig { generation } else { u64::MAX };
        } else if self.morphed && restore() {
            self.morphed = false;
            self.applied_gen = generation;
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PedComposerDelta {
    tier_changed: bool,
    skin_changed: bool,
    hair_changed: bool,
    app_changed: bool,
}

/// Evaluates whether a story ped's tracked `tier` / `BodyDetails` require a clothing-composer
/// refresh, separating render-hook properties (`tier`, `skin_overlay_sig`, `appearance_sig`,
/// `eyebrow_color`) from piece-level 3D body-hair changes (`pubic_hair_*`, `armpit_hair_*`,
/// `chest/arm/leg/full_body_hair_removed`).
///
/// On first sight (`next.tier == u32::MAX` or `next.details_bits == u64::MAX`), the ped's own
/// native spawn compose already ran with our render-hook globals (populated in `bbc_mod_init`
/// before any ped spawns). Seeding render-hook signatures immediately prevents firing a redundant
/// `DYNAMIC_OUTFIT_XX` clothing request on freshly spawned freeroam, companion, or Safehouse
/// Wardrobe preview peds, while keeping any non-default piece-level body-hair change pending
/// until `allow_composer` permits applying it.
fn evaluate_ped_composer_delta(
    next: &mut AppliedPedState,
    want_tier: u32,
    want_details: BodyDetails,
    in_wardrobe: bool,
) -> PedComposerDelta {
    let tier_changed = if next.tier == u32::MAX {
        next.tier = want_tier;
        false
    } else {
        next.tier != want_tier
    };

    let (skin_changed, hair_changed, app_changed) = if next.details_bits == u64::MAX {
        if in_wardrobe {
            // Inside Safehouse Wardrobe, never auto-trigger `put_pieces_atomic` on a freshly
            // spawned preview ped (not even when tabbing through Body Studio without editing).
            next.details_bits = want_details.pack_u64();
            next.facepaint_bits = want_details.pack_facepaint_u32();
            next.appearance_bits = want_details.pack_appearance_u32();
            (false, false, false)
        } else {
            let mut seeded = want_details;
            seeded.pubic_hair_style = body_core::PubicHairStyle::Default;
            seeded.pubic_hair_color = body_core::HairColorChoice::MatchHead;
            seeded.armpit_hair_style = body_core::ArmpitHairStyle::Default;
            seeded.armpit_hair_color = body_core::HairColorChoice::MatchHead;
            seeded.chest_hair_removed = false;
            seeded.arm_hair_removed = false;
            seeded.leg_hair_removed = false;
            seeded.full_body_hair_removed = false;
            next.details_bits = seeded.pack_u64();
            next.facepaint_bits = seeded.pack_facepaint_u32();
            next.appearance_bits = seeded.pack_appearance_u32();
            (false, seeded.body_hair_sig() != want_details.body_hair_sig(), false)
        }
    } else {
        let prev_d = BodyDetails::unpack_all(
            next.details_bits,
            if next.facepaint_bits == u32::MAX {
                0
            } else {
                next.facepaint_bits
            },
            if next.appearance_bits == u32::MAX {
                0
            } else {
                next.appearance_bits
            },
        );
        (
            prev_d.skin_overlay_sig() != want_details.skin_overlay_sig(),
            prev_d.body_hair_sig() != want_details.body_hair_sig(),
            prev_d.appearance_sig() != want_details.appearance_sig(),
        )
    };

    PedComposerDelta {
        tier_changed,
        skin_changed,
        hair_changed,
        app_changed,
    }
}

/// Decides whether the Safehouse Wardrobe exit shutdown window (`08d17348` exit commit,
/// `CInventory` sync, `SARC0015` autosave, and `wardrobe_preview_ped` despawn) is still active.
///
/// While this returns `true`, `vi_body` MUST NOT call `put_pieces_atomic` on `player_ped` or
/// `wardrobe_preview_ped`, because an out-of-band `DYNAMIC_OUTFIT_XX` request mid-exit races
/// `08d17348`'s outfit/accessory commit and drops newly equipped Wardrobe accessories.
#[inline]
fn is_wardrobe_exit_settling(
    in_wardrobe: bool,
    exit_locked: bool,
    shop_menu_active: bool,
    preview_ped_alive: bool,
    last_active_ms: u64,
    last_native_req_ms: u64,
    now_ms: u64,
) -> bool {
    if in_wardrobe || !exit_locked {
        return false;
    }
    if shop_menu_active || preview_ped_alive {
        return true;
    }
    if last_active_ms != 0 && now_ms.saturating_sub(last_active_ms) < 1500 {
        return true;
    }
    last_native_req_ms != 0 && now_ms.saturating_sub(last_native_req_ms) < 600
}

/// Decides whether live slider/detail/eye/tier/body-hair delta refreshes (`tier_changed`,
/// `skin_changed`, `hair_changed`, `app_changed`) may submit a clothing-composer request.
///
/// - Inside Safehouse Wardrobe (`in_wardrobe == true`): NEVER touches `player_ped` (`is_player == true`),
///   because calling `put_pieces_atomic` on `player_ped` while Wardrobe is open submits an out-of-band
///   `DYNAMIC_OUTFIT_XX` request (`0x1427782F0`) that desyncs Wardrobe's `ShopController` / `CInventory`
///   and locks `Save Outfit` (`"Current outfit can't be saved"`). Live edits run strictly on the
///   onscreen Wardrobe preview clone ped (`!is_player && player_slot == Some(slot)`) while on the
///   `Body Studio` tab, and flush onto `player_ped` in one clean atomic request once Wardrobe closes.
/// - While Wardrobe exit is still settling (`wardrobe_exiting == true`): returns `false` for all peds
///   so `08d17348` finishes committing clothes/accessories and despawning `preview_ped` undisturbed.
/// - Outside Wardrobe (`!in_wardrobe && !wardrobe_exiting`): `true` for settled `player_ped` and
///   companion story peds (`slot != player_slot`), never stray/dying same-protagonist preview clones.
#[inline]
fn should_allow_live_edit_composer(
    in_wardrobe: bool,
    wardrobe_exiting: bool,
    on_body_tab: bool,
    is_player: bool,
    player_slot: Option<CharacterSlot>,
    slot: CharacterSlot,
    eligible: bool,
    ped_settled: bool,
) -> bool {
    if in_wardrobe {
        on_body_tab && !is_player && player_slot == Some(slot)
    } else if wardrobe_exiting {
        false
    } else if !is_player && player_slot == Some(slot) {
        false
    } else {
        eligible && ped_settled
    }
}

/// Decides whether strictly `IsBodySlot == 1` persistence (`SLOT_SKINTONE`, male body-hair
/// removal, pubic/armpit hair drift, and active Safehouse Wardrobe grooming protection) may run.
///
/// - Inside Safehouse Wardrobe (`in_wardrobe == true`): runs ONLY on the onscreen Wardrobe preview
///   clone ped (`!is_player && player_slot == Some(slot)`), keeping `player_ped` 100% untouched by
///   `put_pieces_atomic` so native `CInventory` ownership checks and `Save Outfit` always succeed
///   while Skin Tone, Hair, Beard, Makeup, Brows, Lashes, Nails, Teeth, and Body Hair never revert
///   onscreen while browsing or equipping clothes.
/// - While Wardrobe exit is still settling (`wardrobe_exiting == true`): returns `false` so
///   `08d17348` completes its exit outfit/accessory commit & autosave cleanly first.
/// - Outside Wardrobe (`!in_wardrobe && !wardrobe_exiting`): runs on settled `player_ped` and
///   companion story peds (`slot != player_slot`), never stray/dying same-protagonist preview clones.
#[inline]
fn should_allow_body_slot_persist(
    in_wardrobe: bool,
    wardrobe_exiting: bool,
    is_player: bool,
    player_slot: Option<CharacterSlot>,
    slot: CharacterSlot,
    eligible: bool,
    ped_settled: bool,
    native_req_settled: bool,
) -> bool {
    if !ped_settled || !native_req_settled {
        return false;
    }
    if in_wardrobe {
        !is_player && player_slot == Some(slot)
    } else if wardrobe_exiting {
        false
    } else if !is_player && player_slot == Some(slot) {
        false
    } else {
        eligible
    }
}

/// Logs a concise one-line summary of non-body worn pieces (`!is_body_slot`) on `ped` at key
/// Wardrobe & save-reload boundaries so accessory persistence is provable from `vi-body.log`.
fn log_player_non_body_pieces(stage: &'static str, ped: usize, slot: CharacterSlot) {
    let worn = wardrobe_naked::worn_pieces(ped);
    let non_body: Vec<String> = worn
        .iter()
        .filter(|p| p.item != 0 && !wardrobe_naked::is_body_slot(p.slot))
        .map(|p| format!("{:#010x}:{:#010x}", p.slot, p.item))
        .collect();
    tracing::info!(
        "vi_body [wardrobe_trace]: stage={stage} slot={} ped={ped:#x} total={} non_body={} [{}]",
        slot.display_name(),
        worn.len(),
        non_body.len(),
        non_body.join(", ")
    );
}

static INIT_ONCE: Once = Once::new();
static CLOCK: OnceLock<Instant> = OnceLock::new();
static ORIG_SCR_UPDATE_ALL: AtomicUsize = AtomicUsize::new(0);

static LAST_HOT_RELOAD_MS: AtomicU64 = AtomicU64::new(0);
static LAST_PED_SCAN_MS: AtomicU64 = AtomicU64::new(0);
static LAST_APPLIED_GEN: AtomicU64 = AtomicU64::new(0);
static LAST_PLAYER_PED: AtomicUsize = AtomicUsize::new(0);
static PREV_IN_WARDROBE: AtomicBool = AtomicBool::new(false);
static WARDROBE_EXIT_LOCKED: AtomicBool = AtomicBool::new(false);
static LAST_WARDROBE_ACTIVE_MS: AtomicU64 = AtomicU64::new(0);
static PREV_IN_TATTOO_PARLOR: AtomicBool = AtomicBool::new(false);
static PREV_IN_ANY_NON_WARDROBE_SHOP: AtomicBool = AtomicBool::new(false);
static PREV_IN_CLOTHING_STORE: AtomicBool = AtomicBool::new(false);
static PREV_IN_SALON: AtomicBool = AtomicBool::new(false);
static APPLIED_PEDS: OnceLock<Mutex<HashMap<(usize, u32), AppliedPedState>>> = OnceLock::new();

pub(crate) fn now_ms() -> u64 {
    CLOCK.get_or_init(Instant::now).elapsed().as_millis() as u64
}

fn init_logging() {
    let log_dir = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(PathBuf::from))
        .map(|d| {
            if d.file_name().is_some_and(|n| n.eq_ignore_ascii_case("bin")) {
                d.parent().map(PathBuf::from).unwrap_or(d)
            } else {
                d
            }
        })
        .unwrap_or_else(|| PathBuf::from("."))
        .join("logs");
    let _ = std::fs::create_dir_all(&log_dir);
    let log_path = log_dir.join("vi-body.log");
    if let Ok(file) = OpenOptions::new().create(true).write(true).truncate(true).open(&log_path) {
        let _ = tracing_subscriber::fmt()
            .with_ansi(false)
            .with_target(false)
            .with_writer(std::sync::Mutex::new(file))
            .try_init();
    }
}

/// Script-thread tick (`rage::scrThread::UpdateAll`, `0x03DE_C110`):
/// - Polls disk hot-reload every 200 ms (instant live sync from offline 3D BodySlide Studio).
/// - Drives smooth Left/Right slider scrubbing inside our native Wardrobe `"Body Studio"` tab.
/// - Scans live Mandy/Vicky/Lucia/Jason peds every 150 ms (or immediately on slider/preset change)
///   and applies native morphs + refreshes the lock-free bone-sculpt table for worker threads.
unsafe extern "system" fn hook_scr_update_all(ins_count: u32) {
    let orig = ORIG_SCR_UPDATE_ALL.load(Ordering::Acquire);
    if orig != 0 {
        let f: unsafe extern "system" fn(u32) = unsafe { std::mem::transmute(orig) };
        unsafe { f(ins_count) };
    }

    let now = now_ms();

    // 1. Poll external offline 3D Studio / Preset Installer / obody.json changes every 200 ms.
    let last_hr = LAST_HOT_RELOAD_MS.load(Ordering::Relaxed);
    if now.saturating_sub(last_hr) >= 200 {
        LAST_HOT_RELOAD_MS.store(now, Ordering::Relaxed);
        if state::poll_hot_reload() {
            hair_makeup::reload_all_persistent_body_mods();
            wardrobe_studio::refresh_all_labels(now);
            obody_ui::on_presets_hot_reloaded();
        }
    }

    // 2. Tick native Wardrobe Body Studio Left/Right scrubbing, native OBody NPC picker window,
    // and native accessory-preservation save-load capture.
    wardrobe_studio::tick(now);
    obody_ui::tick(now);
    accessory_guard::tick(now);

    // 2b. Track Safehouse Wardrobe open/close transitions at 60 Hz on the script thread so
    // `WardrobeGroomGuard` snapshots the player's untouched pre-Wardrobe grooming pieces before
    // any clothing preview can revert them.
    let cur_in_wardrobe = wardrobe_studio::in_wardrobe();
    if cur_in_wardrobe {
        WARDROBE_EXIT_LOCKED.store(true, Ordering::Release);
        LAST_WARDROBE_ACTIVE_MS.store(now, Ordering::Release);
    }
    let prev_in_wardrobe = PREV_IN_WARDROBE.swap(cur_in_wardrobe, Ordering::AcqRel);
    if cur_in_wardrobe != prev_in_wardrobe {
        if cur_in_wardrobe {
            if let Some(pp) = rva::local_player_ped() {
                if let Some(pslot) = rva::identify_ped(pp) {
                    hair_makeup::on_wardrobe_opened(pslot);
                    wardrobe_studio::sync_naked_node_items_on_wardrobe_open(pslot);
                    log_player_non_body_pieces("wardrobe_open", pp, pslot);
                }
            }
        } else {
            LAST_WARDROBE_ACTIVE_MS.store(now, Ordering::Release);
            hair_makeup::on_wardrobe_closed(now);
        }
    }

    let cur_gen = state::generation();
    let dirty = LAST_APPLIED_GEN.swap(cur_gen, Ordering::AcqRel) != cur_gen;
    let scan_due = now.saturating_sub(LAST_PED_SCAN_MS.load(Ordering::Relaxed)) >= 150;

    if dirty || scan_due {
        LAST_PED_SCAN_MS.store(now, Ordering::Relaxed);
        morphs::update_desired_tiers();
        body_details::update_desired_details();

        struct LivePedRow {
            ped: usize,
            handle: u32,
            model_key: u64,
            is_male: bool,
            story_slot: Option<CharacterSlot>,
        }
        let mut live_peds: Vec<LivePedRow> = Vec::with_capacity(64);
        rva::for_each_live_human_ped(|ped, handle, _pos, model_key, gender, story_slot| {
            let is_male = story_slot.map_or(gender.is_male(), CharacterSlot::is_male);
            live_peds.push(LivePedRow {
                ped,
                handle,
                model_key,
                is_male,
                story_slot,
            });
        });

        let refit_cfg = state::garment_refit();
        let player = rva::local_player_ped();
        let player_slot = player.and_then(rva::identify_ped);
        let player_model = player.and_then(rva::ped_model_key64);
        let in_wardrobe = wardrobe_studio::in_wardrobe();
        let on_body_tab = wardrobe_studio::on_body_tab();
        if in_wardrobe {
            reset_shower_outfit_guard(false);
            let last_req = obody_naked::last_native_req_apply_ms();
            if last_req != 0 && now.saturating_sub(last_req) >= 100 {
                if let Some(pslot) = player_slot {
                    wardrobe_studio::sync_naked_node_items_after_wardrobe_req(pslot, last_req);
                }
            }
        }
        let active_shop_cat = wardrobe_studio::active_shop_catalog();
        let cur_in_tattoo_parlor = hair_makeup::is_tattoo_parlor_catalog(active_shop_cat);
        let prev_in_tattoo_parlor =
            PREV_IN_TATTOO_PARLOR.swap(cur_in_tattoo_parlor, Ordering::AcqRel);
        if prev_in_tattoo_parlor && !cur_in_tattoo_parlor {
            if let Some(pslot) = player_slot {
                hair_makeup::resync_persistent_body_mods_from_ped(pslot);
            }
        }
        let cur_in_clothing_store = hair_makeup::is_clothing_store_catalog(active_shop_cat);
        if cur_in_clothing_store {
            reset_shower_outfit_guard(false);
        }
        let prev_in_clothing_store =
            PREV_IN_CLOTHING_STORE.swap(cur_in_clothing_store, Ordering::AcqRel);
        if prev_in_clothing_store && !cur_in_clothing_store {
            if let Some(pslot) = player_slot {
                hair_makeup::adopt_store_earring_on_exit(pslot);
                if let Some(pp) = player {
                    let cur = wardrobe_naked::worn_pieces(pp);
                    if wardrobe_naked::has_any_garment_piece(&cur) {
                        record_clothed_outfit_for_shower(pslot, &cur);
                    }
                }
            }
        }
        let cur_in_salon = hair_makeup::is_salon_catalog(active_shop_cat);
        let prev_in_salon = PREV_IN_SALON.swap(cur_in_salon, Ordering::AcqRel);
        if !prev_in_salon && cur_in_salon {
            hair_makeup::remember_salon_hair(player_slot);
        }
        if prev_in_salon && !cur_in_salon {
            if let Some(pslot) = player_slot {
                hair_makeup::adopt_salon_grooming_on_exit(pslot);
            }
        }
        let in_any_non_wardrobe_shop = !in_wardrobe
            && (cur_in_tattoo_parlor
                || cur_in_salon
                || cur_in_clothing_store
                || active_shop_cat != 0
                || accessory_guard::is_shop_ui_active(now));
        let prev_in_any_shop =
            PREV_IN_ANY_NON_WARDROBE_SHOP.swap(in_any_non_wardrobe_shop, Ordering::AcqRel);
        if prev_in_any_shop
            && !in_any_non_wardrobe_shop
            && !prev_in_tattoo_parlor
            && !prev_in_clothing_store
            && !prev_in_salon
        {
            if let Some(pslot) = player_slot {
                hair_makeup::resync_persistent_body_mods_from_ped(pslot);
            }
        }
        let cur_player_ptr = player.unwrap_or(0);
        if cur_player_ptr != 0 {
            let prev_player_ptr = LAST_PLAYER_PED.swap(cur_player_ptr, Ordering::AcqRel);
            if prev_player_ptr != 0 && cur_player_ptr != prev_player_ptr && !in_wardrobe {
                // Save-reload or protagonist swap spawned a fresh player ped: clear any prior
                // Wardrobe exit lock, drop transient in-session overrides, and reload persisted
                // Face Preset + Body Studio grooming, piercings/earrings, tattoos, and char mixes!
                WARDROBE_EXIT_LOCKED.store(false, Ordering::Release);
                LAST_WARDROBE_ACTIVE_MS.store(0, Ordering::Release);
                reset_shower_outfit_guard(true);
                char_mix::on_save_reloaded();
                if let Some(pslot) = player_slot {
                    log_player_non_body_pieces("ped_reload", cur_player_ptr, pslot);
                    hair_makeup::clear_live_skin_tone_override(pslot);
                    hair_makeup::reload_persistent_body_mods(pslot);
                }
            }
        }
        let preview_ped_alive = player.is_some()
            && player_slot.is_some_and(|pslot| {
                live_peds
                    .iter()
                    .any(|r| Some(r.ped) != player && r.story_slot == Some(pslot))
            });
        let shop_menu_active = rva::is_uiapp_active(rva::SHOP_MENU_APP_HASH);
        if in_wardrobe || (WARDROBE_EXIT_LOCKED.load(Ordering::Acquire) && (shop_menu_active || preview_ped_alive)) {
            LAST_WARDROBE_ACTIVE_MS.store(now, Ordering::Release);
        }
        let wardrobe_exiting = if WARDROBE_EXIT_LOCKED.load(Ordering::Acquire) {
            let still_settling = is_wardrobe_exit_settling(
                in_wardrobe,
                true,
                shop_menu_active,
                preview_ped_alive,
                LAST_WARDROBE_ACTIVE_MS.load(Ordering::Acquire),
                obody_naked::last_native_req_apply_ms(),
                now,
            );
            if !in_wardrobe && !still_settling {
                WARDROBE_EXIT_LOCKED.store(false, Ordering::Release);
                if let (Some(pp), Some(pslot)) = (player, player_slot) {
                    log_player_non_body_pieces("wardrobe_exit_settled", pp, pslot);
                    let cur = wardrobe_naked::worn_pieces(pp);
                    if wardrobe_naked::has_any_garment_piece(&cur) {
                        record_clothed_outfit_for_shower(pslot, &cur);
                    }
                }
            }
            still_settling
        } else {
            false
        };
        let mut bone_entries: Vec<(usize, bool, BodyPreset)> = Vec::new();
        let mut face_entries: Vec<(usize, usize, LipSculpt)> = Vec::new();
        let mut live_keys: Vec<(usize, u32)> = Vec::with_capacity(live_peds.len());
        let applied_map = APPLIED_PEDS.get_or_init(|| Mutex::new(HashMap::new()));

        // Refresh lock-free tracked `CPedDrawHandler*` (`[ped + 0x28]`) and `var_comp_data*`
        // (`[draw_handler + 0x150]`) tables BEFORE any ped composer requests run so custom
        // `EyeColor` shader-group cloning (`hook_maybe_clone_sg`) and independent Chest/Arm Hair
        // GPU region masking (`hook_get_hair_cut_mask`) are ready immediately.
        let mut eye_handlers: Vec<(CharacterSlot, usize)> = Vec::new();
        let mut hair_comp_data: Vec<(CharacterSlot, usize)> = Vec::new();
        for row in &live_peds {
            if let Some(slot) = row.story_slot {
                let is_player = player == Some(row.ped);
                let eligible = is_player || player_slot == Some(slot) || state::apply_to_npcs();
                if eligible {
                    if let Some(dh) = unsafe { rva::rd::<usize>(row.ped + rva::ENT_DRAW_HANDLER_OFF) } {
                        if rva::is_valid_ptr(dh) {
                            if !eye_handlers.iter().any(|&(_, h)| h == dh) {
                                eye_handlers.push((slot, dh));
                            }
                            if let Some(vcd) = unsafe { rva::rd::<usize>(dh + rva::DRAW_HANDLER_VAR_COMP_OFF) } {
                                if rva::is_valid_ptr(vcd)
                                    && !hair_comp_data.iter().any(|&(_, p)| p == vcd)
                                {
                                    hair_comp_data.push((slot, vcd));
                                }
                            }
                        }
                    }
                }
            }
        }
        body_details::refresh_eye_tracked_handlers(&eye_handlers);
        body_details::refresh_hair_tracked_comp_data(&hair_comp_data);

        let mut ambient_logged = 0u32;
        for row in &live_peds {
            let key = (row.ped, row.handle);
            live_keys.push(key);

            let is_player = player == Some(row.ped);
            let is_preview = morphs::is_shop_preview(
                shop_menu_active, player_slot, player_model, row.story_slot, row.model_key,
            );
            let desired = state::effective_preset_for_ped(
                row.ped,
                row.handle,
                row.model_key,
                row.is_male,
                is_player || is_preview,
                row.story_slot,
            );

            let prev = applied_map.lock().ok().and_then(|m| m.get(&key).copied());
            let prev_st = prev.unwrap_or(AppliedPedState {
                applied_gen: u64::MAX,
                morphed: false,
                tier: u32::MAX,
                details_bits: u64::MAX,
                facepaint_bits: u32::MAX,
                appearance_bits: u32::MAX,
                first_seen_ms: now,
                last_skintone_sync_ms: 0,
                last_bodyhair_sync_ms: 0,
                last_groom_sync_ms: 0,
                last_mix_sync_ms: 0,
                last_composer_submit_ms: 0,
                hair_pending_stream: false,
                hair_last_check_ms: 0,
                hair_outfit_sig: 0,
                hair_retry_count: 0,
                persist_mods_outfit_sig: 0,
                persist_mods_drift_sig: 0,
                persist_mods_retry_count: 0,
                persist_mods_initial_synced: false,
                in_native_shower: false,
                reload_settled_logged: false,
            });
            let mut next = prev_st;

            // Face, detail and bone-only edits must not zero the game's body shape.
            next.sync_shape(
                cur_gen,
                desired.as_ref().filter(|p| morphs::has_shape_morphs(p, row.is_male)),
                |preset| {
                    let (e_ok, r_ok) =
                        morphs::apply_morphs_to_ped_by_gender(row.ped, row.is_male, preset);
                    if dirty && (row.story_slot.is_some() || ambient_logged < 4) {
                        if row.story_slot.is_none() {
                            ambient_logged += 1;
                        }
                        tracing::info!(
                            "vi_body [apply]: slot={:?} model={:#018x} preset={:?} expr={e_ok} rig={r_ok}",
                            row.story_slot.map(|s| s.display_name()),
                            row.model_key,
                            preset.name
                        );
                    }
                    (e_ok, r_ok)
                },
                || {
                    let restored = morphs::restore_vanilla_bodyshape(row.ped, row.handle);
                    if restored && row.story_slot.is_some() {
                        tracing::info!("vi_body [restore]: native body writer called for {:?} ped={:#x}", row.story_slot, row.ped);
                    }
                    restored
                },
            );

            if let Some(preset) = desired {
                let need_bones = !preset.bones.is_neutral() || bones::needs_garment_refit(&preset, &refit_cfg);
                let need_lips = !preset.lips.is_neutral();
                if need_bones || need_lips {
                    if let Some(skel) = rva::entity_skeleton(row.ped) {
                        if need_bones {
                            bone_entries.push((skel, row.is_male, preset.clone()));
                        }
                        if need_lips {
                            face_entries.push((row.ped, skel, preset.lips));
                        }
                    }
                }
            }

            // Story-slot skin normal tier, GPU skin overlays (Cellulite/Stretchmarks/Tanlines),
            // and 3D strand body hair (Pubic/Armpit) sync via native ped composer.
            if let Some(slot) = row.story_slot {
                let eligible = is_player || player_slot == Some(slot) || state::apply_to_npcs();
                let want_tier = if eligible {
                    morphs::desired_tier(slot)
                } else {
                    morphs::TIER_PASSTHROUGH
                };
                let want_details = if eligible {
                    body_details::desired_details(slot)
                } else {
                    BodyDetails::default()
                };
                let want_bits = want_details.pack_u64();
                let want_fp_bits = want_details.pack_facepaint_u32();
                let want_app_bits = want_details.pack_appearance_u32();

                let PedComposerDelta {
                    tier_changed,
                    skin_changed,
                    hair_changed,
                    app_changed,
                } = evaluate_ped_composer_delta(&mut next, want_tier, want_details, in_wardrobe);

                if hair_changed {
                    next.hair_retry_count = 0;
                    next.hair_pending_stream = false;
                }

                let want_skintone = if eligible {
                    let st = hair_makeup::desired_skin_tone_piece(slot, &want_details);
                    hair_makeup::sync_user_skin_tone_for_slot(slot, st);
                    st
                } else {
                    None
                };
                // Give newly spawned / save-reloaded peds brief settle time so initial spawn
                // streaming completes before submitting `IsBodySlot == 1` persistence requests.
                // After any native `REQ_APPLY` (clothing hover/equip, Save Outfit, New Game intro
                // outfit swap), wait 150 ms so we never race the engine, then restore promptly!
                let skintone_settle_ms = if in_wardrobe { 350 } else { 1200 };
                let skintone_cooldown_ms = if in_wardrobe { 450 } else { 900 };
                let ped_settled = now.saturating_sub(next.first_seen_ms) >= skintone_settle_ms;
                let last_native_req = obody_naked::last_native_req_apply_ms();
                let native_req_settled =
                    last_native_req == 0 || now.saturating_sub(last_native_req) >= 150;
                let allow_live_edit = should_allow_live_edit_composer(
                    in_wardrobe,
                    wardrobe_exiting,
                    on_body_tab,
                    is_player,
                    player_slot,
                    slot,
                    eligible,
                    ped_settled,
                );
                let allow_bg_persist = should_allow_body_slot_persist(
                    in_wardrobe,
                    wardrobe_exiting,
                    is_player,
                    player_slot,
                    slot,
                    eligible,
                    ped_settled,
                    native_req_settled,
                );
                let need_stock_capture = is_player
                    && (!in_wardrobe || on_body_tab)
                    && hair_makeup::needs_stock_skin_tone(slot);
                let own_submit_settled = now.saturating_sub(next.last_composer_submit_ms) >= 450;
                let native_req_newer_than_submit =
                    last_native_req > next.last_composer_submit_ms && native_req_settled;
                let bg_composer_ready = own_submit_settled || native_req_newer_than_submit;
                let skintone_due = bg_composer_ready
                    && (now.saturating_sub(next.last_skintone_sync_ms) >= skintone_cooldown_ms
                        || (last_native_req > next.last_skintone_sync_ms && native_req_settled));
                let check_skintone = allow_bg_persist
                    && !char_mix::has_pending_mix_apply(now)
                    && want_skintone.is_some_and(|(st_item, _)| {
                        st_item != 0
                            && !hair_makeup::has_pending_skintone_apply(now)
                            && skintone_due
                    });
                let bodyhair_due = bg_composer_ready
                    && (now.saturating_sub(next.last_bodyhair_sync_ms) >= skintone_cooldown_ms
                        || (last_native_req > next.last_bodyhair_sync_ms && native_req_settled));
                let check_bodyhair = allow_bg_persist
                    && slot.is_male()
                    && (want_details.chest_hair_removed
                        || want_details.arm_hair_removed
                        || want_details.leg_hair_removed
                        || want_details.full_body_hair_removed)
                    && !hair_makeup::has_pending_bodyhair_apply()
                    && bodyhair_due;
                let groom_due = bg_composer_ready
                    && (now.saturating_sub(next.last_groom_sync_ms) >= 450
                        || (last_native_req > next.last_groom_sync_ms && native_req_settled));
                let shower_restore_active = is_player && has_active_shower_outfit_restore(slot, now);
                let persist_mods_due = next.in_native_shower
                    || (bg_composer_ready
                        && (shower_restore_active
                            || now.saturating_sub(next.last_groom_sync_ms) >= skintone_cooldown_ms
                            || (last_native_req > next.last_groom_sync_ms && native_req_settled)));
                let check_wardrobe_groom = in_wardrobe
                    && allow_bg_persist
                    && !cur_in_tattoo_parlor
                    && !cur_in_salon
                    && !hair_makeup::has_pending_groom_apply(now)
                    && groom_due;
                let check_post_wardrobe_sync = !in_wardrobe
                    && is_player
                    && allow_bg_persist
                    && hair_makeup::has_pending_post_wardrobe_sync(slot, now);
                let check_persistent_mods = !in_wardrobe
                    && state::is_enabled()
                    && allow_bg_persist
                    && !in_any_non_wardrobe_shop
                    && !check_post_wardrobe_sync
                    && !hair_makeup::is_post_wardrobe_sync_queued(slot, now)
                    && !hair_makeup::has_pending_groom_apply(now)
                    && persist_mods_due
                    && (is_player || hair_makeup::has_persistent_body_mods(slot));
                let check_acc_reload_restore = is_player
                    && !in_wardrobe
                    && !wardrobe_exiting
                    && allow_bg_persist
                    && accessory_guard::has_pending_post_reload_restore(row.ped, now);
                let (
                    skintone_changed,
                    bodyhair_persist,
                    groom_restore_steps,
                    post_wardrobe_sync_active,
                    persistent_mods_active,
                    acc_reload_restore_active,
                    currently_in_native_shower,
                ) =
                    if need_stock_capture
                        || check_skintone
                        || check_bodyhair
                        || check_wardrobe_groom
                        || check_post_wardrobe_sync
                        || check_persistent_mods
                        || check_acc_reload_restore
                    {
                        let cur_worn = wardrobe_naked::worn_pieces(row.ped);
                        // Detect when the game natively strips `player_ped` 100% naked for an in-world
                        // activity such as taking a Shower (NOT our Wardrobe "Naked" outfit).
                        // Stay 100% hands-off while showering so the game's shower script cleanly
                        // washes off makeup AND preserves the player's exact pre-shower outfit!
                        let in_shower_now = is_player
                            && !in_wardrobe
                            && !wardrobe_exiting
                            && !wardrobe_naked::is_committed_naked()
                            && !cur_worn.is_empty()
                            && !wardrobe_naked::has_any_garment_piece(&cur_worn);
                        let just_entered_shower = in_shower_now && !next.in_native_shower;
                        let just_exited_shower = !in_shower_now && next.in_native_shower;
                        next.in_native_shower = in_shower_now;
                        if just_entered_shower {
                            begin_shower_outfit_guard(slot);
                        } else if just_exited_shower {
                            arm_post_shower_outfit_restore(slot, now);
                        } else if is_player
                            && !in_wardrobe
                            && !wardrobe_exiting
                            && !in_shower_now
                            && !has_active_shower_outfit_restore(slot, now)
                            && wardrobe_naked::has_any_garment_piece(&cur_worn)
                        {
                            record_clothed_outfit_for_shower(slot, &cur_worn);
                        }
                        if in_shower_now {
                            (false, false, Vec::new(), false, false, false, true)
                        } else {
                            if is_player
                                && !in_wardrobe
                                && !wardrobe_exiting
                                && !next.reload_settled_logged
                                && now.saturating_sub(next.first_seen_ms) >= 2200
                                && (last_native_req == 0 || now.saturating_sub(last_native_req) >= 600)
                            {
                                next.reload_settled_logged = true;
                                log_player_non_body_pieces("ped_reload_settled", row.ped, slot);
                            }
                            if need_stock_capture {
                                hair_makeup::record_stock_skin_tone_if_unset(
                                    slot,
                                    &cur_worn,
                                    want_skintone.map(|(it, _)| it),
                                );
                            }
                            let st_chg = if check_skintone {
                                let st_item = want_skintone.map(|(it, _)| it).unwrap_or(0);
                                !cur_worn.iter().any(|p| {
                                    p.slot == body_details::SLOT_SKINTONE && p.item == st_item
                                }) && wardrobe_naked::item_def_exists(st_item)
                            } else {
                                false
                            };
                            let bh_chg = if check_bodyhair {
                                let need_strip_both_upper = want_details.chest_hair_removed
                                    && want_details.arm_hair_removed
                                    && cur_worn.iter().any(|p| {
                                        matches!(
                                            p.slot,
                                            body_details::SLOT_CHEST_HAIR
                                                | body_details::SLOT_CHEST_HAIR_COLOR
                                        )
                                    });
                                let need_arm_carrier = want_details.chest_hair_removed
                                    && !want_details.arm_hair_removed
                                    && !cur_worn.iter().any(|p| {
                                        p.slot == body_details::SLOT_CHEST_HAIR
                                            && p.item == body_details::ITEM_MR1_CHEST_HAIR_STOCK
                                    })
                                    && wardrobe_naked::item_def_exists(
                                        body_details::ITEM_MR1_CHEST_HAIR_STOCK,
                                    );
                                let need_strip_other = cur_worn.iter().any(|p| {
                                    (want_details.leg_hair_removed
                                        && matches!(
                                            p.slot,
                                            body_details::SLOT_LEG_HAIR
                                                | body_details::SLOT_LEG_HAIR_COLOR
                                        ))
                                        || (want_details.full_body_hair_removed
                                            && p.slot == body_details::SLOT_FULL_BODY_HAIR)
                                });
                                need_strip_both_upper || need_arm_carrier || need_strip_other
                            } else {
                                false
                            };
                            let (mut groom_steps, post_sync, persist_active) = if check_wardrobe_groom {
                                (
                                    hair_makeup::build_wardrobe_groom_restore_steps(slot, &cur_worn),
                                    false,
                                    false,
                                )
                            } else if check_post_wardrobe_sync {
                                let steps = hair_makeup::build_post_wardrobe_player_sync_steps(
                                    slot, &cur_worn, now,
                                );
                                let active = !steps.is_empty();
                                if !active {
                                    next.persist_mods_outfit_sig =
                                        hair_makeup::clothing_outfit_sig(&cur_worn);
                                    next.persist_mods_initial_synced = true;
                                    next.last_groom_sync_ms = now;
                                }
                                (steps, active, false)
                            } else if check_persistent_mods {
                                let cur_sig = hair_makeup::clothing_outfit_sig(&cur_worn);
                                let clothing_changed = just_exited_shower
                                    || (next.persist_mods_outfit_sig != 0
                                        && next.persist_mods_outfit_sig != cur_sig);
                                if !next.persist_mods_initial_synced && is_player && !cur_in_clothing_store {
                                    hair_makeup::observe_player_body_mods(slot, &cur_worn);
                                }
                                if clothing_changed {
                                    next.persist_mods_retry_count = 0;
                                    next.persist_mods_drift_sig = 0;
                                }
                                // Grooming (hair/makeup/nails) restores ONLY on initial post-reload
                                // sync so Salon, Mirror, and Shower edits are never fought.
                                // Tattoos & Piercings are checked on EVERY settled freeroam tick
                                // (regardless of `clothing_changed`) so the game's Stage 2 post-shower
                                // pass (`REQ_ATTACH mode=1`, which keeps clothes while wiping all
                                // `IsBodySlot == 1` tattoos/piercings) is caught immediately!
                                let restore_grooming = !next.persist_mods_initial_synced;
                                let raw_steps = if hair_makeup::has_persistent_body_mods(slot) {
                                    hair_makeup::build_persistent_body_mods_restore_steps(
                                        slot,
                                        &cur_worn,
                                        cur_in_clothing_store,
                                        clothing_changed,
                                        restore_grooming,
                                    )
                                } else {
                                    Vec::new()
                                };
                                let drift_sig = if raw_steps.is_empty() {
                                    0
                                } else {
                                    steps_signature(&raw_steps)
                                };
                                if drift_sig != 0 && drift_sig != next.persist_mods_drift_sig {
                                    next.persist_mods_drift_sig = drift_sig;
                                    next.persist_mods_retry_count = 0;
                                }
                                let steps = if next.persist_mods_retry_count < 4 {
                                    raw_steps
                                } else {
                                    Vec::new()
                                };
                                if steps.is_empty() {
                                    next.persist_mods_outfit_sig = cur_sig;
                                    next.persist_mods_initial_synced = true;
                                    if drift_sig == 0 {
                                        next.persist_mods_drift_sig = 0;
                                        next.persist_mods_retry_count = 0;
                                    }
                                    if is_player
                                        && !clothing_changed
                                        && now.saturating_sub(next.last_groom_sync_ms) >= 600
                                    {
                                        let _ = hair_makeup::adopt_native_freeroam_changes(
                                            slot,
                                            &cur_worn,
                                            cur_in_clothing_store,
                                        );
                                    }
                                    next.last_groom_sync_ms = now;
                                    (Vec::new(), false, false)
                                } else {
                                    if next.persist_mods_outfit_sig == 0 {
                                        next.persist_mods_outfit_sig = cur_sig;
                                    }
                                    (steps, false, true)
                                }
                            } else {
                                (Vec::new(), false, false)
                            };
                            let acc_reload_active = if check_acc_reload_restore {
                                let acc_steps = accessory_guard::build_post_reload_restore_steps(
                                    row.ped, &cur_worn, now,
                                );
                                let active = !acc_steps.is_empty();
                                for s in acc_steps {
                                    if !groom_steps.iter().any(|g| g.item == s.item && g.add == s.add) {
                                        groom_steps.push(s);
                                    }
                                }
                                active
                            } else {
                                false
                            };
                            if is_player
                                && !in_wardrobe
                                && !wardrobe_exiting
                                && !cur_in_clothing_store
                                && !wardrobe_naked::is_committed_naked()
                                && has_active_shower_outfit_restore(slot, now)
                            {
                                let shower_steps =
                                    take_post_shower_outfit_restore_steps(slot, &cur_worn, now);
                                for s in shower_steps {
                                    if !groom_steps.iter().any(|g| g.item == s.item && g.add == s.add) {
                                        groom_steps.push(s);
                                    }
                                }
                            }
                            (
                                st_chg,
                                bh_chg,
                                groom_steps,
                                post_sync,
                                persist_active,
                                acc_reload_active,
                                false,
                            )
                        }
                    } else {
                        (false, false, Vec::new(), false, false, false, next.in_native_shower)
                    };
                let groom_restored = !groom_restore_steps.is_empty();

                // Periodic live persistence & stream-retry check: if Wardrobe exit, an outfit
                // change, or Naked toggle stripped our selected pubic/armpit hair (or an item def
                // wasn't loaded on the first attempt), re-sync automatically without touching
                // unrelated skin/head pieces.
                let mut hair_drift_reapply = false;
                let has_explicit_hair_style = !matches!(
                    want_details.pubic_hair_style,
                    body_core::PubicHairStyle::Default
                ) || !matches!(
                    want_details.armpit_hair_style,
                    body_core::ArmpitHairStyle::Default
                );
                if allow_bg_persist
                    && bg_composer_ready
                    && !currently_in_native_shower
                    && !hair_changed
                    && (next.hair_pending_stream || has_explicit_hair_style)
                {
                    let check_interval = if next.hair_retry_count >= 3 { 1500 } else { 500 };
                    if now.saturating_sub(next.hair_last_check_ms) >= check_interval {
                        next.hair_last_check_ms = now;
                        if let Some((needs_reapply, outfit_sig)) =
                            wardrobe_naked::body_hair_drift_check(row.ped, slot, want_details)
                        {
                            if !needs_reapply {
                                next.hair_pending_stream = false;
                                next.hair_retry_count = 0;
                                next.hair_outfit_sig = outfit_sig;
                            } else {
                                if outfit_sig != next.hair_outfit_sig {
                                    next.hair_outfit_sig = outfit_sig;
                                    next.hair_retry_count = 0;
                                }
                                let max_retries = if next.hair_pending_stream { 20 } else { 6 };
                                if next.hair_retry_count < max_retries {
                                    hair_drift_reapply = true;
                                }
                            }
                        }
                    }
                }

                let live_edit_needed =
                    allow_live_edit && (tier_changed || skin_changed || hair_changed || app_changed);
                let persist_needed =
                    allow_bg_persist && (bodyhair_persist || skintone_changed || hair_drift_reapply || groom_restored);
                let mut composer_submitted_this_tick = false;

                if live_edit_needed || persist_needed {
                    let need_skin_refresh = allow_live_edit && (tier_changed || skin_changed);
                    let need_hair_refresh = (allow_live_edit && hair_changed) || bodyhair_persist;
                    let need_app_refresh = allow_live_edit && app_changed;
                    // Join a cached face to a pending player refresh only. Keep all
                    // preview, exit, explicit edit and native shop gates intact.
                    let restore_player_face = is_player && persist_needed && !live_edit_needed
                        && !in_wardrobe && !wardrobe_exiting && !currently_in_native_shower
                        && !cur_in_clothing_store && !cur_in_salon && !cur_in_tattoo_parlor
                        && !on_body_tab && !wardrobe_naked::is_committed_naked();
                    match wardrobe_naked::sync_body_details_on_ped(
                        row.ped,
                        slot,
                        want_details,
                        need_skin_refresh,
                        need_hair_refresh,
                        need_app_refresh,
                        if skintone_changed { want_skintone } else { None },
                        &groom_restore_steps,
                        restore_player_face,
                    ) {
                        Ok(wardrobe_naked::BodyDetailsSync::Applied) => {
                            composer_submitted_this_tick = true;
                            next.last_composer_submit_ms = now;
                            tracing::info!(
                                "vi_body [composer]: slot={} ped={:#x} player={is_player} tier={}->{} skin_chg={need_skin_refresh} hair_chg={need_hair_refresh} hair_reapply={hair_drift_reapply} app_chg={need_app_refresh} skintone_chg={skintone_changed} groom_steps={} Ok",
                                slot.display_name(),
                                row.ped,
                                next.tier,
                                want_tier,
                                groom_restore_steps.len(),
                            );
                            if live_edit_needed {
                                next.tier = want_tier;
                                next.details_bits = want_bits;
                                next.facepaint_bits = want_fp_bits;
                                next.appearance_bits = want_app_bits;
                            }
                            if skintone_changed {
                                next.last_skintone_sync_ms = now;
                            }
                            if bodyhair_persist {
                                next.last_bodyhair_sync_ms = now;
                            }
                            if groom_restored {
                                next.last_groom_sync_ms = now;
                            }
                            if post_wardrobe_sync_active {
                                hair_makeup::mark_post_wardrobe_sync_attempted(slot, now);
                                next.persist_mods_initial_synced = true;
                            }
                            if persistent_mods_active {
                                next.persist_mods_retry_count =
                                    next.persist_mods_retry_count.saturating_add(1);
                            }
                            if acc_reload_restore_active {
                                accessory_guard::mark_post_reload_restore_attempted(now);
                            }
                            next.hair_pending_stream = false;
                            next.hair_last_check_ms = now;
                            if hair_drift_reapply {
                                next.hair_retry_count = next.hair_retry_count.saturating_add(1);
                            } else {
                                next.hair_retry_count = 0;
                            }
                        }
                        Ok(wardrobe_naked::BodyDetailsSync::UpToDate) => {
                            if live_edit_needed && !need_skin_refresh && !need_app_refresh && !skintone_changed && !bodyhair_persist {
                                next.details_bits = want_bits;
                                next.facepaint_bits = want_fp_bits;
                                next.appearance_bits = want_app_bits;
                            }
                            next.hair_pending_stream = false;
                            next.hair_last_check_ms = now;
                            next.hair_retry_count = 0;
                        }
                        Ok(wardrobe_naked::BodyDetailsSync::PendingStream) => {
                            composer_submitted_this_tick = true;
                            next.last_composer_submit_ms = now;
                            if live_edit_needed {
                                if need_skin_refresh || need_app_refresh {
                                    next.tier = want_tier;
                                }
                                next.details_bits = want_bits;
                                next.facepaint_bits = want_fp_bits;
                                next.appearance_bits = want_app_bits;
                            }
                            if skintone_changed {
                                next.last_skintone_sync_ms = now;
                            }
                            if groom_restored {
                                next.last_groom_sync_ms = now;
                            }
                            if post_wardrobe_sync_active {
                                hair_makeup::mark_post_wardrobe_sync_attempted(slot, now);
                                next.persist_mods_initial_synced = true;
                            }
                            if persistent_mods_active {
                                next.persist_mods_retry_count =
                                    next.persist_mods_retry_count.saturating_add(1);
                            }
                            if acc_reload_restore_active {
                                accessory_guard::mark_post_reload_restore_attempted(now);
                            }
                            next.hair_pending_stream = true;
                            next.hair_last_check_ms = now;
                            next.hair_retry_count = next.hair_retry_count.saturating_add(1);
                        }
                        Err(_) => {}
                    }
                }

                // Persistent Character Mix & Match sync (Face / Hair / Body) across Wardrobe
                // outfit switches, Wardrobe exit -> player ped handoff, and full save reloads.
                // Runs strictly under `allow_bg_persist` and NEVER on the same tick / within 450ms
                // of `sync_body_details_on_ped` so two async `put_pieces_atomic` requests never
                // race and overwrite each other from stale `worn(ped)` snapshots!
                let composer_settled_for_mix = !composer_submitted_this_tick
                    && now.saturating_sub(next.last_composer_submit_ms) >= 450;
                let mix_due = composer_settled_for_mix
                    && (now.saturating_sub(next.last_mix_sync_ms) >= 650
                        || (last_native_req > next.last_mix_sync_ms && native_req_settled));
                if allow_bg_persist
                    && !currently_in_native_shower
                    && state::is_enabled()
                    && !on_body_tab
                    && !cur_in_salon
                    && !cur_in_tattoo_parlor
                    && !char_mix::has_pending_mix_apply(now)
                    && mix_due
                    && (!char_mix::persisted_mix(slot).is_empty()
                        || (is_player && char_mix::has_pending_stock_restore(slot)))
                {
                    let mix_worn = wardrobe_naked::worn_pieces(row.ped);
                    let mix_in_shower = is_player
                        && !in_wardrobe
                        && !wardrobe_exiting
                        && !wardrobe_naked::is_committed_naked()
                        && !mix_worn.is_empty()
                        && !wardrobe_naked::has_any_garment_piece(&mix_worn);
                    if mix_in_shower {
                        if !next.in_native_shower {
                            begin_shower_outfit_guard(slot);
                        }
                        next.in_native_shower = true;
                    } else {
                        match char_mix::ensure_persisted_mix_on_ped(
                            slot, row.ped, &mix_worn, now, is_player,
                        ) {
                            Ok(applied) => {
                                next.last_mix_sync_ms = now;
                                if applied > 0 {
                                    next.last_composer_submit_ms = now;
                                }
                            }
                            Err(()) => {
                                // Still streaming source character pack — recheck in ~250ms.
                                next.last_mix_sync_ms = now.saturating_sub(400);
                            }
                        }
                    }
                }
            }

            if prev.is_none() || next != prev_st {
                if let Ok(mut m) = applied_map.lock() {
                    m.insert(key, next);
                }
            }
        }
        if let Ok(mut m) = applied_map.lock() {
            m.retain(|k, _| live_keys.contains(k));
        }
        state::retain_live_npc_overrides(&live_keys);
        bones::refresh_tracked_skeletons(&bone_entries, &refit_cfg);
        face_lips::refresh_tracked_faces(&face_entries);
    }
}

/// Entry point invoked automatically by `xinput1_4.dll` right before the game's `mainCRTStartup`.
#[unsafe(no_mangle)]
pub extern "C" fn bbc_mod_init(base: usize, tls_index: u32) {
    INIT_ONCE.call_once(|| {
        init_logging();
        rva::BASE.store(base, Ordering::Release);
        rva::TLS_INDEX.store(tls_index, Ordering::Release);
        let root = state::init();
        hair_makeup::init_persistent_body_mods();
        char_mix::init_persistent_char_mix();
        let has_sdk = sdk::init();

        sdk::host_log(&format!(
            "VI Body Studio v{} initializing (base={base:#x}, tls={tls_index}, sdk={has_sdk}, store={})",
            env!("CARGO_PKG_VERSION"),
            root.display()
        ));

        morphs::install(base);
        body_details::install(base);
        bones::install(base);
        face_lips::install(base);
        wardrobe_cam::install(base);
        wardrobe_studio::install(base);
        wardrobe_naked::install_stream_hook(base);
        obody_target::install(base);
        obody_naked::install(base);
        obody_ui::install(base);
        accessory_guard::install(base);
        live_preview::install(base);
        mod_settings::register_all();
        // Registration replays saved switches synchronously, before any ped can spawn.
        morphs::update_desired_tiers();
        body_details::update_desired_details();

        match unsafe {
            detour::detour_or_chain(
                base + rva::RVA_SCR_UPDATE_ALL,
                rva::ENTRY_SCR_UPDATE_ALL,
                &[],
                hook_scr_update_all as *const () as usize,
                &ORIG_SCR_UPDATE_ALL,
            )
        } {
            Ok(mode) => tracing::info!("vi_body: scrThread::UpdateAll tick hook placed ({mode})"),
            Err(e) => tracing::warn!("vi_body: scrThread::UpdateAll hook failed: {e}"),
        }

        tracing::info!("vi_body: initialized cleanly (Wardrobe 'Body Studio' tab + Pause Menu > Mod Settings)");
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use body_core::{
        ArmpitHairStyle, EyeColor, HairColorChoice, PubicHairStyle, TanlinesStyle,
    };

    fn fresh_ped_state() -> AppliedPedState {
        AppliedPedState {
            applied_gen: u64::MAX,
            morphed: false,
            tier: u32::MAX,
            details_bits: u64::MAX,
            facepaint_bits: u32::MAX,
            appearance_bits: u32::MAX,
            first_seen_ms: 1000,
            last_skintone_sync_ms: 0,
            last_bodyhair_sync_ms: 0,
            last_groom_sync_ms: 0,
            last_mix_sync_ms: 0,
            last_composer_submit_ms: 0,
            hair_pending_stream: false,
            hair_last_check_ms: 0,
            hair_outfit_sig: 0,
            hair_retry_count: 0,
            persist_mods_outfit_sig: 0,
            persist_mods_drift_sig: 0,
            persist_mods_retry_count: 0,
            persist_mods_initial_synced: false,
            in_native_shower: false,
            reload_settled_logged: false,
        }
    }

    #[test]
    fn stock_skips_untouched_peds_and_retries_restoration_until_ready() {
        let mut st = fresh_ped_state();
        let mut preset = BodyPreset::stock("Jason", body_core::BodyGender::Male);
        preset.set_morph("gcmusclechest", 0.9);
        let skip = || panic!("unexpected native restore");
        st.sync_shape(1, None, |_| unreachable!(), skip);
        st.sync_shape(2, Some(&preset), |_| (true, false), skip);
        assert!(st.morphed);
        st.sync_shape(2, Some(&preset), |_| (true, true), skip);
        assert_eq!(st.applied_gen, 2);
        st.sync_shape(2, Some(&preset), |_| panic!("duplicate write"), skip);
        st.sync_shape(3, None, |_| unreachable!(), || false);
        assert!(st.morphed);
        st.sync_shape(3, None, |_| unreachable!(), || true);
        assert!(!st.morphed);
        st.sync_shape(4, None, |_| unreachable!(), skip);
    }

    #[test]
    fn first_seen_ped_with_render_overrides_does_not_trigger_composer() {
        let mut st = fresh_ped_state();
        let mut details = BodyDetails::default();
        details.cellulite = 0.5;
        details.tanlines_style = TanlinesStyle::Bikini;
        details.tanlines = 0.8;
        details.eye_color = EyeColor::Hazel;
        details.eyebrow_color = HairColorChoice::JetBlack;

        let d1 = evaluate_ped_composer_delta(&mut st, morphs::TIER_MAX_MUSCLE, details, false);
        assert_eq!(
            d1,
            PedComposerDelta {
                tier_changed: false,
                skin_changed: false,
                hair_changed: false,
                app_changed: false,
            }
        );
        assert_eq!(st.tier, morphs::TIER_MAX_MUSCLE);

        // Live edit of tier, overlay, or eye color still triggers composer immediately.
        let d2 = evaluate_ped_composer_delta(&mut st, morphs::TIER_ATHLETIC, details, false);
        assert!(d2.tier_changed);
        assert!(!d2.skin_changed);
        assert!(!d2.hair_changed);
        assert!(!d2.app_changed);

        st.tier = morphs::TIER_ATHLETIC;
        let mut edited = details;
        edited.eye_color = EyeColor::EmeraldGreen;
        let d3 = evaluate_ped_composer_delta(&mut st, morphs::TIER_ATHLETIC, edited, false);
        assert!(!d3.tier_changed);
        assert!(!d3.skin_changed);
        assert!(!d3.hair_changed);
        assert!(d3.app_changed);
    }

    #[test]
    fn first_seen_ped_keeps_piece_body_hair_pending_until_synced() {
        let mut st = fresh_ped_state();
        let mut details = BodyDetails::default();
        details.pubic_hair_style = PubicHairStyle::Natural;
        details.chest_hair_removed = true;
        details.eye_color = EyeColor::AmberHoney;

        // Tick 1 in freeroam (before ped_settled): only hair_changed is true.
        let d1 = evaluate_ped_composer_delta(&mut st, morphs::TIER_MAX_MUSCLE, details, false);
        assert_eq!(
            d1,
            PedComposerDelta {
                tier_changed: false,
                skin_changed: false,
                hair_changed: true,
                app_changed: false,
            }
        );

        // Tick 2 (still before allow_composer ran): hair_changed MUST stay true!
        let d2 = evaluate_ped_composer_delta(&mut st, morphs::TIER_MAX_MUSCLE, details, false);
        assert_eq!(
            d2,
            PedComposerDelta {
                tier_changed: false,
                skin_changed: false,
                hair_changed: true,
                app_changed: false,
            }
        );

        // After sync succeeds and updates tracked bits, delta clears cleanly.
        st.details_bits = details.pack_u64();
        st.facepaint_bits = details.pack_facepaint_u32();
        st.appearance_bits = details.pack_appearance_u32();
        let d3 = evaluate_ped_composer_delta(&mut st, morphs::TIER_MAX_MUSCLE, details, false);
        assert_eq!(
            d3,
            PedComposerDelta {
                tier_changed: false,
                skin_changed: false,
                hair_changed: false,
                app_changed: false,
            }
        );

        // Live edit of armpit hair triggers hair_changed.
        let mut edited = details;
        edited.armpit_hair_style = ArmpitHairStyle::Regular;
        let d4 = evaluate_ped_composer_delta(&mut st, morphs::TIER_MAX_MUSCLE, edited, false);
        assert!(d4.hair_changed);
        assert!(!d4.skin_changed);
        assert!(!d4.app_changed);

        // Inside Safehouse Wardrobe, a freshly spawned preview ped seeds ALL fields (including
        // body hair) so merely tabbing past Body Studio without editing fires ZERO composer calls.
        let mut wst = fresh_ped_state();
        let wd1 = evaluate_ped_composer_delta(&mut wst, morphs::TIER_MAX_MUSCLE, details, true);
        assert_eq!(
            wd1,
            PedComposerDelta {
                tier_changed: false,
                skin_changed: false,
                hair_changed: false,
                app_changed: false,
            }
        );
        // Active live edit on Body Studio tab STILL fires immediately.
        let wd2 = evaluate_ped_composer_delta(&mut wst, morphs::TIER_MAX_MUSCLE, edited, true);
        assert!(wd2.hair_changed);
    }

    #[test]
    fn composer_gates_protect_wardrobe_save_and_allow_body_slot_persistence() {
        // Live slider/render refreshes stay OFF on native Safehouse Wardrobe tabs.
        assert!(!should_allow_live_edit_composer(true, false, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(!should_allow_live_edit_composer(true, false, false, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(!should_allow_live_edit_composer(true, false, false, false, Some(CharacterSlot::Jason), CharacterSlot::Lucia, true, true));

        // On Body Studio tab: live edits apply ONLY to onscreen Wardrobe preview clone ped
        // (`is_player == false`) — NEVER `player_ped` (`is_player == true`), keeping Save Outfit pristine!
        assert!(!should_allow_live_edit_composer(true, false, true, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(should_allow_live_edit_composer(true, false, true, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, false));
        assert!(!should_allow_live_edit_composer(true, false, true, false, Some(CharacterSlot::Jason), CharacterSlot::Lucia, true, true));

        // While Wardrobe exit is settling (`wardrobe_exiting == true`): ZERO composer calls on ANY ped!
        assert!(!should_allow_live_edit_composer(false, true, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(!should_allow_live_edit_composer(false, true, false, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(!should_allow_body_slot_persist(false, true, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, true));
        assert!(!should_allow_body_slot_persist(false, true, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, true));

        // Freeroam / New Game / settled Wardrobe exit: settled `player_ped` and real companion peds
        // (`slot != player_slot`) stay synced, while stray same-protagonist preview clones are never touched.
        assert!(!should_allow_live_edit_composer(false, false, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, false));
        assert!(should_allow_live_edit_composer(false, false, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(!should_allow_live_edit_composer(false, false, false, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true));
        assert!(should_allow_live_edit_composer(false, false, false, false, Some(CharacterSlot::Lucia), CharacterSlot::Jason, true, true));
        assert!(!should_allow_live_edit_composer(false, false, false, false, Some(CharacterSlot::Lucia), CharacterSlot::Jason, false, true));

        // Strictly IsBodySlot == 1 persistence (SkinTone / BodyHair / Wardrobe Grooming Guard):
        // Inside Wardrobe: preview ped ONLY (`is_player == false`), NEVER `player_ped` (`is_player == true`),
        // and never companion peds. Outside Wardrobe (after exit settled): `player_ped` + real companions only.
        assert!(!should_allow_body_slot_persist(true, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, false));
        assert!(!should_allow_body_slot_persist(true, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, true));
        assert!(!should_allow_body_slot_persist(true, false, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, false));
        assert!(should_allow_body_slot_persist(true, false, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, true));
        assert!(!should_allow_body_slot_persist(true, false, false, Some(CharacterSlot::Jason), CharacterSlot::Lucia, true, true, true));
        assert!(should_allow_body_slot_persist(false, false, true, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, true));
        assert!(!should_allow_body_slot_persist(false, false, false, Some(CharacterSlot::Jason), CharacterSlot::Jason, true, true, true));
        assert!(should_allow_body_slot_persist(false, false, false, Some(CharacterSlot::Lucia), CharacterSlot::Jason, true, true, true));
    }

    #[test]
    fn wardrobe_exit_settle_waits_for_shop_menu_preview_despawn_and_cooldown() {
        // Active Wardrobe or unlocked state -> not settling.
        assert!(!is_wardrobe_exit_settling(true, true, true, true, 1000, 1000, 1050));
        assert!(!is_wardrobe_exit_settling(false, false, false, false, 1000, 1000, 1050));

        // Still settling while SHOP_MENU UIApp is active OR preview ped is alive.
        assert!(is_wardrobe_exit_settling(false, true, true, false, 1000, 500, 5000));
        assert!(is_wardrobe_exit_settling(false, true, false, true, 1000, 500, 5000));

        // Still settling within 1500 ms after last Wardrobe/preview activity.
        assert!(is_wardrobe_exit_settling(false, true, false, false, 2000, 500, 3499));
        // Still settling within 600 ms after last native REQ_APPLY.
        assert!(is_wardrobe_exit_settling(false, true, false, false, 1000, 3000, 3599));
        // Releases cleanly once SHOP_MENU closed, preview ped despawned, >=1500ms & >=600ms elapsed.
        assert!(!is_wardrobe_exit_settling(false, true, false, false, 2000, 2900, 3500));
    }

    #[test]
    fn shower_outfit_restore_replaces_default_fallback_with_exact_pre_shower_clothes() {
        let pre_shower = vec![
            wardrobe_naked::WornPiece {
                item: 0x191C_995C,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0x768B_C00A, // Undies (bikini bottom)
            },
            wardrobe_naked::WornPiece {
                item: 0x662D_9BF7,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0xA997_270C, // Bras (bikini top)
            },
            wardrobe_naked::WornPiece {
                item: 0xDC09_F658,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0xD7C6_BADD, // Shoes
            },
        ];
        // After shower, the game fell back to Default Lucia Outfit (t-shirt + pants + default shoes)
        // and washed off makeup (no makeup worn).
        let after_shower_default = vec![
            wardrobe_naked::WornPiece {
                item: 0xAAAA_0001,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0xB717_4333, // T-shirt
            },
            wardrobe_naked::WornPiece {
                item: 0xAAAA_0002,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0x1D4C_528A, // Pants
            },
            wardrobe_naked::WornPiece {
                item: 0xAAAA_0003,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0xD7C6_BADD, // Default sneakers
            },
            wardrobe_naked::WornPiece {
                item: 0xBBBB_0001,
                variant: wardrobe_naked::BASE_VARIANT,
                slot: 0x864B_03AE, // Hair (must NOT be touched)
            },
        ];

        let steps = build_shower_outfit_restore_steps_inner(&pre_shower, &after_shower_default, |_| true);
        assert!(steps.iter().any(|s| s.item == 0xAAAA_0001 && !s.add));
        assert!(steps.iter().any(|s| s.item == 0xAAAA_0002 && !s.add));
        assert!(steps.iter().any(|s| s.item == 0xAAAA_0003 && !s.add));
        assert!(steps.iter().any(|s| s.item == 0x191C_995C && s.add));
        assert!(steps.iter().any(|s| s.item == 0x662D_9BF7 && s.add));
        assert!(steps.iter().any(|s| s.item == 0xDC09_F658 && s.add));
        assert!(!steps.iter().any(|s| s.item == 0xBBBB_0001));

        // Once pre-shower clothes are worn, restore is a clean no-op.
        assert!(build_shower_outfit_restore_steps_inner(&pre_shower, &pre_shower, |_| true).is_empty());

        // Color/swatch variant drift on the same item hash also restores cleanly.
        let pre_with_swatch = vec![wardrobe_naked::WornPiece {
            item: 0x3009_898D,
            variant: 0x1E2F_0834,
            slot: 0xD7C6_BADD,
        }];
        let cur_wrong_swatch = vec![wardrobe_naked::WornPiece {
            item: 0x3009_898D,
            variant: wardrobe_naked::BASE_VARIANT,
            slot: 0xD7C6_BADD,
        }];
        let swatch_steps =
            build_shower_outfit_restore_steps_inner(&pre_with_swatch, &cur_wrong_swatch, |_| true);
        assert!(swatch_steps.iter().any(|s| s.item == 0x3009_898D && !s.add));
        assert!(swatch_steps
            .iter()
            .any(|s| s.item == 0x3009_898D && s.variant == 0x1E2F_0834 && s.add));
    }

    #[test]
    fn steps_signature_changes_when_new_wipe_occurs() {
        let s1 = vec![wardrobe_naked::Step {
            item: 0x871D_1C92,
            variant: wardrobe_naked::BASE_VARIANT,
            add: true,
        }];
        let s2 = vec![
            wardrobe_naked::Step {
                item: 0x871D_1C92,
                variant: wardrobe_naked::BASE_VARIANT,
                add: true,
            },
            wardrobe_naked::Step {
                item: 0x213E_2D8D,
                variant: wardrobe_naked::BASE_VARIANT,
                add: true,
            },
        ];
        assert_ne!(steps_signature(&s1), 0);
        assert_ne!(steps_signature(&s1), steps_signature(&s2));
    }
}
