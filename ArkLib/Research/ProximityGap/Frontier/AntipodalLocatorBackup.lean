/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Antipodal backup sites for an eighth-rate list (`antipodal-locator-backup.md`)

Standalone Mathlib-only verification of the two reserved-fiber site allocations, the
inclusion-exclusion list-size lower bounds above `n = 2^30`, and the exact error counts
`921,069,150` and `921,069,147` from
`docs/research/proximity-gap/antipodal-locator-backup.md`
(`scripts/probes/probe_antipodal_locator_backup.py`):

1. **`antipodal_backup_full_palette`:** verifies the full-palette allocation (`G = 1,677,731`,
   `34,136 = 2 * 17,068` signed opposite modes, `24` backup sites each): fiber totals
   `8,388,607`, `7,530,188`, `6,710,924` all `<= h = 2^23`, leftover `(h - 1) + 38,971` sites,
   `1,092,217,628 - 310,704 = 1,091,906,924 > 2^30`, and `n - 18 h + 1 - G = 921,069,150`.
2. **`antipodal_backup_truncated`:** verifies the tighter allocation (`G = 1,677,734`,
   `27,055` signed opposite modes, `31` backup sites each): fiber totals `8,388,608 = h`,
   `7,549,641`, `6,710,936` all `<= h`, leftover `(h - 1) + 15` sites,
   `1,091,906,924 - 2 * 7,063,760 = 1,077,779,404 > 2^30`, and `n - 18 h + 1 - G = 921,069,147`
   (saving `3` errors beyond the full-palette bound and `13` beyond `921,069,160`).
3. **`antipodal_agreement_and_degree`:** proves `16 h - 1 < 17 h + (h - 1)` and checks the
   `base-2^M` convolution carry-free condition (`2^17 < 2^128` for `M = 128`, subset size `17`).

This file does NOT formalize the reciprocal-tree DP enumeration (`17,068`, `1,092,217,628`,
`310,704`, `7,063,760`), the signed-mode identity over the named prime, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.AntipodalLocatorBackup

/-! ### 1. Full-palette backup allocation (`921,069,150` errors) -/

theorem antipodal_backup_full_palette :
    let M : ℕ := 128
    let h : ℕ := 2 ^ 23
    let n : ℕ := M * h
    let G : ℕ := 1677731
    let oppModes : ℕ := 2 * 17068
    let f5 : ℕ := 5 * G - 48
    let fB : ℕ := 4 * G + oppModes * 24
    let fO : ℕ := 4 * G
    let listLB : ℕ := 1092217628 - 310704
    n = 2 ^ 30 ∧
    h = 8388608 ∧
    oppModes = 34136 ∧
    f5 = 8388607 ∧ f5 ≤ h ∧
    fB = 7530188 ∧ fB ≤ h ∧
    fO = 6710924 ∧ fO ≤ h ∧
    8 * h - (2 * f5 + 2 * fB + 4 * fO) = (h - 1) + 38971 ∧
    listLB = 1091906924 ∧
    n < listLB ∧
    n - (17 * h + (h - 1) + G) = 921069150 := by
  norm_num

/-! ### 2. Truncated backup allocation (`921,069,147` errors) -/

theorem antipodal_backup_truncated :
    let M : ℕ := 128
    let h : ℕ := 2 ^ 23
    let n : ℕ := M * h
    let G : ℕ := 1677734
    let f5 : ℕ := 5 * G - 2 * 31
    let fB : ℕ := 4 * G + 27055 * 31
    let fO : ℕ := 4 * G
    let listLB : ℕ := 1091906924 - 2 * 7063760
    f5 = 8388608 ∧ f5 = h ∧
    fB = 7549641 ∧ fB ≤ h ∧
    fO = 6710936 ∧ fO ≤ h ∧
    8 * h - (2 * f5 + 2 * fB + 4 * fO) = (h - 1) + 15 ∧
    listLB = 1077779404 ∧
    n < listLB ∧
    n - (17 * h + (h - 1) + G) = 921069147 ∧
    921069150 - 921069147 = 3 := by
  norm_num

/-! ### 3. Disjoint agreement count, message degree, and carry-free packing -/

theorem antipodal_agreement_and_degree (h G : ℕ) (hh : 1 ≤ h) :
    16 * h - 1 < 17 * h + (h - 1) ∧
    (17 * h + (h - 1) + G = 18 * h - 1 + G) ∧
    Nat.choose 128 17 < 2 ^ 128 := by
  refine ⟨by omega, by omega, by norm_num [Nat.choose_eq_factorial_div_factorial]⟩

end ArkLib.Research.ProximityGap.Frontier.AntipodalLocatorBackup
