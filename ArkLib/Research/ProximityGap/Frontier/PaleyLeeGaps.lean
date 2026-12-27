/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Lee weights through the first levels above `2p` (`paley-lee-gaps.md`)

Standalone Mathlib-only formalization of the sign-averaging identity, the exact family-4 weight
formula `L = 2p - 4 - A - B + |b_l|`, the resulting residue-class weight sets for `p ≡ 1 (mod 4)`
and `p ≡ 3 (mod 4)`, and the limiting ratio checks against `35 / 16` from
`docs/research/proximity-gap/paley-lee-gaps.md`:

1. **`sign_avg_abs_eq_max`:** for any `z t : ℝ`, proves
   `(|z + t| + |z - t|) / 2 = max |z| |t|`.
2. **`family4_weight_cases`:** for `p : ℤ` and `A B : ℤ` with `A = 1 ∨ A = -1`, `B = 1 ∨ B = -1`:
   - if `χneg1 = 1` (`p ≡ 1 (mod 4)`), setting `bl = if A * B = 1 then 1 else 0`, proves
     `2 * p - 4 - A - B + bl` is one of `2 * p - 5`, `2 * p - 4`, `2 * p - 1`,
   - if `χneg1 = -1` (`p ≡ 3 (mod 4)`), setting `bl = if A * B = -1 then 1 else 0`, proves
     `2 * p - 4 - A - B + bl` is one of `2 * p - 6`, `2 * p - 3`, `2 * p - 2`.
3. **`lee_gap_mean_checks`:** verifies the exact Rademacher `L^1` means (computed directly over
   all sign vectors via `radSum`) and threshold comparisons against `35 / 16` and `19 / 8`:
   - seven unit coefficients `(1,1,1,1,1,1,1)` mean `= 35 / 16`,
   - six unit coefficients `(1,1,1,1,1,1)` mean `= 15 / 8 < 35 / 16`,
   - `(2, 1, 1, 1)` mean `= 9 / 4 > 35 / 16`,
   - `(2, 2, 1)` mean `= 5 / 2 > 35 / 16`,
   - `(1, 1, 2, 2)` mean `= 5 / 2 > 19 / 8`.
4. **`family2_weight_checks`:** for `z0 z1 : ℤ` with `z0 ∈ {-1, 1}`, `z1 ∈ {-1, 1}`, checks
   `|z0 + z1| ∈ ({0, 2} : Finset ℤ)` (so `(2, 1, 1)` gives `2p` or `2p + 2`).

This file does NOT formalize the periodic staircase reduction (`K = 3`), the complete character
product estimate `O(sqrt p)`, the exact cocycle identity
`C(i,-j) C(j,-i) C(i,k) C(j,k) = χ(-1) C(l,-i) C(l,-j)`, or
`scripts/probes/probe_paley_periodic.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyLeeGaps

/-! ### 1. Single-sign averaging identity -/

theorem sign_avg_abs_eq_max (z t : ℝ) :
    (|z + t| + |z - t|) / 2 = max |z| |t| := by
  have h1 : |z + t| + |z - t| = 2 * max |z| |t| := by
    rcases le_total 0 z with hz | hz <;> rcases le_total 0 t with ht | ht <;>
      rcases le_total 0 (z + t) with hp | hp <;> rcases le_total 0 (z - t) with hm | hm <;>
      simp only [abs_of_nonneg, abs_of_nonpos, max_def, hz, ht, hp, hm] <;>
      split_ifs <;> linarith
  linarith

/-! ### 2. Exact family-4 weight sets for `p ≡ 1 (mod 4)` and `p ≡ 3 (mod 4)` -/

theorem family4_weight_cases (p A B : ℤ)
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) :
    (let L1 := 2 * p - 4 - A - B + (if A * B = 1 then 1 else 0);
      L1 = 2 * p - 5 ∨ L1 = 2 * p - 4 ∨ L1 = 2 * p - 1) ∧
    (let L3 := 2 * p - 4 - A - B + (if A * B = -1 then 1 else 0);
      L3 = 2 * p - 6 ∨ L3 = 2 * p - 3 ∨ L3 = 2 * p - 2) := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    refine ⟨by omega, by omega⟩

/-! ### 3. Exact Rademacher `L^1` means and thresholds -/

private def radSum : List ℤ → ℤ → ℕ
  | [], acc => acc.natAbs
  | a :: as, acc => radSum as (acc + a) + radSum as (acc - a)

theorem lee_gap_mean_checks :
    (radSum [1, 1, 1, 1, 1, 1, 1] 0 : ℚ) / 128 = 35 / 16 ∧
    (radSum [1, 1, 1, 1, 1, 1] 0 : ℚ) / 64 = 15 / 8 ∧
    (radSum [2, 1, 1, 1] 0 : ℚ) / 16 = 9 / 4 ∧
    (radSum [2, 2, 1] 0 : ℚ) / 8 = 5 / 2 ∧
    (radSum [1, 1, 2, 2] 0 : ℚ) / 16 = 5 / 2 ∧
    (15 / 8 : ℚ) < 35 / 16 ∧
    (35 / 16 : ℚ) < 9 / 4 ∧
    (35 / 16 : ℚ) < 5 / 2 ∧
    (19 / 8 : ℚ) < 5 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have : radSum [1, 1, 1, 1, 1, 1, 1] 0 = 280 := by decide
    rw [this]; norm_num
  · have : radSum [1, 1, 1, 1, 1, 1] 0 = 120 := by decide
    rw [this]; norm_num
  · have : radSum [2, 1, 1, 1] 0 = 36 := by decide
    rw [this]; norm_num
  · have : radSum [2, 2, 1] 0 = 20 := by decide
    rw [this]; norm_num
  · have : radSum [1, 1, 2, 2] 0 = 40 := by decide
    rw [this]; norm_num

/-! ### 4. Family-2 offset check for `(2, 1, 1)` -/

theorem family2_weight_checks (z0 z1 : ℤ)
    (h0 : z0 = 1 ∨ z0 = -1) (h1 : z1 = 1 ∨ z1 = -1) :
    |z0 + z1| = 0 ∨ |z0 + z1| = 2 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyLeeGaps
