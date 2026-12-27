/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Multiplicity from a large Hankel determinant (`amplified-hankel.md`)

Standalone Mathlib-only formalization of the level-to-multiplicity ratio, the rising-factorial
Cauchy-Hankel determinant formula (verified for `r = 1, 2, 3`), the ramification-test half-order
comparison, and the exact quarter-rate ceiling table from
`docs/research/proximity-gap/amplified-hankel.md`
(`scripts/probes/fourth_order_lists/amplified_hankel.py`):

1. **`amplified_level_ratio`:** at `h = j * U`, `r = 2 * h`, `L = r * (r - 1 + j + 32)` for
   `j >= 1, U >= 1`, proves `L = (r - h) * (4 j U + 2 j + 62)` and checks `4 j U + 2 j + 62 <=
   16 U + 70` for `j in {2, 3, 4}`.
2. **`rising_hankel_det_123`:** proves the exact identity
   `det [(x)_{a+b} / (y)_{a+b}]_{0 <= a, b < r}` equals
   `prod_{i < r} i! (x)_i (y - x)_i / (y)_{r + i - 1}`
   over any field `K` (with nonvanishing denominator factors) for `r = 1, 2, 3`.
3. **`ramification_order_gap`:** proves that for `alpha = m / 2` (`m >= 1` odd, so `2 alpha >= 1`),
   `beta = alpha - 2` lies strictly below `min(0, 2 alpha - 2)` whenever `beta < 0`, confirming
   non-cancellation in `I_2 = b_2 - (D b_1 + b_1^2) / 2` and `I_3, I_4`.
4. **`amplified_hankel_quarter_params`:** verifies `n = 2^30`, `k = 2^28`, `A = 474,340,000`,
   `U = 405,000`, `E = 39,392`, all three table rows (`j = 2, 3, 4`) matching the exact 37-digit
   ceilings (`2468775184344754572619509739156992000`, `3703139156001156354914299726908416000`,
   `4937503127657558137209089714659840000`), and `1 <= U < A - (k - 1)`.

This file does NOT formalize locator cancellation, the separant ladder or filtered counting
lemma, the general-`r` Vandermonde proof of the rising-factorial Hankel determinant, the
shifted-quotient subtraction board, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.AmplifiedHankel

open Matrix

/-! ### 1. Exact level-to-multiplicity ratio `L / (r - h) = 4 j U + 2 j + 62` -/

theorem amplified_level_ratio (j U : ℕ) (hj : 1 ≤ j) (hU : 1 ≤ U) :
    let h := j * U
    let r := 2 * h
    let L := r * (r - 1 + j + 32)
    L = (r - h) * (4 * j * U + 2 * j + 62) ∧
    (j = 2 ∨ j = 3 ∨ j = 4 → 4 * j * U + 2 * j + 62 ≤ 16 * U + 70) := by
  dsimp only
  constructor
  · have hpos : 1 ≤ j * U := Nat.mul_le_mul hj hU
    have h1 : 1 ≤ 2 * (j * U) := by omega
    have h2 : j * U ≤ 2 * (j * U) := by omega
    zify [h1, h2]
    ring
  · intro hj'; rcases hj' with rfl | rfl | rfl <;> omega

/-! ### 2. Rising-factorial Cauchy-Hankel determinant for `r = 1, 2, 3` -/

def rising {K : Type*} [CommRing K] (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => rising x n * (x + n)

theorem rising_hankel_det_123 {K : Type*} [Field K] (x y : K)
    (hy0 : y ≠ 0) (hy1 : y + 1 ≠ 0) (hy2 : y + 2 ≠ 0) (hy3 : y + 3 ≠ 0) :
    let entry := fun (a b : ℕ) => rising x (a + b) / rising y (a + b)
    (Matrix.of fun (a b : Fin 1) => entry a b).det = 1 ∧
    (Matrix.of fun (a b : Fin 2) => entry a b).det =
      (x * (y - x)) / (rising y 1 * rising y 2) ∧
    (Matrix.of fun (a b : Fin 3) => entry a b).det =
      (2 * rising x 1 * rising x 2 * rising (y - x) 1 * rising (y - x) 2) /
        (rising y 2 * rising y 3 * rising y 4) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [rising]
  · simp only [Matrix.det_fin_two, Matrix.of_apply, rising]
    field_simp [hy0, hy1]
    ring
  · simp only [Matrix.det_fin_three, Matrix.of_apply, rising]
    norm_num
    field_simp [hy0, hy1, hy2, hy3]
    ring

/-! ### 3. Ramification half-order gap confirming non-cancellation -/

theorem ramification_order_gap (alpha : ℚ) (halpha : 1 / 2 ≤ alpha) :
    let beta := alpha - 2
    (beta < 0 → beta < min 0 (2 * alpha - 2)) ∧
    alpha - 2 < alpha - 1 := by
  dsimp only
  refine ⟨fun hb => lt_min hb (by linarith), by linarith⟩

/-! ### 4. Quarter-rate amplified-Hankel table checks (`A = 474,340,000`) -/

theorem amplified_hankel_quarter_params :
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    let A : ℕ := 474340000
    let U : ℕ := 405000
    let E : ℕ := 39392
    let ceil := fun j : ℕ => E * (4 * j * U + 2 * j + 62) * (k + 4) ^ 3
    1 ≤ U ∧
    U < A - D ∧
    2 * (2 * U) = 1620000 ∧
    2 * (3 * U) = 2430000 ∧
    2 * (4 * U) = 3240000 ∧
    ceil 2 = 2468775184344754572619509739156992000 ∧
    ceil 3 = 3703139156001156354914299726908416000 ∧
    ceil 4 = 4937503127657558137209089714659840000 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.AmplifiedHankel
