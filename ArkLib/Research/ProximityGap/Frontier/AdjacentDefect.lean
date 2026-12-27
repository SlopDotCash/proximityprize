/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The one-order loss couples two coefficients (`adjacent-defect.md`)

Standalone Mathlib-only formalization of the sharp `min(p / 4, 1 - p) <= 1 / 5` defect weight,
the variance lower bound `V_x <= V`, the algebraic nonvanishing implication from identity (1),
and the exact six-row positivity and interval-ordering checks from
`docs/research/proximity-gap/adjacent-defect.md`
(`scripts/probes/fourth_order_lists/adjacent_defect.py`):

1. **`beta_le_one_fifth`:** for every `p : ℚ`, proves `min (p / 4) (1 - p) <= 1 / 5` (sharp at
   `p = 4 / 5`, where both branches equal `1 / 5`).
2. **`adjacent_defect_variance_lower`:** over `ℚ`, for `0 < q`, `0 < n`, and
   `x <= E_f <= 5 q + q n (37 / 1000 + 8 V) + S / 5`, proves
   `((x - 5 q - S / 5) / (q n) - 37 / 1000) / 8 <= V`, and when `V <= 62 / 10000`,
   `min (62 / 10000) (((x - 5 q - S / 5) / (q n) - 37 / 1000) / 8) <= V`.
3. **`defective_identity_nonvanishing`:** over any integral domain `R` with `(5 : R) ≠ 0`,
   given `T ≠ 0`, `Z ≠ 0`, and `5 * T * C + Z^2 * B = 0`, proves `C ≠ 0 ↔ B ≠ 0`.
4. **`adjacent_defect_six_rows_params`:** verifies on quoted table literals from
   `adjacent-defect.md` (`q = 2, 3`, `n = 2^30`, `gamma = 185,129,093`):
   - positivity of `V_x` at each row's first excess
     (`37 / 1000 < (first_excess - 5 q - threshold / 5) / (q * n)`),
   - strict ascending order from `first_excess` through all successive upper endpoints to `gamma`,
   - table row lengths `q + 2` for `q = 1, 2, 3` (`3, 4, 5`), with `rank <= col` on the six
     interior `(col, rank)` entries (`9 <= 11`, `41 <= 44`, `30 <= 33`, `119 <= 123`, `95 <= 100`,
     `69 <= 73`) and equality on the six endpoint entries (`14, 6, 53, 18, 141, 39`).

This file does NOT formalize the 12 row-reduction identities over the packed coordinate ring, the
squarefree layer estimate from `squarefree-layers-half.md`, the bounded-interval surplus floors
(`21, 155, 53, 10, 11, 64`), or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.AdjacentDefect

/-! ### 1. Sharp defect-weight cap `min(p / 4, 1 - p) <= 1 / 5` -/

theorem beta_le_one_fifth (p : ℚ) :
    min (p / 4) (1 - p) ≤ 1 / 5 ∧
    min ((4 / 5 : ℚ) / 4) (1 - 4 / 5) = 1 / 5 := by
  constructor
  · by_cases h : p ≤ 4 / 5
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · norm_num

/-! ### 2. Variance lower bound `V_x <= V` -/

theorem adjacent_defect_variance_lower (q n x Ef S V : ℚ)
    (hq : 0 < q) (hn : 0 < n)
    (hx : x ≤ Ef)
    (hup : Ef ≤ 5 * q + q * n * (37 / 1000 + 8 * V) + S / 5) :
    ((x - 5 * q - S / 5) / (q * n) - 37 / 1000) / 8 ≤ V ∧
    (V ≤ 62 / 10000 →
      min (62 / 10000) (((x - 5 * q - S / 5) / (q * n) - 37 / 1000) / 8) ≤ V) := by
  have hqn : 0 < q * n := mul_pos hq hn
  have h1 : x - 5 * q - S / 5 ≤ (37 / 1000 + 8 * V) * (q * n) := by linarith
  have h2 : (x - 5 * q - S / 5) / (q * n) ≤ 37 / 1000 + 8 * V := (div_le_iff₀ hqn).mpr h1
  have hmain : ((x - 5 * q - S / 5) / (q * n) - 37 / 1000) / 8 ≤ V := by linarith
  exact ⟨hmain, fun _ => (min_le_right _ _).trans hmain⟩

/-! ### 3. Algebraic nonvanishing from `5 T C + Z^2 B = 0` -/

theorem defective_identity_nonvanishing {R : Type*} [CommRing R] [IsDomain R]
    (T Z C B : R) (h5 : (5 : R) ≠ 0) (hT : T ≠ 0) (hZ : Z ≠ 0)
    (hid : 5 * T * C + Z ^ 2 * B = 0) :
    C ≠ 0 ↔ B ≠ 0 := by
  constructor
  · intro hC hB
    rw [hB, mul_zero, add_zero] at hid
    exact (mul_ne_zero (mul_ne_zero h5 hT) hC) hid
  · intro hB hC
    rw [hC, mul_zero, zero_add] at hid
    exact (mul_ne_zero (pow_ne_zero 2 hZ) hB) hid

/-! ### 4. Six-row variance positivity, endpoint ordering, and table dimensions -/

private def vxPos (q thr x : ℕ) : Prop :=
  (37 : ℚ) / 1000 < ((x : ℚ) - 5 * q - (thr : ℚ) / 5) / ((q : ℚ) * (2 ^ 30 : ℕ))

theorem adjacent_defect_six_rows_params :
    let gamma : ℕ := 185129093
    vxPos 2 72500000 101309944 ∧
    vxPos 2 200000000 124845736 ∧
    vxPos 2 425000000 169398923 ∧
    vxPos 3 102500000 146030114 ∧
    vxPos 3 212500000 166858038 ∧
    vxPos 3 272500000 179042829 ∧
    (101309944 < 109480470 ∧ 109480470 < 123616639 ∧
      123616639 < 148074213 ∧ 148074213 < gamma) ∧
    (124845736 < 128908505 ∧ 128908505 < 137450185 ∧
      137450185 < 155408450 ∧ 155408450 < gamma) ∧
    (169398923 < 171997399 ∧ 171997399 < 179340114 ∧ 179340114 < gamma) ∧
    (146030114 < 150158672 ∧ 150158672 < 157029119 ∧
      157029119 < 168462416 ∧ 168462416 < gamma) ∧
    (166858038 < 168432771 ∧ 168432771 < 171410932 ∧
      171410932 < 177043275 ∧ 177043275 < gamma) ∧
    (179042829 < 180124698 ∧ 180124698 < 182308245 ∧ 182308245 < gamma) ∧
    ([14, 11, 6].length = 3 ∧ [53, 44, 33, 18].length = 4 ∧
      [141, 123, 100, 73, 39].length = 5) ∧
    (14 = 14 ∧ 9 ≤ 11 ∧ 6 = 6 ∧ 53 = 53 ∧ 41 ≤ 44 ∧ 30 ≤ 33 ∧ 18 = 18 ∧
      141 = 141 ∧ 119 ≤ 123 ∧ 95 ≤ 100 ∧ 69 ≤ 73 ∧ 39 = 39) := by
  unfold vxPos
  norm_num

end ArkLib.Research.ProximityGap.Frontier.AdjacentDefect
