/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Fourth-Agreement Anchor Lift Arithmetic

Formalizes the exact mass-averaging and fiber-packing inequalities for the
four-agreement anchor lift at `q < 2^256`, `q ≤ 2^255`, and `q ≤ P_BLS`.

Main results:
- `mca_anchor4_main_ineq`: verifies `482623 + 172222 = 654845`,
  `4 * 2 * 524288 = 2^22`, and the strict `2^128 + 256` mass inequality.
- `mca_anchor4_row_full`: checks both conditions and failure count
  `520093693` for `B = 2^128, k = 482623, g = 4`.
- `mca_anchor4_row_half`: checks both conditions and failure count
  `520093673` for `B = 2^127, k = 45716, g = 24`.
- `mca_anchor4_row_bls`: checks both conditions and failure count
  `520093652` for `B = floor(P_BLS / 2^128), k = 4938, g = 45`.
- `mca_anchor4_saved_sites`: monotonicity across the three occupied counts
  `4194270 ≤ 4194288 ≤ 4194304`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Core averaging inequality and `2^22`-site fiber budget for `g = 4`. -/
theorem mca_anchor4_main_ineq :
    482623 + 172222 = 654845 ∧
    4 * 2 * 524288 = 2 ^ 22 ∧
    654845 * 256 * (2 ^ 128 + 256) < (482623 * 104600 + 172222 * 39000) * 10 ^ 36 := by
  norm_num

/-- Parameter verification for `q < 2^256` (`B = 2^128, k = 482623, g = 4`). -/
theorem mca_anchor4_row_full :
    let B : ℕ := 2 ^ 128
    let k : ℕ := 482623
    let g : ℕ := 4
    654845 * 256 * (B + 256) ≤ (39000 * 654845 + 65600 * k) * 10 ^ 36 ∧
    (41665 + k) * 2 * g = 4194304 ∧
    (41665 + k) * 2 * g ≤ 4194304 ∧
    520093697 - g = 520093693 := by
  norm_num

/-- Parameter verification for `q ≤ 2^255` (`B = 2^127, k = 45716, g = 24`). -/
theorem mca_anchor4_row_half :
    let B : ℕ := 2 ^ 127
    let k : ℕ := 45716
    let g : ℕ := 24
    654845 * 256 * (B + 256) ≤ (39000 * 654845 + 65600 * k) * 10 ^ 36 ∧
    (41665 + k) * 2 * g = 4194288 ∧
    (41665 + k) * 2 * g ≤ 4194304 ∧
    520093697 - g = 520093673 := by
  norm_num

/-- Parameter verification for `q ≤ P_BLS`
(`B = 154095187621958656428822154526901524485, k = 4938, g = 45`). -/
theorem mca_anchor4_row_bls :
    let B : ℕ := 154095187621958656428822154526901524485
    let k : ℕ := 4938
    let g : ℕ := 45
    654845 * 256 * (B + 256) ≤ (39000 * 654845 + 65600 * k) * 10 ^ 36 ∧
    (41665 + k) * 2 * g = 4194270 ∧
    (41665 + k) * 2 * g ≤ 4194304 ∧
    520093697 - g = 520093652 := by
  norm_num

/-- Ordering of occupied second-anchor sites across the three field tiers. -/
theorem mca_anchor4_saved_sites :
    4194270 ≤ 4194288 ∧ 4194288 ≤ 4194304 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
