/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Low-degree filtration and a stronger quarter contact comparison

These algebraic statements support `quarter-filtration-extension.md`.
They do not formalize the transverse geometry, lattice ranks, or MCA assembly.
-/
set_option autoImplicit false
namespace ProximityGap.QuarterFiltrationExtension

/-- A failed signed comparison forces many high-contact sites. The coefficients
may depend on the actual height; no minimum over different heights is taken. -/
theorem high_contacts (n D G middle jump beta low a b E : ℚ)
    (hj : 0 < jump) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hf : n * middle - jump * b + low * a + n * beta * E ≤ n * G)
    (hm : 2 * D * jump < n * (middle - G))
    (he : 2 * jump ≤ n * beta) (hl : 2 * jump ≤ low) :
    2 * (D + E + a) < b := by
  have he' := mul_le_mul_of_nonneg_right he hE
  have hl' := mul_le_mul_of_nonneg_right hl ha
  nlinarith

/-- The transverse selections grouped by the number of positive-index factors. -/
def selections (a b : ℚ) : ℚ :=
  14 + 27 * a - 45 +
  2 * ((b - 2) ^ 2 + 2 * (a - b) * (b - 2)) +
  2 * ((b - 3) * (b - 2) + (a - b) * (2 * b - 5)) +
  8 * ((b - 1) * (b - 2) + (a - b) * (2 * b - 3)) +
  2 * ((b - 1) * (b - 3) + (a - b) * (2 * b - 4))

/-- The same count applies at b=4,5,6; it does not require b≥7. -/
theorem selections_formula (a b : ℚ) :
    selections a b = (28 * b - 23) * a - 14 * b ^ 2 + 11 := by
  unfold selections
  ring

/-- There is a strictly positive discount throughout the written theorem's domain. -/
theorem selections_positive (a b : ℚ) (hb : 4 ≤ b) (hab : b < a) :
    0 < selections a b := by
  rw [selections_formula]
  nlinarith [mul_pos (show 0 < a - b by linarith) (show 0 < 28 * b - 23 by linarith),
    sq_nonneg (b - 4)]

/-- The degree-eight mixed coefficient exceeds the nonlinear discriminant budget. -/
theorem second_excess (E o : ℚ) (he : E ≤ 18000000) (ho : o ≤ 23000000) :
    3 * (8 * 268435455 + E) * 1073741824 <
      4 * 268435455 * (6 * (1073741824 - o) + 2 * 268435455 - o) := by
  linarith

/-- The degree-nine mixed coefficient also exceeds its nonlinear budget. -/
theorem third_excess (E o : ℚ) (he : E ≤ 18000000) (ho : o ≤ 23000000) :
    15 * (9 * 268435455 + E) * 1073741824 <
      8 * 268435455 * (16 * (1073741824 - o) + 6 * 268435455 - 3 * o) := by
  linarith

/-- Keeping the outside/excess budget coupled would permit gain 50000 at this
geometric step, provided the separate high-contact forcing statement is proved.
This is not a production cutoff at gain 50000. -/
theorem coupled_third_excess (E o b : ℚ) (he : 0 ≤ E) (ho : 0 ≤ o)
    (hb : 2 * (268435455 + E) < b)
    (hbudget : 1700000 * o + (1073741824 / 500 : ℚ) * E ≤ 50000 * 1073741824) :
    15 * (9 * 268435455 + E) * 1073741824 <
      8 * 268435455 * (16 * (1073741824 - o) + 3 * (b - o)) := by
  linarith

/-- The full bill includes the identity labels even at the largest alternative. -/
theorem budget :
    (154092516827193406945260525040631529306 : ℕ) + 58518929408 <
      154095187621958656428822154526901524485 := by norm_num

#print axioms high_contacts
#print axioms selections_formula
#print axioms selections_positive
#print axioms second_excess
#print axioms third_excess
#print axioms coupled_third_excess
#print axioms budget
end ProximityGap.QuarterFiltrationExtension
