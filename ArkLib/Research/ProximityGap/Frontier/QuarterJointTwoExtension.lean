/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Quarter MCA arithmetic after enlarging the joint-degree-two source

Supporting inequalities for `quarter-joint-two-extension.md`. The finite ranks,
Taylor identities, geometric degree estimates and MCA assembly remain written
or independently replayed arithmetic. No operational MCA theorem is asserted here.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterJointTwoExtension

/-- The weaker high-contact bound at the new agreement count. -/
theorem weak_forcing (a b E : ℚ) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hf : 1073741824 * 873000 - 1676500 * b + 15000000 * a + 5900000 * E ≤
      50000 * 1073741824) :
    (49 / 25 : ℚ) * 268435455 + 3 * E + 2 * a < b := by
  linarith

/-- Only the nonzero fourth-jet branch uses the extra bound on order eight. -/
theorem eighth_forcing (a b c E : ℚ) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hc : c ≤ E + a)
    (hf : 1073741824 * 1548800 - 2978300 * b - 1335000 * c +
      19448000 * a + 8830000 * E ≤ 50000 * 1073741824) :
    2 * (268435455 + E + a) < b := by
  linarith

/-- The degree-eight nonlinear sum remains too small. -/
theorem second_excess (E o b : ℚ) (he : E ≤ 25000000) (ho : o ≤ 32000000)
    (hb : (49 / 25 : ℚ) * 268435455 < b) :
    3 * (8 * 268435455 + E) * 1073741824 <
      4 * 268435455 * (6 * (1073741824 - o) + b - o) := by
  linarith

/-- Retaining the excess in the contact count controls the degree-nine sum. -/
theorem third_excess (E o b : ℚ) (he : 0 ≤ E) (ho : o ≤ 32000000)
    (hb : (49 / 25 : ℚ) * 268435455 + 3 * E < b) :
    15 * (9 * 268435455 + E) * 1073741824 <
      8 * 268435455 * (16 * (1073741824 - o) + 3 * (b - o)) := by
  linarith

/-- The exhaustive largest bill also pays the identity labels. -/
theorem budget :
    (154089605680249469409670444379365597883 : ℕ) + 58518929408 <
      154095187621958656428822154526901524485 := by
  norm_num

#print axioms weak_forcing
#print axioms eighth_forcing
#print axioms second_excess
#print axioms third_excess
#print axioms budget

end ProximityGap.QuarterJointTwoExtension
