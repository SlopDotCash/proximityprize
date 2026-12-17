/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Coupling order-eight contact with the degree of a leading coefficient

Supporting results for `quarter-eighth-contact.md`. The Taylor elimination,
coefficient selection, discriminant argument and complete MCA assembly remain
written. These declarations do not assert an operational MCA threshold.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterEighthContact

/-- The nonzero leading coefficient bounds the number of order-eight sites
once the local Taylor calculation has established their vanishing. -/
theorem leading_zero_bound {K : Type*} [Field K] (P : Polynomial K)
    (sites : Finset K) (E : ℕ) (hp : P ≠ 0) (hd : P.natDegree ≤ E)
    (hz : ∀ x ∈ sites, P.eval x = 0) : sites.card ≤ E := by
  by_contra h
  have hlt : P.natDegree < sites.card := lt_of_le_of_lt hd (Nat.lt_of_not_ge h)
  exact hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P sites hz hlt)

/-- A separate bound on the highest-contact sites pays their additional cost.
The two highest orders retain separate costs. -/
theorem high_contact_coupling (n D G middle jump penalty low excess a b c E : ℚ)
    (hj : 0 < jump) (hp : 0 ≤ penalty) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hc : c ≤ E + a)
    (hf : n * middle - jump * b - penalty * c + low * a + excess * E ≤ n * G)
    (hm : 2 * D * jump < n * (middle - G))
    (hE : 2 * jump ≤ excess - penalty) (hA : 2 * jump ≤ low - penalty) :
    2 * (D + E + a) < b := by
  have hcp := mul_le_mul_of_nonneg_left hc hp
  have hEp := mul_le_mul_of_nonneg_right hE he
  have hAp := mul_le_mul_of_nonneg_right hA ha
  nlinarith

/-- The weak profile suffices for coefficient selection and both discriminant sums. -/
theorem weak_forcing (a b E : ℚ) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hf : 1073741824 * 873000 - 1676500 * b + 15000000 * a + 5900000 * E ≤
      38200 * 1073741824) :
    (199 / 100 : ℚ) * 268435455 + 3 * E + 2 * a < b := by
  linarith

/-- The lower slope becomes valid when the order-eight sites are controlled. -/
theorem eighth_forcing (a b c E : ℚ) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hc : c ≤ E + a)
    (hf : 1073741824 * 1548800 - 2978300 * b - 1335000 * c +
      19448000 * a + 8830000 * E ≤ 38200 * 1073741824) :
    2 * (268435455 + E + a) < b := by
  linarith

/-- The weak high-contact count already exceeds the degree-eight budget. -/
theorem second_excess (E o b : ℚ) (he : E ≤ 20000000) (ho : o ≤ 25000000)
    (hb : (199 / 100 : ℚ) * 268435455 < b) :
    3 * (8 * 268435455 + E) * 1073741824 <
      4 * 268435455 * (6 * (1073741824 - o) + b - o) := by
  linarith

/-- Keeping the degree excess in the lower bound on b avoids paying it twice. -/
theorem third_excess (E o b : ℚ) (he : 0 ≤ E) (ho : o ≤ 25000000)
    (hb : (199 / 100 : ℚ) * 268435455 + 3 * E < b) :
    15 * (9 * 268435455 + E) * 1073741824 <
      8 * 268435455 * (16 * (1073741824 - o) + 3 * (b - o)) := by
  linarith

/-- Pay identity labels as well as the largest direct or section alternative. -/
theorem budget :
    (154067044502453168727606660915992986847 : ℕ) + 58518929408 <
      154095187621958656428822154526901524485 := by
  norm_num

#print axioms leading_zero_bound
#print axioms high_contact_coupling
#print axioms weak_forcing
#print axioms eighth_forcing
#print axioms second_excess
#print axioms third_excess
#print axioms budget

end ProximityGap.QuarterEighthContact
