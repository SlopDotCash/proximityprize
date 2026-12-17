/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Mixing the separant and quadratic leading-coefficient contact budgets

These lemmas check the exact algebra of the new signed comparison.
The local leading-coefficient bound, divisor geometry, and complete
MCA application are written inputs, not conclusions of this file.
-/
set_option autoImplicit false
namespace ProximityGap.QuadraticContactRebates

/-- The two nonnegative budget multipliers give the rebated local order. -/
theorem order_identity (q i j g b : ℚ) :
    q - i*g + j*(b-1) =
      (q-i) - (i-j)*(g-1) - j*(g-b) := by ring

/-- Aggregated hit contact budgets imply the required total local order. -/
theorem combined_contact_budget (A D delta q i j sigma beta orders : ℚ)
    (hj : 0 ≤ j) (hij : j ≤ i)
    (hsep : sigma - A ≤ delta - D)
    (hlead : sigma - beta ≤ delta - 2*D)
    (horders : q*A - i*sigma + j*(beta-A) ≤ orders) :
    (q-i)*A + (i+j)*D - i*delta ≤ orders := by
  have hs := mul_le_mul_of_nonneg_left hsep (sub_nonneg.mpr hij)
  have hb := mul_le_mul_of_nonneg_left hlead hj
  nlinarith

/-- The same two-budget algebra for any highest-jet degree r. -/
theorem general_contact_budget (r A D delta q i j sigma beta orders : ℚ)
    (hj : 0 ≤ j) (hij : j ≤ i)
    (hsep : sigma - A ≤ delta - D)
    (hlead : sigma - beta ≤ delta - r*D)
    (horders : q*A - i*sigma + j*(beta-A) ≤ orders) :
    (q-i)*A + (i+(r-1)*j)*D - i*delta ≤ orders := by
  have hs := mul_le_mul_of_nonneg_left hsep (sub_nonneg.mpr hij)
  have hb := mul_le_mul_of_nonneg_left hlead hj
  nlinarith

/-- The determinant margin gains exactly E*j*D before the rank debit. -/
theorem determinant_credit (E N delta D J n oldRank newRank q i j A : ℚ) :
    (E*((q-i)*A+(i+j)*D-i*delta)+N*delta-D*J-n*newRank) -
      (E*((q-i)*A+i*D-i*delta)+N*delta-D*J-n*oldRank) =
    E*j*D - n*(newRank-oldRank) := by ring

/-- Contacts four through seven have the old local order and gain credit. -/
theorem middle_contact_order (q i j g : ℚ) :
    q-i*g+j*((1:ℚ)-1) = q-i*g := by ring

/-- At contact eight the additional local debit cannot be ignored. -/
theorem contact_eight_order (q i j : ℚ) :
    q-i*8+j*((2:ℚ)-1) = q-i*8+j := by ring

/-- The primitive local quadratic exhibits the sharp contact-eight loss. -/
theorem quadratic_local_substitution (T E V : ℚ) :
    ((-T^3*V+T^4*E)+T^3*V)^2+T^9 = T^8*(E^2+T) := by ring

/-- Convert the maximum in the sixteenth-rate replay into a strict budget
bound at every admissible field size. The hypothesis on the bill is external. -/
theorem sixteenth_label_budget (p bill : ℕ)
    (hp : 52435875175126190479447740508185965837690552500527637822603658699938581184513 ≤ p)
    (hb : bill ≤ 153590636576836306393435392261821581728) :
    bill + 504551045122350035386762265079942757 ≤ p / 2 ^ 128 := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < (2 : ℕ) ^ 128)).mpr
  apply le_trans _ hp
  apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb _))
  norm_num

#print axioms sixteenth_label_budget
#print axioms general_contact_budget
#print axioms order_identity
#print axioms combined_contact_budget
#print axioms determinant_credit
#print axioms middle_contact_order
#print axioms contact_eight_order
#print axioms quadratic_local_substitution
end ProximityGap.QuadraticContactRebates
