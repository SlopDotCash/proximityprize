/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two contact budgets from an integer discriminant bound

Let `u` be ordinary multiplicity at a site and `u + v` multiplicity with
weight two on the horizontal coordinate. Given the sum bound on
`u (u - 1) + v²` coming from a separable factor's discriminant, the two
aggregate inequalities below charge at most 3/4 and 5/8 of the normalised
weighted degree for two respective scores. They hold at all degrees d ≥ 2.
The local valuation argument and interpolation application are written.
-/

namespace ProximityGap.PrizeContactDiscriminant

/-- Local lower bound for discriminant valuation in the two weights. -/
def cost (u v : ℤ) : ℤ := u * (u - 1) + v ^ 2

private theorem rounded_square (x : ℤ) : 0 ≤ x * (x - 1) := by
  rcases le_or_gt x 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Two integral square completions, with the odd centre rounded up. -/
theorem two_local (u v d : ℤ) :
    (d - 1) * (2 * (u + v) - d) ≤ 2 * cost u v := by
  unfold cost
  nlinarith only [rounded_square (u + v - d + 1), rounded_square (u - v)]

/-- The exceptional slope for a quadratic factor. -/
theorem mixed_quadratic (u v : ℤ) : 2 * u + v ≤ cost u v + 2 := by
  unfold cost
  nlinarith only [rounded_square (u - 1), rounded_square v]

/-- The mixed score at larger degrees. -/
theorem mixed_local (u v d : ℤ) (hd : 3 ≤ d) :
    (d - 1) * (4 * (2 * u + v) - 3 * d) ≤ 8 * cost u v := by
  unfold cost
  rcases eq_or_lt_of_le hd with hd3 | hd4
  · subst d
    nlinarith only [rounded_square (u - 1), rounded_square v]
  have h : (d - 1) * (4 * (2 * u + v) - 3 * d) - 8 * (u * (u - 1) + v ^ 2) < 1 := by
    nlinarith only [sq_nonneg (2 * u - d), sq_nonneg (4 * v - (d - 1)),
      mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ d by omega)]
  omega

variable {ι : Type*} (s : Finset ι) (u v : ι → ℤ) (d D δ : ℤ)

/-- Weighted contact averages at most 3δ/(4D) on every set of at least 4D sites. -/
theorem two_total (hd : 2 ≤ d) (hD : 0 < D) (hn : 4 * D ≤ (s.card : ℤ))
    (hδ : d * D ≤ δ)
    (hdisc : ∑ x ∈ s, cost (u x) (v x) ≤ (d - 1) * (2 * δ - d * D)) :
    4 * D * (∑ x ∈ s, (u x + v x)) ≤ 3 * δ * s.card := by
  have ha := Finset.sum_le_sum (s := s) (fun i _ => two_local (u i) (v i) d)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ha
  have he : 0 ≤ 2 * δ - d * D := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < d - 1 by omega)
  nlinarith only [mul_le_mul_of_nonneg_left ha hD.le, mul_le_mul_of_nonneg_left hdisc hD.le,
    mul_le_mul_of_nonneg_left hn (mul_nonneg (show 0 ≤ d - 1 by omega) he),
    mul_le_mul_of_nonneg_left hδ (mul_nonneg (show 0 ≤ d - 1 by omega)
      (show 0 ≤ (s.card : ℤ) by omega))]

/-- The average of the ordinary and weighted contacts costs at most 5δ/(8D). -/
theorem mixed_total (hd : 2 ≤ d) (hD : 0 < D) (hn : 4 * D ≤ (s.card : ℤ))
    (hδ : d * D ≤ δ)
    (hdisc : ∑ x ∈ s, cost (u x) (v x) ≤ (d - 1) * (2 * δ - d * D)) :
    4 * D * (∑ x ∈ s, (2 * u x + v x)) ≤ 5 * δ * s.card := by
  have he : 0 ≤ 2 * δ - d * D := by nlinarith
  rcases eq_or_lt_of_le hd with heq | hgt
  · subst d
    have ha := Finset.sum_le_sum (s := s) (fun i _ => mixed_quadratic (u i) (v i))
    conv_rhs at ha => rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left ha hD.le, mul_le_mul_of_nonneg_left hdisc hD.le,
      mul_le_mul_of_nonneg_left hn he,
      mul_le_mul_of_nonneg_left hδ (show 0 ≤ (s.card : ℤ) by omega)]
  · have ha := Finset.sum_le_sum (s := s) (fun i _ => mixed_local (u i) (v i) d (by omega))
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at ha
    apply le_of_mul_le_mul_left _ (show 0 < d - 1 by omega)
    nlinarith only [mul_le_mul_of_nonneg_left ha hD.le, mul_le_mul_of_nonneg_left hdisc hD.le,
      mul_le_mul_of_nonneg_left hn (mul_nonneg (show 0 ≤ d - 1 by omega) he),
      mul_le_mul_of_nonneg_left hδ (mul_nonneg (show 0 ≤ d - 1 by omega)
        (show 0 ≤ (s.card : ℤ) by omega))]

#print axioms two_total
#print axioms mixed_total

end ProximityGap.PrizeContactDiscriminant
