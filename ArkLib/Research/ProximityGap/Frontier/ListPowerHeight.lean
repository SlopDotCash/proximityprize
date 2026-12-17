/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Contact energy in a list of scalar messages

Arithmetic lemmas for the local height arguments. In the rational
case the variables y and s denote the scaled mass and the integral
slope respectively. The proof of the tree identities is in the note.
-/

set_option autoImplicit false
namespace ProximityGap.ListPowerHeight

/-- Moving probability mass off the hit cluster saves at least
the first layer of contact, before deleting diagonal terms. -/
theorem hit_saving (x r : ℚ) :
    2*x*r-r^2 ≤ x^2-(max 0 (x-r))^2 := by
  rcases le_total 0 (x-r) with h | h
  · rw [max_eq_right h]
    exact le_of_eq (by ring)
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (x-r)]

/-- The eighth-rate energy saving. Here err includes diagonal loss. -/
theorem saving (D k t err : ℚ) (hD : D ≤ k - 1) (ht : 17 * k / 16 ≤ t)
    (he : err ≤ 1 / 12100) :
    k/1760 + 1/55 ≤ D-((111/110)^2*D-2*(111/110)*(1/110)*t
      +(1/110)^2*(8*k)+err) := by
  linarith

/-- Clearing the positive factor 1-z from the weighted pole bound. -/
theorem power_bound (D k H j C z : ℚ) (hD : D ≤ k) (hj : 0 ≤ j)
    (hz : 0 ≤ z) (hH : 0 ≤ H)
    (hs : k / 1760 + 1 / 55 ≤ D - C) (hc : (1 - z) * (j * D - H) ≤ j * C) :
    j*(k/1760+1/55-z*k) ≤ H := by
  linarith only [hc, mul_le_mul_of_nonneg_left hs hj,
    mul_le_mul_of_nonneg_left hD (mul_nonneg hj hz), mul_nonneg hz hH]

/-- The two child groups in a contact tree. Denominators are cleared. -/
theorem slope (j l a : ℚ) :
    l*(j-l) ≤ j*((j-l)*a^2+l*(1-a)^2) := by
  nlinarith only [sq_nonneg (j*a-l)]

/-- The endpoint where the full hit cluster uses exactly one layer.
Here d is j minus its number of root anchors and z is the miss mass. -/
theorem endpoint (j d z : ℚ) (hj : 29 ≤ j) :
    0 ≤ d^2 - (2*j-114/113)*d*z + j*(j-1)*z^2 := by
  have h : 0 ≤ j*(114/113-1) - (114/113)^2/4 := by linarith
  linarith only [sq_nonneg (d-(j-(114/113)/2)*z), mul_nonneg h (sq_nonneg z)]

theorem gate (k t : ℚ) (ht : 17 * k / 16 ≤ t) :
    k+k/904 ≤ (114/113)*t - (114/113-1)*(8*k) := by
  linarith

/-- Loss when the diagonal terms of a local energy are omitted. -/
theorem diagonal (y s r : ℚ) (hr : 0 ≤ r) (hu : r ≤ 1 / 4)
    (hy : r ≤ y) (hs : s = 0 ∨ 1 ≤ s) :
    -4*r*y*(y-r) ≤ (y-s)^2-y*r := by
  have hn : 0 ≤ y := le_trans hr hy
  by_cases big : 1/2 ≤ y
  · linarith only [sq_nonneg (y-s), mul_nonneg (mul_nonneg hr hn)
      (show 0 ≤ 4*(y-r)-1 by linarith)]
  have base := mul_nonneg (mul_nonneg hr hn) (sub_nonneg.mpr hy)
  rcases hs with h | h
  · subst s
    linarith only [base, mul_nonneg hn (sub_nonneg.mpr hy)]
  · have h₁ : 1/2 ≤ s-y := by linarith
    have h₂ : y*r ≤ (1/2)*(1/4) :=
      mul_le_mul (le_of_not_ge big) hu hr (by norm_num)
    nlinarith only [h₂, base, mul_self_le_mul_self (by norm_num : (0:ℚ) ≤ 1/2) h₁]

/-- Rooted subtrees below a word residue have two possible
integer boundary values. Both give the same first-order price. -/
theorem boundary_zero (P L E : ℚ) (he : (max 0 (L - P)) ^ 2 ≤ E) :
    P-1/4 ≤ E+2*P-L := by
  rcases le_total 0 (L-P) with h | h
  · rw [max_eq_right h] at he
    linarith only [he, sq_nonneg (L-P-1/2)]
  · rw [max_eq_left h] at he
    linarith

theorem boundary_one (P S T E : ℚ) (he : (P - S - T) ^ 2 + T ≤ E) :
    P-1/4 ≤ E+S := by
  linarith only [he, sq_nonneg (P-S-T-1/2)]

#print axioms hit_saving
#print axioms saving
#print axioms power_bound
#print axioms slope
#print axioms endpoint
#print axioms gate
#print axioms diagonal
#print axioms boundary_zero
#print axioms boundary_one

end ProximityGap.ListPowerHeight
