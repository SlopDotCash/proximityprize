/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Shortening a list with repeated fractional linear observations

These lemmas check the two collision comparisons and the two forms of
the shortening bound from the companion note. All masses are measured
in units of a fibre. The correspondence and its intersection estimates
are inputs to the comparisons.
-/

set_option autoImplicit false
namespace ProximityGap.ListMobiusRows

/-- Fixing the whole observation class never costs more than the
last available fraction in the backwards estimate. -/
theorem hit_fraction (a b : ℝ) (ab : a ≤ b) (hb : b ≤ 29) :
    (339/10-b)/(256-b) ≤ (339/10-a)/(256-a) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- A cumulative mass just before a selection, bounded from the end
of the sequence. The extra amount covers the last class. -/
theorem backward (a finish steps : ℝ)
    (cost : a + steps * (19 / 20) ≤ finish) (target : finish ≤ 29) :
    a ≤ (30-steps)*(19/20) + 1/2 := by
  linarith

/-- Dyadic orders below one leave just three ranges for a normalized
symmetry group. The hypotheses use divisibility only in the two
largest cases. -/
theorem ranges (t s : ℝ) (ht : t < 1)
    (dyadic : s ≤ 1 / 8 ∨ s = 1 / 4 ∨ s = 1 / 2)
    (divides : ∃ j : ℕ, 0 < j ∧ t = j * s) :
    s ≤ 1/8 ∨ (s ≤ 1/4 ∧ t ≤ 3/4) ∨ (s = 1/2 ∧ t = 1/2) := by
  obtain ⟨j, hj, eq⟩ := divides
  rcases dyadic with hs|hs|hs
  · exact Or.inl hs
  · rw [hs] at eq
    have : (j:ℝ) < 4 := by linarith
    have h : j < 4 := by exact_mod_cast this
    have h' : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
    exact Or.inr (Or.inl ⟨hs.le, by linarith⟩)
  · rw [hs] at eq
    have : (j:ℝ) < 2 := by linarith
    have h : j < 2 := by exact_mod_cast this
    rw [show j = 1 by omega] at eq
    exact Or.inr (Or.inr ⟨hs, by norm_num at eq; exact eq⟩)

/-- Once 28.5 units have been fixed, even the accidental pairs from
two bidegree equations, with rounding for exceptional sites, cannot account for the observed
coincidences of the remaining fractional linear rows at any index below one. -/
theorem shortened_collision (L t s : ℝ) (hL : 216 ≤ L)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hr : s ≤ 1 / 8 ∨ (s ≤ 1 / 4 ∧ t ≤ 3 / 4) ∨ (s = 1 / 2 ∧ t = 1 / 2)) :
    2*(707/100-t)^2 + L*s + 512/7*(t-s) + 34*(t-s)^2 < L^2/239 := by
  have inc : 216^2/239 - 216*s ≤ L^2/239 - L*s := by
    nlinarith [mul_nonneg (show 0 ≤ L-216 by linarith)
      (show 0 ≤ L+216-239*s by linarith)]
  have a : (t-s)^2 ≤ t-s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 1-(t-s) by linarith)]
  have b : t^2 ≤ t := by nlinarith [mul_nonneg (le_trans hs hst) (sub_nonneg.mpr ht)]
  rcases hr with h|⟨h,u⟩|⟨h,u⟩
  · linarith
  · linarith
  · subst s
    subst t
    linarith

/-- After discarding the zeros of a common direction, even 289
parameter values cannot account for the surviving grid at low index. -/
theorem affine_collision (L t s : ℝ) (hL : 223 ≤ L)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 32 / 37) (h : s ≤ 1 / 4) :
    L*s + 512/7*(t-s) + 34*(t-s)^2 < L^2/289 := by
  have inc : 223^2/289 - 223*s ≤ L^2/289 - L*s := by
    nlinarith [mul_nonneg (show 0 ≤ L-223 by linarith)
      (show 0 ≤ L+223-289*s by linarith)]
  have a : (t-s)^2 ≤ t-s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 1-(t-s) by linarith)]
  linarith

/-- Every uncancelled pole contributes to one section number. The
sum of the extra charges controls the loss in the finite count. -/
theorem missed_subset_payment (M u c degrees total discarded kept poles : ℝ)
    (degree : degrees = M * (u - c) + total + poles)
    (accounting : total = discarded + kept)
    (mass : discarded ≤ M * (c - u)) (few : poles ≤ M / 100) :
    M*99/100 ≤ M + kept - degrees := by
  linarith

/-- A direction obtained from 17 survivors and a dimension witness
of size at most 47 need only remove their own exceptions. -/
theorem remaining_sites (h err : ℝ) (hh : 0 ≤ h) (he : err ≤ h / 200) :
    223*h ≤ 256*h - h/10 - 32*h - (17+47)*err := by
  linarith

/-- The quadratic leading term of a nonaffine relation forces a zero
at one end of an observation pair. -/
theorem leading {K : Type*} [Field K] (c x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : c * x * y = 0) : c = 0 :=
  (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hy)).resolve_right hx

#print axioms hit_fraction
#print axioms backward
#print axioms ranges
#print axioms shortened_collision
#print axioms affine_collision
#print axioms missed_subset_payment
#print axioms remaining_sites
#print axioms leading

end ProximityGap.ListMobiusRows
