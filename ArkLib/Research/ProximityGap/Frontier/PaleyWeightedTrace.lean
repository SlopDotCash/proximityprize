/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted interpolation and the fourth trace

The scalar test uses an arbitrary sign vector as a center. Its two punctures
give the input inequalities for each row, with the row switched so c ≥ 0.
The final inequality optimizes the parameter in weighted Cauchy–Schwarz.
-/

namespace ProximityGap.PaleyWeightedTrace

/-- Invert the two puncture inequalities. For a large square root s,
use the separate cap supplied by Cauchy–Schwarz on the signed indicators. -/
theorem center (d h c B s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2) (hsq : s^2 = 2*B)
    (cap : c ≤ d + 3/4) (left : 2*(h-c) ≤ B)
    (right : 2*(c-h) + (max (h-d) 0)^2 ≤ B) :
    c ≤ d + s - B/2 := by
  by_cases hl : 1 ≤ s
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3-s by linarith)]
  by_cases hh : h ≤ d
  · nlinarith [sq_nonneg (max (h-d) 0)]
  rw [max_eq_left (by linarith : 0 ≤ h-d)] at right
  have hu : h-d ≤ s := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < h-d+s by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2-s-(h-d) by linarith)]

/-- With the leading singular response X as a weight, the cost on its
complement is bounded by the gap from the two-eigenvalue trace bound. -/
theorem weighted {ι : Type*} (S : Finset ι) (μ B h c X : ι → ℝ) (T r : ℝ)
    (hn : ∀ i ∈ S, 0 ≤ μ i * X i)
    (hd : ∀ i ∈ S, 2*(h i - c i) ≤ B i)
    (hb : ∑ i ∈ S, μ i * B i = 1 - T)
    (hh : ∑ i ∈ S, μ i * X i * h i = r)
    (hc : ∑ i ∈ S, μ i * X i * c i = r^2) :
    ∑ i ∈ S, μ i * (1 - X i) * B i ≤ 1 - T - 2*r*(1-r) := by
  calc
    _ ≤ ∑ i ∈ S, (μ i * B i - 2*(μ i * X i * h i - μ i * X i * c i)) := by
      apply Finset.sum_le_sum
      intro i hi
      linarith [mul_le_mul_of_nonneg_left (hd i hi) (hn i hi)]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hb, hh, hc]
      ring

/-- Optimize the parameter after clearing the Cauchy–Schwarz estimate.
Here x² = F M, y² = U v, and a is specified by a y = v (x-y). -/
theorem optimize (D F M U v a x y : ℝ) (hv : 0 < v) (ha : 0 < a)
    (hx : x^2 = F*M) (hy : y^2 = U*v) (ho : a*y = v*(x-y))
    (bound : a*F*(a+v+M) ≤ (D + a*(F+U))*(a+v)) :
    (x-y)^2 ≤ D := by
  have he : v*((a+v)*((x-y)^2+a*U) - a*x^2) = 0 := by
    calc
      _ = (v*(x-y)-a*y)^2 + a*(a+v)*(U*v-y^2) := by ring
      _ = 0 := by rw [ho, hy, sub_self, sub_self]; ring
  have e := (mul_eq_zero.mp he).resolve_left hv.ne'
  rw [hx] at e
  apply le_of_mul_le_mul_left _ (add_pos ha hv)
  linarith

#print axioms center
#print axioms weighted
#print axioms optimize

end ProximityGap.PaleyWeightedTrace
