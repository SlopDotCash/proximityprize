/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/


import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A triangle of square-root charts recovers the original sign

Apply the identity to roots at two finite branch sites. The other
comparison in each coordinate is with the chart at infinity.
-/

namespace ProximityGap.PaleyChartTriangle

variable {K R : Type*} [Field K] [CommMonoid R]
variable {u v c d δ : K}

private theorem sum_ne (h : u ^ 2 - c ^ 2 = δ) (hδ : δ ≠ 0) : u + c ≠ 0 := by
  intro e
  apply hδ
  linear_combination (u - c) * e - h

theorem comparison (h : u ^ 2 - c ^ 2 = δ) (k : v ^ 2 - d ^ 2 = δ)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    (2 * ((u+c)*c) * ((v+d)*d)) * ((u-v)*(u/c-v/d)*(c-d)) =
      (-δ) * ((u+c)-(v+d))^2 * (c^2-d^2) := by
  have e : 2 * (u+c) * (v+d) * (u*d-v*c) = δ * ((v+d)^2-(u+c)^2) := by
    linear_combination (v+d)^2 * h - (u+c)^2 * k
  have f : (u-v) * ((u+c)+(v+d)) = ((u+c)-(v+d)) * (c+d) := by
    linear_combination h - k
  have g : (u/c-v/d)*(c*d) = u*d-v*c := by
    rw [div_sub_div _ _ hc hd, div_mul_cancel₀ _ (mul_ne_zero hc hd), mul_comm c v]
  calc
    _ = (u-v)*(c-d)*(2 * (u+c) * (v+d) * (u*d-v*c)) := by
      rw [← g]
      ring
    _ = _ := by
      rw [e]
      linear_combination -δ * ((u+c)-(v+d)) * (c-d) * f

theorem triangle (χ : K → R) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    (hs : ∀ a : K, a ≠ 0 → χ (a^2) = 1)
    (h : u ^ 2 - c ^ 2 = δ) (k : v ^ 2 - d ^ 2 = δ)
    (hδ : δ ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h2 : (2 : K) ≠ 0) (hxy : c^2 ≠ d^2) :
    χ (u-v) * χ (u/c-v/d) * χ (c-d) =
      χ (2 : K) * χ ((u+c)*c) * χ ((v+d)*d) * (χ (-δ) * χ (c^2-d^2)) := by
  have hu := sum_ne h hδ
  have hv := sum_ne k hδ
  have hne : (u+c)-(v+d) ≠ 0 := by
    intro ez
    have eq := sub_eq_zero.mp ez
    have rev : u-c = v-d := by
      apply mul_left_cancel₀ hu
      linear_combination h - k - (v-d)*ez
    have eqc : c = d := by
      apply mul_left_cancel₀ h2
      linear_combination eq - rev
    exact hxy (congrArg (fun a => a^2) eqc)
  have hn := mul_ne_zero (mul_ne_zero h2 (mul_ne_zero hu hc)) (mul_ne_zero hv hd)
  have e := congrArg χ (congrArg (fun z => (2 * ((u+c)*c) * ((v+d)*d)) * z)
    (comparison h k hc hd))
  rw [← mul_assoc, ← sq, hm, hs _ hn, one_mul, hm _ (-δ * _ * _),
    hm (-δ * _) _, hm (-δ) _, hs _ hne, mul_one] at e
  simpa only [hm] using e

#print axioms comparison
#print axioms triangle

end ProximityGap.PaleyChartTriangle
