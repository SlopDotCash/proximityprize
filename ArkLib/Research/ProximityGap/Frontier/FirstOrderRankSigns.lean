/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict signs for the two first-order rank majorants

These are the leading coefficients in the full-row estimate of
`docs/research/proximity-gap/short-first-order.md`, with denominators cleared.
The proof uses rational tangents instead of optimizing over radicals.
The reduction from local ranks to these two polynomial tests remains external.
-/

namespace ProximityGap.FirstOrderRankSigns

private def tangent (a b c d t x : ℚ) : ℚ :=
  a*t^3 + b*t^2 + c*t + d + (3*a*t^2 + 2*b*t + c)*(x-t)

private theorem below (a b c d t l x : ℚ) (h₀ : l ≤ x) (h₁ : x ≤ l+1/2)
    (ha : 0 ≤ a) (hb : a*(l+1/2+2*t)+b ≤ 0)
    (hl : tangent a b c d t l ≤ -1) (hr : tangent a b c d t (l+1/2) ≤ -1) :
    a*x^3 + b*x^2 + c*x + d < 0 := by
  have h : a*(x+2*t)+b ≤ 0 := by
    linarith only [hb, mul_le_mul_of_nonneg_left h₁ ha]
  have e := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x-t)) h
  have yl := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h₁)
  have yr := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h₀)
  unfold tangent at yl yr
  linarith only [e, yl, yr]

/-- For length `n`, agreement threshold `A`, and weights `P = nρ`, `D = nδ`,
the quadratic and cubic bounds are scaled respectively by `3nD` and `24nD`.
The argument `x` represents the ratio of retained derivative cap to multiplicity. -/
def StrictSigns (n A P D : ℚ) : Prop :=
  (∀ x : ℚ, 0 ≤ x → x ≤ 1/2 →
    (P^2-2*n*D)*x^2 + 3*(n*D-A*P)*x + 3*(A^2-D*n) < 0) ∧
  (∀ x : ℚ, 1/2 ≤ x → x ≤ 1 →
    4*P^2*x^3 + (-12*A*P)*x^2 + (12*A^2-6*n*D)*x + -(n*D) < 0)

private theorem certify (n A P D t u : ℚ)
    (h₀ : P^2-2*n*D ≤ 0)
    (h₁ : tangent 0 (P^2-2*n*D) (3*(n*D-A*P)) (3*(A^2-D*n)) t 0 ≤ -1)
    (h₂ : tangent 0 (P^2-2*n*D) (3*(n*D-A*P)) (3*(A^2-D*n)) t (1/2) ≤ -1)
    (h₃ : 4*P^2*(1+2*u)+(-12*A*P) ≤ 0)
    (h₄ : tangent (4*P^2) (-12*A*P) (12*A^2-6*n*D) (-(n*D)) u (1/2) ≤ -1)
    (h₅ : tangent (4*P^2) (-12*A*P) (12*A^2-6*n*D) (-(n*D)) u 1 ≤ -1) :
    StrictSigns n A P D := by
  constructor
  · intro x hx hy
    have r := below 0 _ _ _ t 0 x hx (by simpa using hy) le_rfl
      (by simpa using h₀) h₁ (by simpa using h₂)
    simpa using r
  · intro x hx hy
    have one : (1:ℚ)/2 + 1/2 = 1 := by norm_num
    exact below _ _ _ _ u (1/2) x hx (by rwa [one])
      (mul_nonneg (by norm_num) (sq_nonneg P)) (by rwa [one]) h₄ (by rwa [one])

/-- At rate 1/2, both leading coefficients are negative at 332,969,544 errors. -/
theorem half :
    StrictSigns (2^30) (2^30 - 332969544) (536870912-2) (536870912-2) := by
  apply certify _ _ _ _ (77525513150387/250000000000000) (1/2) <;> norm_num [tangent]

#print axioms half

/-- At rate 1/4, both leading coefficients are negative at 570,379,882 errors. -/
theorem quarter :
    StrictSigns (2^30) (2^30 - 570379882) (268435456-2) (268435456-1) := by
  apply certify _ _ _ _ (455320852381199/1000000000000000) (1/2) <;> norm_num [tangent]

#print axioms quarter

/-- At rate 1/8, both leading coefficients are negative at 731,154,483 errors. -/
theorem eighth :
    StrictSigns (2^30) (2^30 - 731154483) (134217728-2) (134217728-1) := by
  apply certify _ _ _ _ (1/2) (552474611289421/1000000000000000) <;> norm_num [tangent]

#print axioms eighth

/-- At rate 1/16, both leading coefficients are negative at 839,549,999 errors. -/
theorem sixteenth :
    StrictSigns (2^30) (2^30 - 839549999) (67108864-2) (67108864-1) := by
  apply certify _ _ _ _ (1/2) (330651525320981/500000000000000) <;> norm_num [tangent]

#print axioms sixteenth

/-- Twice the ordinate weight times the sum of the lower parabolas. -/
def source (w h d : ℚ) : ℚ :=
  (h+1)*w*(w+d) - (d-1)*(2*w+d)*h*(h+1)/2 + (d-1)^2*h*(h+1)*(2*h+1)/6

/-- Closed local rank expression for even multiplicity and integral cap. -/
def contact (m h : ℚ) : ℚ :=
  let a := min (m/2) h
  (h+1)*m*(m+1)/2 - (a*(m-1)*h - (m-1+2*h)*a*(a-1)/2 + a*(a-1)*(2*a-1)/3)

/-- Positive arithmetic margins for the ordinary and tilted tests. Use the
larger real bound w / (d-1) in place of the integer degree cutoff. -/
def Predecessor (n k e h : ℚ) : Prop :=
  let d := k-1
  let m := 10^10
  let H := 10^20
  let w := m*(n-e+1)
  let cost := 2*d*n*contact m h
  w-(d-1)*h > d*m ∧ source w h d > cost ∧
    (H+1-w/(d-1))*source w h d > (H+1)*cost

/-- Concrete positive comparisons one error below the four sign obstructions. -/
theorem predecessors :
    Predecessor (2^30) (2^29) 332969544 3101020527 ∧
    Predecessor (2^30) (2^28) 570379882 4553208515 ∧
    Predecessor (2^30) (2^27) 731154483 5524746187 ∧
    Predecessor (2^30) (2^26) 839549999 6613030655 := by
  norm_num [Predecessor, contact, source, min_def]

#print axioms predecessors

end ProximityGap.FirstOrderRankSigns
