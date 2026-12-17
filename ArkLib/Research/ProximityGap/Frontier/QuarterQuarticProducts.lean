/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! # The two surviving coefficients of a squared quartic

Use the outer variable for the horizontal displacement and the inner variable
for the vertical displacement. These identities need only the indicated
coefficient vanishings. In particular, all the other terms of each factor
are arbitrary. The final identity applies after two intersections.
-/

set_option autoImplicit false
namespace ProximityGap.QuarterQuarticProducts

open Polynomial
variable {K : Type*} [CommRing K]

private theorem mul0 (p q : K[X]) :
    (p * q).coeff 0 =
      p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem mul1 (p q : K[X]) :
    (p * q).coeff 1 =
      p.coeff 0 * q.coeff 1 +
      p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem mul2 (p q : K[X]) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 +
      p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem mul3 (p q : K[X]) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 +
      p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 +
      p.coeff 3 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem mul4 (p q : K[X]) :
    (p * q).coeff 4 =
      p.coeff 0 * q.coeff 4 +
      p.coeff 1 * q.coeff 3 +
      p.coeff 2 * q.coeff 2 +
      p.coeff 3 * q.coeff 1 +
      p.coeff 4 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem mul5 (p q : K[X]) :
    (p * q).coeff 5 =
      p.coeff 0 * q.coeff 5 +
      p.coeff 1 * q.coeff 4 +
      p.coeff 2 * q.coeff 3 +
      p.coeff 3 * q.coeff 2 +
      p.coeff 4 * q.coeff 1 +
      p.coeff 5 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

variable (h l f a b : K[X][X])
variable (hf00 : (f.coeff 0).coeff 0 = 0) (hf01 : (f.coeff 0).coeff 1 = 0)
  (hf02 : (f.coeff 0).coeff 2 = 0) (hf10 : (f.coeff 1).coeff 0 = 0)

include hf00 hf01 hf02 hf10

/-- First surviving coefficient, used to force the mixed term to be nonzero. -/
theorem first (hl00 : (l.coeff 0).coeff 0 = 0) :
    ((h * l * (f * f)).coeff 1).coeff 5 =
      2 * (h.coeff 0).coeff 0 * (l.coeff 0).coeff 1 *
        (f.coeff 0).coeff 3 * (f.coeff 1).coeff 1 := by
  simp only [mul5, mul4, mul3, mul2, mul1, mul0, coeff_add,
    hf00, hf01, hf02, hf10, hl00, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- Second surviving coefficient, used to force the linear combination to vanish. -/
theorem second (hl00 : (l.coeff 0).coeff 0 = 0) :
    ((h * l * (f * f)).coeff 2).coeff 3 =
      (h.coeff 0).coeff 0 * (l.coeff 0).coeff 1 * ((f.coeff 1).coeff 1) ^ 2 := by
  simp only [mul3, mul2, mul1, mul0, coeff_add,
    hf00, hf01, hf02, hf10, hl00, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- Two quadratics specializing to multiples of the square of the vertical
variable exclude the coefficient forced by the first identity. -/
theorem split (ha00 : (a.coeff 0).coeff 0 = 0) (ha01 : (a.coeff 0).coeff 1 = 0)
    (hb00 : (b.coeff 0).coeff 0 = 0) (hb01 : (b.coeff 0).coeff 1 = 0) :
    ((f * (a * b)).coeff 1).coeff 4 = 0 := by
  simp only [mul4, mul3, mul2, mul1, mul0, coeff_add, hf00, hf01, hf02, hf10,
    ha00, ha01, hb00, hb01, zero_mul, mul_zero, add_zero, zero_add]

variable [NoZeroDivisors K]
  (hh : (h.coeff 0).coeff 0 ≠ 0) (hl00 : (l.coeff 0).coeff 0 = 0)
  (hl : (l.coeff 0).coeff 1 ≠ 0) (hf11 : (f.coeff 1).coeff 1 ≠ 0)

include hh hl00 hl hf11

/-- The second horizontal equation excludes the exceptional shape for the
linear combination at any regular high site. -/
theorem exclude_combination (heq : ((h * l * (f * f)).coeff 2).coeff 3 = 0) : False := by
  rw [second h l f hf00 hf01 hf02 hf10 hl00] at heq
  exact mul_ne_zero (mul_ne_zero hh hl) (pow_ne_zero 2 hf11) heq

/-- At the high site retained by both intersections, the first horizontal
equation contradicts the split factorization of the mixed term. -/
theorem exclude_mixed (htwo : (2 : K) ≠ 0) (hf03 : (f.coeff 0).coeff 3 ≠ 0)
    (ha00 : (a.coeff 0).coeff 0 = 0) (ha01 : (a.coeff 0).coeff 1 = 0)
    (hb00 : (b.coeff 0).coeff 0 = 0) (hb01 : (b.coeff 0).coeff 1 = 0)
    (heq : ((f * (a * b)).coeff 1).coeff 4 +
      2 * ((h * l * (f * f)).coeff 1).coeff 5 = 0) : False := by
  rw [split f a b hf00 hf01 hf02 hf10 ha00 ha01 hb00 hb01, zero_add,
    first h l f hf00 hf01 hf02 hf10 hl00] at heq
  exact mul_ne_zero htwo (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hh) hl) hf03) hf11) heq

#print axioms exclude_combination
#print axioms exclude_mixed
#print axioms first
#print axioms second
#print axioms split

end ProximityGap.QuarterQuarticProducts
