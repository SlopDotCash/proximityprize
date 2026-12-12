/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A four-trace inequality for a finite spectrum

Each entry is given by its real and imaginary parts. The only pointwise assumption is
membership in the closed unit disk. This includes missing roots and zero padding.
The aggregation lemmas combine the inequality with lower bounds on mixed moments.
-/

namespace ProximityGap.PaleyFourTraces

open Finset

/-- Real parts of powers two through four of a complex number. -/
def second (x y : ℝ) : ℝ := x ^ 2 - y ^ 2

def third (x y : ℝ) : ℝ := x ^ 3 - 3 * x * y ^ 2

def fourth (x y : ℝ) : ℝ := x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4

/-- On the boundary there is equality. The defect for smaller radii is nonnegative. -/
theorem disk (x y d X : ℝ) (hr : x ^ 2 + y ^ 2 ≤ 1) :
    2 * (d * x + X * second x y) ^ 2 ≤
      d ^ 2 * (1 + second x y) + 2 * d * X * (x + third x y) +
        X ^ 2 * (1 + fourth x y) := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (add_nonneg (sq_nonneg (d + X * x))
    (mul_nonneg (sq_nonneg X) (add_nonneg zero_le_one (sq_nonneg y))))
  unfold second third fourth
  linarith only [h]

/-- The pointwise variance bound with the four traces normalized by a common spectrum. -/
theorem variance {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hr : ∀ i ∈ s, x i ^ 2 + y i ^ 2 ≤ 1) (D d X Y Z T : ℝ)
    (hD : (s.card : ℝ) = D) (hX : ∑ i ∈ s, x i = -X)
    (hY : ∑ i ∈ s, second (x i) (y i) = -Y)
    (hZ : ∑ i ∈ s, third (x i) (y i) = -Z)
    (hT : ∑ i ∈ s, fourth (x i) (y i) = -T) :
    (2 * d ^ 2 + 2 * D * d - D ^ 2) * X ^ 2 + 4 * d * X ^ 2 * Y +
      2 * D * d * X * Z + D * X ^ 2 * T + 2 * X ^ 2 * Y ^ 2 ≤
        D * d ^ 2 * (D - Y) := by
  have hnon : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  let f := fun i => d * x i + X * second (x i) (y i)
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hD] at hcs
  have hf : ∑ i ∈ s, f i = d * -X + X * -Y := by
    simp only [f, sum_add_distrib, ← mul_sum, hX, hY]
  rw [hf] at hcs
  have h := sum_le_sum (s := s)
    (fun i hi => disk (x i) (y i) d X (hr i hi))
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    hD, hX, hY, hZ, hT] at h
  change 2 * (∑ i ∈ s, f i ^ 2) ≤ _ at h
  linarith only [hcs, mul_le_mul_of_nonneg_left h hnon]

/-- Sum the pointwise bound over equally likely tuples. The error term covers
tuples of entirely even multiplicity. The mixed moment inputs are explicit. -/
theorem aggregate {ι : Type*} (s : Finset ι) (X Y Z T E : ι → ℝ)
    (D d k k₄ c : ℝ) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hv : ∀ i ∈ s, (2 * d ^ 2 + 2 * D * d - D ^ 2) * X i ^ 2 +
      4 * d * (X i ^ 2 * Y i) + 2 * D * d * (X i * Z i) +
      D * (X i ^ 2 * T i) + 2 * (X i ^ 2 * Y i ^ 2) ≤
        D * d ^ 2 * (D - Y i) + E i)
    (hY : s.card * k ≤ ∑ i ∈ s, Y i)
    (hXY : k * (∑ i ∈ s, X i ^ 2) ≤ ∑ i ∈ s, X i ^ 2 * Y i)
    (hXZ : 0 ≤ ∑ i ∈ s, X i * Z i)
    (hXT : k₄ * (∑ i ∈ s, X i ^ 2) ≤ ∑ i ∈ s, X i ^ 2 * T i)
    (hYY : c * (∑ i ∈ s, X i ^ 2) ≤ ∑ i ∈ s, X i ^ 2 * Y i ^ 2) :
    (2 * d ^ 2 + 2 * D * d - D ^ 2 + 4 * d * k + D * k₄ + 2 * c) *
      (∑ i ∈ s, X i ^ 2) ≤ s.card * D * d ^ 2 * (D - k) + ∑ i ∈ s, E i := by
  have h := sum_le_sum hv
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left hY (mul_nonneg hD (sq_nonneg d))
  have h₂ := mul_le_mul_of_nonneg_left hXY hd
  have h₃ := mul_nonneg (mul_nonneg hD hd) hXZ
  have h₄ := mul_le_mul_of_nonneg_left hXT hD
  linarith only [h, h₁, h₂, h₃, h₄, hYY]

/-- Weight the first harmonic by the first trace. The largest extension weight
in this version is four, reducing the cost of exceptional tuples. -/
theorem dual {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hr : ∀ i ∈ s, x i ^ 2 + y i ^ 2 ≤ 1) (D b X Y Z T : ℝ)
    (hD : (s.card : ℝ) = D) (hX : ∑ i ∈ s, x i = -X)
    (hY : ∑ i ∈ s, second (x i) (y i) = -Y)
    (hZ : ∑ i ∈ s, third (x i) (y i) = -Z)
    (hT : ∑ i ∈ s, fourth (x i) (y i) = -T) :
    2 * (X ^ 2 + b * Y) ^ 2 ≤ D * (X ^ 2 * (D - Y) -
      2 * b * X * (X + Z) + b ^ 2 * (D - T)) := by
  have hnon : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  let f := fun i => X * x i + b * second (x i) (y i)
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hD] at hcs
  have hf : ∑ i ∈ s, f i = X * -X + b * -Y := by
    simp only [f, sum_add_distrib, ← mul_sum, hX, hY]
  rw [hf] at hcs
  have h := sum_le_sum (s := s)
    (fun i hi => disk (x i) (y i) X b (hr i hi))
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    hD, hX, hY, hZ, hT] at h
  change 2 * (∑ i ∈ s, f i ^ 2) ≤ _ at h
  linarith only [hcs, mul_le_mul_of_nonneg_left h hnon]

/-- The fourth moment can be bounded either by the square of the second
moment or by counting repeated labels. Leave its lower bound explicit. -/
theorem dual_aggregate {ι : Type*} (s : Finset ι) (X Y Z T E : ι → ℝ)
    (D b k k₄ c L : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hv : ∀ i ∈ s, 2 * (X i ^ 4) + (4 * b + D) * (X i ^ 2 * Y i) +
      2 * D * b * (X i * Z i) + 2 * b ^ 2 * Y i ^ 2 + D * b ^ 2 * T i ≤
      (D ^ 2 - 2 * D * b) * X i ^ 2 + D ^ 2 * b ^ 2 + E i)
    (hX : L ≤ ∑ i ∈ s, X i ^ 4)
    (hXY : k * (∑ i ∈ s, X i ^ 2) ≤ ∑ i ∈ s, X i ^ 2 * Y i)
    (hXZ : 0 ≤ ∑ i ∈ s, X i * Z i)
    (hYY : s.card * c ≤ ∑ i ∈ s, Y i ^ 2)
    (hT : s.card * k₄ ≤ ∑ i ∈ s, T i) :
    2 * L + ((4 * b + D) * k + 2 * D * b - D ^ 2) * (∑ i ∈ s, X i ^ 2) ≤
      s.card * (D ^ 2 - 2 * c - D * k₄) * b ^ 2 + ∑ i ∈ s, E i := by
  have h := sum_le_sum hv
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left hXY (show 0 ≤ 4 * b + D by linarith)
  have h₂ := mul_nonneg (mul_nonneg hD hb) hXZ
  have h₃ := mul_le_mul_of_nonneg_left hYY (sq_nonneg b)
  have h₄ := mul_le_mul_of_nonneg_left hT (mul_nonneg hD (sq_nonneg b))
  linarith only [h, hX, h₁, h₂, h₃, h₄]

#print axioms dual
#print axioms dual_aggregate
#print axioms variance
#print axioms aggregate

end ProximityGap.PaleyFourTraces
