/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact positive-kernel prices for weak cubic heads

The Gram positivity and polynomial certificates below are kernel checked.
The support geometry, the ordered-pair realization of the three kernels,
and assembly into MCA remain written in `sixteen-cubic-overlap.md`.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicOverlap
open Finset

/-- The sum of a finite Gram matrix is a sum of squares. -/
theorem gram_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℚ) : 0 ≤ ∑ i, ∑ k, ∑ j, v i j * v k j := by
  calc
    0 ≤ ∑ j, (∑ i, v i j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ i, ∑ k, ∑ j, v i j * v k j := by
      simp_rw [pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]

def g₁ (t : ℚ) : ℚ := (t - 4) / 4
def g₂ (t : ℚ) : ℚ := (15 * t ^ 2 - 120 * t + 224) / 224
def g₃ (t : ℚ) : ℚ := (t - 4) * (13 * t ^ 2 - 104 * t + 168) / 672
def cubicPrice (t : ℚ) : ℚ := 3 * (t - 4) * (t - 2) * (t - 1) / 16
def quadraticPrice (t : ℚ) : ℚ := 15 * t * (t - 4) / 16

/-- Positive coefficients in the degree-three Gram expansion. -/
theorem cubic_expansion (t : ℚ) :
    cubicPrice t = 1 + (177 / 26) * g₁ t + 14 * g₂ t + (126 / 13) * g₃ t := by
  unfold cubicPrice g₁ g₂ g₃
  ring

/-- The two-kernel price gives the thirty-support boundary. -/
theorem quadratic_expansion (t : ℚ) :
    quadraticPrice t = 1 + 15 * g₁ t + 14 * g₂ t := by
  unfold quadraticPrice g₁ g₂
  ring

/-- Nonpositive overlaps can be dropped; five and six are the only costs. -/
theorem cubic_off_diagonal (t : ℕ) (ht : t ≤ 6) :
    cubicPrice t ≤ (if t = 5 then (9 / 4 : ℚ) else 0) +
      (if t = 6 then (15 / 2 : ℚ) else 0) := by
  interval_cases t <;> norm_num [cubicPrice]

theorem quadratic_off_diagonal (t : ℕ) (ht : t ≤ 4) :
    quadraticPrice t ≤ 0 := by
  interval_cases t <;> norm_num [quadraticPrice]

/-- The local six-core and five-core packing charges. -/
theorem local_price {n₅ n₆ : ℕ} (h₆ : n₆ ≤ 4) (h₅ : n₅ + 2 * n₆ ≤ 16) :
    (9 / 4 : ℚ) * n₅ + (15 / 2 : ℚ) * n₆ ≤ 48 := by
  have h₆' : (n₆ : ℚ) ≤ 4 := by exact_mod_cast h₆
  have h₅' : (n₅ : ℚ) + 2 * n₆ ≤ 16 := by exact_mod_cast h₅
  linarith

theorem weak_eight_bound {n : ℕ} {energy : ℚ}
    (lo : (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ (159 / 2 : ℚ) * n) : n ≤ 79 := by
  by_contra h
  have hn : 80 ≤ n := by omega
  have hn' : (80 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem five_core_bound {n : ℕ} {energy : ℚ}
    (lo : (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ (135 / 2 : ℚ) * n) : n ≤ 67 := by
  by_contra h
  have hn : 68 ≤ n := by omega
  have hn' : (68 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem four_core_bound {n : ℕ} {energy : ℚ}
    (lo : (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ 30 * n) : n ≤ 30 := by
  by_contra h
  have hn : 31 ≤ n := by omega
  have hn' : (31 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- Longer full supports retain their larger anchor price. -/
theorem weak_full_bound {short long : ℕ} (hs : short ≤ 79)
    (price : 320 * short + 378 * long ≤ 27300) : short + long ≤ 84 := by omega

#print axioms gram_nonnegative
#print axioms cubic_expansion
#print axioms quadratic_expansion
#print axioms cubic_off_diagonal
#print axioms quadratic_off_diagonal
#print axioms local_price
#print axioms weak_eight_bound
#print axioms five_core_bound
#print axioms four_core_bound
#print axioms weak_full_bound
end ProximityGap.SixteenCubicOverlap
