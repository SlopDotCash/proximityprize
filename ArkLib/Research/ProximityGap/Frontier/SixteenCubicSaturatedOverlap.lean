/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Saturated six-core overlap certificates

Finite Gram Cauchy, fresh-pair balance, discrete moment obstructions and exact
energy implications. The incidence extraction and global MCA assembly are
written in `sixteen-cubic-saturated-overlap.md`, not asserted here as formal
Reed–Solomon theorems.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicSaturatedOverlap
open Finset

theorem gram_cauchy {I : Type*} [Fintype I] (v w : I → ℚ) :
    (∑ i, v i * w i) ^ 2 ≤ (∑ i, (v i) ^ 2) * (∑ i, (w i) ^ 2) := by
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Intersection populations against the five fresh pairs of a saturated head. -/
def hitCount (c t n₀ n₁ n₂ : ℕ) : ℕ :=
  (if c = t then n₀ else 0) + (if c + 1 = t then n₁ else 0) +
    (if c + 2 = t then n₂ else 0)

theorem fresh_pair_balance (c n₀ n₁ n₂ : ℕ) (hc : c ≤ 3)
    (hs : n₀ + n₁ + n₂ = 5) (hm : c + n₁ + 2 * n₂ = 8) :
    hitCount c 5 n₀ n₁ n₂ ≤ hitCount c 3 n₀ n₁ n₂ := by
  interval_cases c <;> simp [hitCount]; omega

/-- The integer gap used in the thirteen-core degree calculation. -/
theorem degree_gap_nonnegative (d : ℕ) :
    0 ≤ (d : ℤ) ^ 2 - 11 * d + 30 := by
  by_cases h : d ≤ 5
  · interval_cases d <;> norm_num
  · have hd : (6 : ℤ) ≤ d := by omega
    have hp : 0 ≤ ((d : ℤ) - 5) * ((d : ℤ) - 6) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

/-- No two high-degree columns can have zero codegree at deficit at most four. -/
theorem high_zero_impossible {a b e : ℚ} (ha : 5 ≤ a) (hb : 5 ≤ b)
    (he : e ≤ 4) (h : a * b ≤ 2 * (a + b) + e) : False := by
  have hp : 0 ≤ (a - 5) * (b - 5) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The signed-column sum of squares implies the codegree obstruction. -/
theorem signed_column_bound {a b e norm : ℚ} (ha : 0 < a) (hb : 0 < b)
    (lo : 2 * (a * b) ^ 2 ≤ norm)
    (hi : norm ≤ 4 * (a * b) * (a + b) + 2 * (a * b) * e) : a * b ≤ 2 * (a + b) + e := by
  have hab : 0 < 2 * (a * b) := by positivity
  have h : (2 * (a * b)) * (a * b) ≤ (2 * (a * b)) * (2 * (a + b) + e) := by nlinarith
  exact (mul_le_mul_iff_right₀ hab).mp h

theorem moment_deficit {squares deficit : ℕ}
    (lo : 382 ≤ squares) (eqn : squares + 2 * deficit = 390) : deficit ≤ 4 := by omega

/-- Each low degree spends at least two units of the discrete gap. -/
theorem low_count {low deficit : ℕ} (h : 2 * low + 2 * deficit ≤ 12) : low + deficit ≤ 6 := by
  omega

/-- With no deficient core pair, every core omits five low-degree sites. -/
theorem zero_deficit_impossible {low lowSum : ℕ} (hl : 5 ≤ low) (hu : low ≤ 6)
    (degree : 5 * low ≤ lowSum + 6) (matching : lowSum ≤ 13 * (low - 5)) : False := by
  interval_cases low <;> omega

/-- One deficient pair leaves eleven unaffected cores. -/
theorem one_deficit_impossible {low : ℕ} (hl : 5 ≤ low)
    (gap : 12 * low ≤ 10) : False := by omega

theorem many_deficits_impossible {low deficit : ℕ} (hl : 5 ≤ low)
    (he : 2 ≤ deficit) (gap : 2 * low + 2 * deficit ≤ 12) : False := by omega

/-- At most twelve saturated heads, five labels each, give the energy ceiling. -/
theorem energy_to_seventy_five {n saturated : ℕ} {energy : ℚ}
    (hs : saturated ≤ 12) (lo : (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ 72 * n + (45 / 2 : ℚ) * saturated) : n ≤ 75 := by
  by_contra h
  have hn : (76 : ℚ) ≤ n := by exact_mod_cast (show 76 ≤ n by omega)
  have hs' : (saturated : ℚ) ≤ 12 := by exact_mod_cast hs
  nlinarith

/-- A positive test vector converts exact orbit inner products to an energy floor. -/
theorem conditioning_transfer {a b energy size lower : ℚ} (hb : 0 < b)
    (certificate : lower * b ≤ a ^ 2) (cs : (a * size) ^ 2 ≤ energy * b) :
    lower * size ^ 2 ≤ energy := by
  have h : (lower * size ^ 2) * b ≤ energy * b := by
    have h' := mul_le_mul_of_nonneg_right certificate (sq_nonneg size)
    nlinarith
  exact (mul_le_mul_iff_left₀ hb).mp h

/-- These constants are computed by the exact orbit sums in the companion probe. -/
theorem conditioning_numbers :
    (23 / 20 : ℚ) * (20225529 / 17500000) ≤ (80901 / 70000) ^ 2 ∧
    (4 / 3 : ℚ) * (1089 / 490) ≤ (1089 / 490) ^ 2 ∧
    (4 / 3 : ℚ) * (37471790687 / 24000000000) ≤ (1249053 / 800000) ^ 2 ∧
    (4 / 3 : ℚ) * (22524421481 / 16000000000) ≤ (5630729 / 4000000) ^ 2 ∧
    (4 / 3 : ℚ) * (854287497 / 640000000) ≤ (106731 / 80000) ^ 2 := by norm_num

theorem one_core_outsiders {n : ℕ} {energy : ℚ}
    (lo : (23 / 20 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (153 / 2 : ℚ) * n) : n ≤ 66 := by
  by_contra h
  have hn : (67 : ℚ) ≤ n := by exact_mod_cast (show 67 ≤ n by omega)
  nlinarith

theorem two_core_outsiders {n : ℕ} {energy : ℚ}
    (lo : (4 / 3 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (153 / 2 : ℚ) * n) : n ≤ 57 := by
  by_contra h
  have hn : (58 : ℚ) ≤ n := by exact_mod_cast (show 58 ≤ n by omega)
  nlinarith

#print axioms gram_cauchy
#print axioms fresh_pair_balance
#print axioms degree_gap_nonnegative
#print axioms high_zero_impossible
#print axioms signed_column_bound
#print axioms moment_deficit
#print axioms low_count
#print axioms zero_deficit_impossible
#print axioms one_deficit_impossible
#print axioms many_deficits_impossible
#print axioms energy_to_seventy_five
#print axioms conditioning_transfer
#print axioms conditioning_numbers
#print axioms one_core_outsiders
#print axioms two_core_outsiders
end ProximityGap.SixteenCubicSaturatedOverlap
