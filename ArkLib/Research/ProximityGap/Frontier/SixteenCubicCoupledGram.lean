/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coupled Gram certificates at length sixteen

Exact kernel algebra, negative-overlap accounting, the twelve-core incidence
obstruction, mixed-size energy cutoffs and rational conditional Gram checks.
The Reed–Solomon extraction and full all-field M8 <= 71 theorem remain written
in `sixteen-cubic-coupled-gram.md`; they are not asserted as Lean declarations.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicCoupledGram

/-- The revised positive kernel on intersections of eight-site marks. -/
def price (t : ℚ) : ℚ := 15 / 944 * (t - 4) * (t - 1) * (11 * t - 18)

theorem kernel_expansion (t : ℚ) :
    price t = 1 + (10905 / 1534) * ((t - 4) / 4) +
      14 * ((15 * t ^ 2 - 120 * t + 224) / 224) +
      (6930 / 767) * ((t - 4) * (13 * t ^ 2 - 104 * t + 168) / 672) := by
  unfold price
  ring

theorem kernel_values :
    price 0 = -135 / 118 ∧ price 1 = 0 ∧ price 2 = -15 / 118 ∧
    price 3 = -225 / 472 ∧ price 4 = 0 ∧ price 5 = 555 / 236 ∧
    price 6 = 450 / 59 ∧ price 8 = 3675 / 118 := by norm_num [price]

/-- Both orientations of a group/outside overlap are charged. -/
theorem coupled_negative_charge {k l p q : ℚ} (haa : 2 * k ≤ p) (hab : l ≤ q) :
    price 5 * (k + 2 * l) + price 3 * (p + 2 * q) ≤
      (price 5 + 2 * price 3) * (k + l) + price 5 * l := by
  norm_num [price] at *
  linarith

/-- Five fresh pairs meeting another core in five sites have equal zero/two counts. -/
theorem one_core_population {a b c : ℕ} (pairs : a + b + c = 5) (sites : b + 2 * c = 5) :
    a = c := by omega

/-- Two four-subsets of the six sites outside both cores meet at least twice. -/
theorem two_core_common_singletons {k : ℕ} (hu : k ≤ 4) (hl : 8 ≤ 6 + k) :
    2 ≤ k ∧ k ≤ 4 := by omega

theorem degree_gap_nonnegative (d : ℕ) :
    0 ≤ (d : ℤ) ^ 2 - 9 * d + 20 := by
  by_cases h : d ≤ 4
  · interval_cases d <;> norm_num
  · have hd : (5 : ℤ) ≤ d := by omega
    have hp : 0 ≤ ((d : ℤ) - 4) * ((d : ℤ) - 5) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

/-- A twelve-core degree histogram has no two sites of total degree below five. -/
theorem two_site_degree_sum (a b : ℕ)
    (h : ((a : ℤ) ^ 2 - 9 * a + 20) + ((b : ℤ) ^ 2 - 9 * b + 20) ≤ 8) : 5 ≤ a + b := by
  by_contra hn
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at *

theorem twelve_core_deficit {squares deficit : ℕ}
    (lo : 328 ≤ squares) (eqn : squares + 2 * deficit = 336) : deficit ≤ 4 := by omega

/-- U unaffected cores need four distinct zero-codegree pairs each.
Each zero pair is outside at most seven cores, and there are at most 6-D pairs. -/
theorem twelve_core_impossible {d u z : ℕ} (hd : d ≤ 4)
    (hu : 12 ≤ u + 2 * d) (hz : z + d ≤ 6) (incidences : 4 * u ≤ 7 * z) : False := by
  omega

theorem local_prices :
    price 8 + 3 * price 6 + 8 * price 5 = 8595 / 118 ∧
    price 8 + 4 * price 6 + 8 * (price 5 + 2 * price 3) = 8595 / 118 ∧
    price 8 + 16 * price 5 = 8115 / 118 ∧
    (8595 / 118 : ℚ) - (415 / 118) = 8180 / 118 ∧
    (8180 / 118 : ℚ) - 66 = 392 / 118 := by norm_num [price]

/-- The uniform coupled bound, also used on conditioned outsider families. -/
theorem uniform_cutoff {n : ℕ} {energy : ℚ}
    (lo : (n : ℚ) ^ 2 ≤ energy) (hi : energy ≤ (8595 / 118 : ℚ) * n) : n ≤ 72 := by
  by_contra h
  have hn : (73 : ℚ) ≤ n := by exact_mod_cast (show 73 ≤ n by omega)
  nlinarith

/-- At most eleven critical heads account for at most fifty-five short rows. -/
theorem short_mass_cutoff {n critical : ℕ} {energy : ℚ} (hc : critical ≤ 55)
    (lo : (n : ℚ) ^ 2 ≤ energy)
    (hi : 118 * energy ≤ 8115 * n + 480 * critical) : n ≤ 71 := by
  by_contra h
  have hn : (72 : ℚ) ≤ n := by exact_mod_cast (show 72 ≤ n by omega)
  have hc' : (critical : ℚ) ≤ 55 := by exact_mod_cast hc
  nlinarith

/-- Mixed four-section heads are paid for using at least one longer row. -/
theorem mixed_mass_cutoff {n critical long : ℕ} {energy : ℚ}
    (hc : critical ≤ 55) (hl : 1 ≤ long) (lo : (n : ℚ) ^ 2 ≤ energy)
    (hi : 118 * energy ≤ 8180 * n + 415 * critical - 392 * long) : n ≤ 71 := by
  by_contra h
  have hn : (72 : ℚ) ≤ n := by exact_mod_cast (show 72 ≤ n by omega)
  have hc' : (critical : ℚ) ≤ 55 := by exact_mod_cast hc
  have hl' : (1 : ℚ) ≤ long := by exact_mod_cast hl
  nlinarith

/-- Exact a,b orbit data: a is the minimum inner product and b the norm squared. -/
theorem conditioning_numbers :
    (29 / 25 : ℚ) * (2876334883 / 2478000000) ≤ (179713 / 154875) ^ 2 ∧
    (7 / 5 : ℚ) * (13089 / 5782) ≤ (13089 / 5782) ^ 2 ∧
    (7 / 5 : ℚ) * (89439666043 / 56640000000) ≤ (11173637 / 7080000) ^ 2 ∧
    (7 / 5 : ℚ) * (1339583904157 / 944000000000) ≤ (133931721 / 94400000) ^ 2 ∧
    (4 / 3 : ℚ) * (126935200743 / 94400000000) ≤ (12686013 / 9440000) ^ 2 ∧
    (159 / 100 : ℚ) * (7529870937895 / 4720188801888) ≤ (37648495 / 23600472) ^ 2 := by
  norm_num

theorem one_rich_outsiders {n : ℕ} {energy : ℚ}
    (lo : (29 / 25 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (8595 / 118 : ℚ) * n) : n ≤ 62 := by
  by_contra h
  have hn : (63 : ℚ) ≤ n := by exact_mod_cast (show 63 ≤ n by omega)
  nlinarith

theorem two_rich_low_intersection {n : ℕ} {energy : ℚ}
    (lo : (7 / 5 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (8595 / 118 : ℚ) * n) : n ≤ 52 := by
  by_contra h
  have hn : (53 : ℚ) ≤ n := by exact_mod_cast (show 53 ≤ n by omega)
  nlinarith

theorem two_rich_three_intersection {n : ℕ} {energy : ℚ}
    (lo : (4 / 3 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (8595 / 118 : ℚ) * n) : n ≤ 54 := by
  by_contra h
  have hn : (55 : ℚ) ≤ n := by exact_mod_cast (show 55 ≤ n by omega)
  nlinarith

theorem three_constant_outsiders {n : ℕ} {energy : ℚ}
    (lo : (159 / 100 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (8595 / 118 : ℚ) * n) : n ≤ 45 := by
  by_contra h
  have hn : (46 : ℚ) ≤ n := by exact_mod_cast (show 46 ≤ n by omega)
  nlinarith

#print axioms kernel_expansion
#print axioms kernel_values
#print axioms coupled_negative_charge
#print axioms one_core_population
#print axioms two_core_common_singletons
#print axioms degree_gap_nonnegative
#print axioms two_site_degree_sum
#print axioms twelve_core_deficit
#print axioms twelve_core_impossible
#print axioms local_prices
#print axioms uniform_cutoff
#print axioms short_mass_cutoff
#print axioms mixed_mass_cutoff
#print axioms conditioning_numbers
#print axioms one_rich_outsiders
#print axioms two_rich_low_intersection
#print axioms two_rich_three_intersection
#print axioms three_constant_outsiders
end ProximityGap.SixteenCubicCoupledGram
