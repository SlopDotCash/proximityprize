/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Matching prices for cubic MCA on sixteen roots

The incidence-moment inequality, new positive kernel and energy cutoffs.
The finite rank/matching certificates, characteristic transfer and assembly
into the actual MCA definition remain written in
`sixteen-cubic-matching-prices.md`. No global MCA theorem is asserted here.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicMatchingPrices

def price (t : ℚ) : ℚ := (t - 4) * (t - 1) * (8 * t - 11) / 48

theorem kernel_expansion (t : ℚ) :
    price t = 1 + (1139 / 156) * ((t - 4) / 4) +
      14 * ((15 * t ^ 2 - 120 * t + 224) / 224) +
      (112 / 13) * ((t - 4) * (13 * t ^ 2 - 104 * t + 168) / 672) := by
  unfold price
  ring

theorem kernel_values :
    price 0 = -11 / 12 ∧ price 1 = 0 ∧ price 2 = -5 / 24 ∧
    price 3 = -13 / 24 ∧ price 4 = 0 ∧ price 5 = 29 / 12 ∧
    price 6 = 185 / 24 ∧ price 8 = 371 / 12 := by norm_num [price]

/-- Local Cauchy for the five-site traces of cores through one site. -/
theorem site_degree_cap {d : ℕ}
    (hc : (5 * (d : ℚ)) ^ 2 ≤ 15 * ((d : ℚ) ^ 2 + 4 * d)) : d ≤ 6 := by
  by_contra hn
  have hd : (7 : ℚ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
  nlinarith

/-- Integer codegrees pay a nonnegative quadratic price, including zero. -/
theorem codegree_price_nonnegative (c : ℕ) :
    0 ≤ (c : ℤ) ^ 2 - 3 * c + 2 := by
  by_cases h : c ≤ 1
  · interval_cases c <;> norm_num
  · have hc : (2 : ℤ) ≤ c := by omega
    have := mul_nonneg (show 0 ≤ (c : ℤ) - 1 by omega)
      (show 0 ≤ (c : ℤ) - 2 by omega)
    nlinarith

/-- Four incidences at a vertex permit at most one zero-codegree neighbor;
five or six permit none. -/
theorem zero_neighbor_caps {d z : ℕ} (hd : d = 4 ∨ d = 5 ∨ d = 6)
    (hz : 2 * (z : ℤ) ≤ (d : ℤ) ^ 2 - 11 * d + 30) :
    (d = 4 → z ≤ 1) ∧ (d = 5 ∨ d = 6 → z = 0) := by
  rcases hd with rfl | rfl | rfl <;> norm_num at * <;> omega

/-- A dual certificate for eleven six-cores. `z` counts uses of zero-codegree
fresh pairs, `e` is the pair deficit, and `nᵢ` counts degree-i sites.
The two bounds on z come from a vertex cover and from counting both endpoints. -/
theorem eleven_core_mass {n0 n1 n2 n3 n4 n5 n6 e z c : ℚ}
    (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h6 : 0 ≤ n6)
    (count : n0 + n1 + n2 + n3 + n4 + n5 + n6 = 16)
    (degree : n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 = 66)
    (square : n1 + 4 * n2 + 9 * n3 + 16 * n4 + 25 * n5 + 36 * n6 + 2 * e = 286)
    (cover : 2 * z ≤ 2 * (11 * n0 + 10 * n1 + 9 * n2 + 8 * n3) + 3 * n4)
    (ends : 2 * z ≤ 11 * n0 + 10 * n1 + 9 * n2 + 8 * n3 + 7 * n4)
    (uses : c ≤ z + 4 * e) : 2 * c ≤ 97 := by
  linarith

theorem integral_eleven_mass {c : ℕ} (h : 2 * (c : ℚ) ≤ 97) : c ≤ 48 := by
  have : 2 * c ≤ 97 := by exact_mod_cast h
  omega

/-- The existing twelve-core exclusion plus the eleven-core estimate. -/
theorem critical_mass {h c : ℕ} (hh : h ≤ 11) (hc : c ≤ 5 * h)
    (eleven : h = 11 → c ≤ 48) : c ≤ 50 := by
  by_cases he : h = 11
  · have := eleven he
    omega
  · omega

/-- Both orientations of the saturated-group negative charge are retained. -/
theorem negative_charge {k l p q : ℚ} (haa : 2 * k ≤ p) (hab : l ≤ q) :
    price 5 * (k + 2 * l) + price 3 * (p + 2 * q) ≤
      (price 5 + 2 * price 3) * (k + l) + price 5 * l := by
  norm_num [price] at *
  linarith

theorem group_prices :
    price 8 + 14 * price 5 ≤ 533 / 8 ∧
    price 8 + 2 * price 6 + 8 * price 5 ≤ 533 / 8 ∧
    price 8 + 3 * price 6 + (13 / 2) * price 5 = 279 / 4 ∧
    price 8 + 4 * price 6 + 6 * (price 5 + 2 * price 3) = 279 / 4 ∧
    price 8 + 3 * price 6 + (20 / 3) * price 5 - (2 / 3) * (price 6 - price 5) = 533 / 8 ∧
    price 8 + 3 * price 6 + 7 * price 5 - (4 / 3) * (price 6 - price 5) ≤ 533 / 8 := by
  norm_num [price]

theorem weak_cutoff {n c : ℕ} {energy : ℚ} (hc : c ≤ 50)
    (lo : (n : ℚ) ^ 2 ≤ energy)
    (hi : 8 * energy ≤ 533 * n + 25 * c) : n ≤ 68 := by
  by_contra hn
  have hn' : (69 : ℚ) ≤ n := by exact_mod_cast (show 69 ≤ n by omega)
  have hc' : (c : ℚ) ≤ 50 := by exact_mod_cast hc
  nlinarith

theorem uniform_group_bound {n c : ℚ} (hc : c ≤ n) {energy : ℚ}
    (hi : 8 * energy ≤ 533 * n + 25 * c) : energy ≤ (279 / 4) * n := by linarith

/-- Exact orbit-mixture certificates: minimum inner products and squared norms. -/
theorem conditioner_numbers :
    (5813 / 5000 : ℚ) * (8799428411 / 7560000000) ≤ (8794871 / 7560000) ^ 2 ∧
    (7 / 5 : ℚ) * (6733 / 2940) ≤ (6733 / 2940) ^ 2 ∧
    (7 / 5 : ℚ) * (229023410879 / 144000000000) ≤ (71503 / 45000) ^ 2 ∧
    (7 / 5 : ℚ) * (45640122783 / 32000000000) ≤ (13687259 / 9600000) ^ 2 ∧
    (269 / 200 : ℚ) * (51875779777 / 38400000000) ≤ (6478241 / 4800000) ^ 2 ∧
    (17 / 10 : ℚ) * (307842091 / 177742224) ≤ (151127 / 87264) ^ 2 := by norm_num

theorem one_rich_outsiders {n : ℕ} {energy : ℚ}
    (lo : (5813 / 5000 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (279 / 4) * n) : n ≤ 59 := by
  by_contra h
  have hn : (60 : ℚ) ≤ n := by exact_mod_cast (show 60 ≤ n by omega)
  nlinarith

theorem two_rich_low {n : ℕ} {energy : ℚ}
    (lo : (7 / 5 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (279 / 4) * n) : n ≤ 49 := by
  by_contra h
  have hn : (50 : ℚ) ≤ n := by exact_mod_cast (show 50 ≤ n by omega)
  nlinarith

theorem two_rich_high {n : ℕ} {energy : ℚ}
    (lo : (269 / 200 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (279 / 4) * n) : n ≤ 51 := by
  by_contra h
  have hn : (52 : ℚ) ≤ n := by exact_mod_cast (show 52 ≤ n by omega)
  nlinarith

theorem exceptional_three_outsiders {n : ℕ} {energy : ℚ}
    (lo : (17 / 10 : ℚ) * (n : ℚ) ^ 2 ≤ energy)
    (hi : energy ≤ (279 / 4) * n) : n ≤ 41 := by
  by_contra h
  have hn : (42 : ℚ) ≤ n := by exact_mod_cast (show 42 ≤ n by omega)
  nlinarith

theorem norm_cutoff {p : ℕ} (hp : 2 ^ 80 < p) : 2 ^ 160 < p ^ 2 := by
  have hpow : (2:ℕ) ^ 160 = (2 ^ 80) ^ 2 := by norm_num
  rw [hpow]
  nlinarith

#print axioms kernel_expansion
#print axioms kernel_values
#print axioms site_degree_cap
#print axioms codegree_price_nonnegative
#print axioms zero_neighbor_caps
#print axioms eleven_core_mass
#print axioms integral_eleven_mass
#print axioms critical_mass
#print axioms negative_charge
#print axioms group_prices
#print axioms weak_cutoff
#print axioms uniform_group_bound
#print axioms conditioner_numbers
#print axioms one_rich_outsiders
#print axioms two_rich_low
#print axioms two_rich_high
#print axioms exceptional_three_outsiders
#print axioms norm_cutoff
end ProximityGap.SixteenCubicMatchingPrices
