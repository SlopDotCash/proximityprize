/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Half-Rate Successor Witness Sparsity Bounds

Formalizes the exact arithmetic floors for the polynomial-degree and
error-locator sparsity requirements on any witnessing punctured four-list at
`n = 2^30` and `268,435,457` errors.

Main results:
- `half_succ_sumset_min`: `23169 * 23170 / 2 < n / 4 ≤ 23170 * 23171 / 2`.
- `half_succ_pair_product_floor`: `16384^2 = n / 4`, so `a * b ≥ n / 4` implies
  `16384 ≤ a ∨ 16384 ≤ b`.
- `half_succ_locator_two_sites`: exact thresholds `336` (joint locator degrees)
  and `224` (joint degrees of `A, B`) at two physical sites.
- `half_succ_locator_nonopp_and_one`: exact thresholds `372 / 248` (two
  non-opposite sites) and `400 / 267` (one site).
- `half_succ_dyadic_step`: for `k ≥ 1` and `b ≤ k - 1`,
  `2 * (2 ^ (k - 1) / 2 ^ b) = 2 ^ k / 2 ^ b`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- At `n = 2^30`, any set `S` with `|S + S| ≤ |S|*(|S|+1)/2` covering at least
`n / 4 = 268,435,456` coefficients must have size at least `23,170`. -/
theorem half_succ_sumset_min :
    let n : ℕ := 2 ^ 30
    23169 * 23170 / 2 < n / 4 ∧ n / 4 ≤ 23170 * 23171 / 2 := by
  norm_num

/-- If the product of two pair-difference term counts is at least
`n / 4 = 16384^2`, at least one factor has `16,384` or more terms. -/
theorem half_succ_pair_product_floor (a b : ℕ) (h : 2 ^ 30 / 4 ≤ a * b) :
    16384 ≤ a ∨ 16384 ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : a ≤ 16383 := by omega
  have h2 : b ≤ 16383 := by omega
  have hprod : a * b ≤ 16383 * 16383 := Nat.mul_le_mul h1 h2
  have hbound : 16383 * 16383 < 2 ^ 30 / 4 := by norm_num
  omega

/-- Exact minimum joint locator degrees (`336`) and joint `A, B` degrees (`224`)
for a two-site physical product support at `n = 2^30`. -/
theorem half_succ_locator_two_sites :
    let target : ℕ := 2 ^ 29
    Nat.choose (335 + 3) 4 < target ∧ target ≤ Nat.choose (336 + 3) 4 ∧
    5 * Nat.choose (223 + 3) 4 < target ∧ target ≤ 5 * Nat.choose (224 + 3) 4 := by
  dsimp only
  have h335 : Nat.choose 338 4 = 534219140 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h336 : Nat.choose 339 4 = 540597876 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h223 : Nat.choose 226 4 = 105835800 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h224 : Nat.choose 227 4 = 107734200 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  rw [h335, h336, h223, h224]
  norm_num

/-- Exact minimum joint locator degrees and joint `A, B` degrees for two
non-opposite sites (`372 / 248`) and for one site (`400 / 267`) at `n = 2^30`. -/
theorem half_succ_locator_nonopp_and_one :
    let t3 : ℕ := 3 * 2 ^ 28
    let t4 : ℕ := 2 ^ 30
    Nat.choose (371 + 3) 4 < t3 ∧ t3 ≤ Nat.choose (372 + 3) 4 ∧
    5 * Nat.choose (247 + 3) 4 < t3 ∧ t3 ≤ 5 * Nat.choose (248 + 3) 4 ∧
    Nat.choose (399 + 3) 4 < t4 ∧ t4 ≤ Nat.choose (400 + 3) 4 ∧
    5 * Nat.choose (266 + 3) 4 < t4 ∧ t4 ≤ 5 * Nat.choose (267 + 3) 4 := by
  dsimp only
  have h371 : Nat.choose 374 4 = 802206251 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h372 : Nat.choose 375 4 = 810855375 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h247 : Nat.choose 250 4 = 158882750 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h248 : Nat.choose 251 4 = 161455750 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h399 : Nat.choose 402 4 = 1071993300 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h400 : Nat.choose 403 4 = 1082740100 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h266 : Nat.choose 269 4 = 213338251 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  have h267 : Nat.choose 270 4 = 216546345 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  rw [h371, h372, h247, h248, h399, h400, h266, h267]
  norm_num

/-- Parity-split doubling step underlying the dyadic moment-support induction:
for `1 ≤ k` and `b ≤ k - 1`, `2 * (2^(k - 1) / 2^b) = 2^k / 2^b`. -/
theorem half_succ_dyadic_step (k b : ℕ) (hk : 1 ≤ k) (hb : b ≤ k - 1) :
    2 * (2 ^ (k - 1) / 2 ^ b) = 2 ^ k / 2 ^ b := by
  set r : ℕ := k - 1 - b
  have hk1 : k - 1 = b + r := by omega
  have hk2 : k = b + (r + 1) := by omega
  rw [hk1, hk2, pow_add, pow_add, pow_succ]
  have hpos : 0 < 2 ^ b := by positivity
  rw [Nat.mul_div_right _ hpos, Nat.mul_div_right _ hpos]
  ring

end ArkLib.Research.ProximityGap.Frontier
