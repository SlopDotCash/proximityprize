/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Product-Conditioned Dyadic Locator Bounds at Both Named Primes

Formalizes the exact union-table sums and budget margins, the conductor
squared-distance threshold comparisons, the agreement-crossing checks, and the
coprime factor-of-four divisibility step.

Main results:
- `dyadic_loc_table_sums`: verifies exact sums `840,756,069` (margin
  `232,985,755` below `2^30`) and `2,069,043,626` (margin `78,440,022` below
  `2^31`).
- `dyadic_loc_conductor_thresholds`: verifies `32^32 < 4 * p1`,
  `30^64 < 4 * p1^2`, and `32^64 < 4 * p2^2` from `p1 > 2^158`, `p2 > 2^159`.
- `dyadic_loc_agreement_crossings`: checks the exact threshold crossings around
  `2^30` and `2^31`.
- `dyadic_loc_unrestricted_ub`: `989855734 < 989855741 < 2^30`.
- `dyadic_loc_det_four`: if `4 ∣ d`, `p^c ∣ d`, and `Odd p`, then
  `4 * p^c ∣ d`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact sums of the product-conditioned locator tables and margins below
the designated budgets `2^30` and `2^31`. -/
theorem dyadic_loc_table_sums :
    165240 + 13161160 + 481856 + 48151877 + 617033304 + 48952114 +
      9150513 + 103415663 + 238266 + 6076 = 840756069 ∧
    2 ^ 30 - 840756069 = 232985755 ∧
    165240 + 13161160 + 481856 + 48151877 + 1332411487 + 617033304 +
      48952114 + 961555 + 7480691 + 238266 + 6076 = 2069043626 ∧
    2 ^ 31 - 2069043626 = 78440022 := by
  norm_num

/-- Conductor squared-distance threshold inequalities for `p1 > 2^158` and
`p2 > 2^159`. -/
theorem dyadic_loc_conductor_thresholds (p1 p2 : ℕ)
    (hp1 : 2 ^ 158 < p1) (hp2 : 2 ^ 159 < p2) :
    32 ^ 32 < 4 * p1 ∧
    30 ^ 64 < 4 * p1 ^ 2 ∧
    32 ^ 64 < 4 * p2 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h32 : (32 : ℕ) ^ 32 = 4 * 2 ^ 158 := by norm_num
    omega
  · have h30 : (30 : ℕ) ^ 64 < 4 * (2 ^ 158) ^ 2 := by norm_num
    have hp1sq : (2 ^ 158) ^ 2 < p1 ^ 2 := Nat.pow_lt_pow_left hp1 (by norm_num)
    omega
  · have h32 : (32 : ℕ) ^ 64 = 4 * (2 ^ 159) ^ 2 := by norm_num
    have hp2sq : (2 ^ 159) ^ 2 < p2 ^ 2 := Nat.pow_lt_pow_left hp2 (by norm_num)
    omega

/-- Agreement-threshold crossings around the budgets `2^30` and `2^31`. -/
theorem dyadic_loc_agreement_crossings :
    1073741712 < 2 ^ 30 ∧ 2 ^ 30 < 1073741992 ∧
    2147483436 < 2 ^ 31 ∧ 2 ^ 31 < 2147483650 := by
  norm_num

/-- Unrestricted first-failure upper bounds at both named primes. -/
theorem dyadic_loc_unrestricted_ub :
    989855734 < 989855741 ∧ 989855741 < 2 ^ 30 := by
  norm_num

/-- Since `4` is coprime to any power of an odd prime `p`, divisibility by
both `4` and `p^c` yields `4 * p^c ∣ d`. -/
theorem dyadic_loc_det_four (d p c : ℕ) (hodd : Odd p)
    (h4 : 4 ∣ d) (hp : p ^ c ∣ d) :
    4 * p ^ c ∣ d := by
  have hcop2 : Nat.Coprime 2 p := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun h => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h)
  have hcop4 : Nat.Coprime 4 (p ^ c) := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4eq]
    exact hcop2.pow 2 c
  exact hcop4.mul_dvd_of_dvd_of_dvd h4 hp

end ArkLib.Research.ProximityGap.Frontier
