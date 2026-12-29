/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Dimension-One Repetition Thresholds at Both Designated Primes

Formalizes the exact heavy/light packing inequalities, predecessor safety
bounds, and failure-count checks for the dimension-one repetition code at
`n = 2^30` for both designated primes.

Main results:
- `rep_second_prime_light_cap`: for every `s ≤ 8` with `s ≠ 4`,
  `R + s*(s - 1) + s*(8 - s)*u + 509*s^2 < 16*u` at `u = 2^27`.
- `rep_second_prime_exact_cutoff`: verifies the exact safe/failing counts
  `939,524,094` / `939,524,095`, the four-center total `16*u`, and `16*u < 16*u + 6`.
- `rep_second_prime_heavy_atom`: verifies the light-atom reduction bound
  `R + 12 + 4*(1 + (4*u - 4) - u / 32) < 16*u` at `u = 2^27`.
- `rep_first_prime_exact_cutoff`: verifies the exact safe/failing counts
  `805,306,366` / `805,306,367`, the two-center total `n`, and `n < 4*u + 1`.
- `rep_parabola_centre_sums`: verifies the six distinct centre-pair sums
  `3, 5, 6, 9, 10, 12` lie strictly below `16 + 1`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- At `u = 2^27`, `n = 8*u`, `t = u + 2`, and `R = n^2 / (512 * t)`, the
selected-line bound stays strictly below `16*u` whenever `s ≤ 8` and `s ≠ 4`. -/
theorem rep_second_prime_light_cap (s : ℕ) (hs : s ≤ 8) (hne : s ≠ 4) :
    let u : ℕ := 2 ^ 27
    let n : ℕ := 8 * u
    let t : ℕ := u + 2
    let R : ℕ := n ^ 2 / (512 * t)
    R + s * (s - 1) + s * (8 - s) * u + 509 * s ^ 2 < 16 * u := by
  dsimp only
  interval_cases s
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact absurd rfl hne
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Exact predecessor/failure counts and four-center line totals at the
second designated prime (`u = 2^27`, `n = 2^30`). -/
theorem rep_second_prime_exact_cutoff :
    let u : ℕ := 2 ^ 27
    let n : ℕ := 8 * u
    let t : ℕ := u + 2
    n - t = 939524094 ∧
    n - (u + 1) = 939524095 ∧
    4 + 12 + 4 * (4 * u - 4) = 16 * u ∧
    2 * n < 16 * u + 6 ∧
    n ^ 2 / (512 * t) + 12 + 7 * (4 * u + 2036) / 2 < 16 * u := by
  norm_num

/-- With a light atom of weight at least `u / 32`, the four-center line count
drops strictly below `16*u`. -/
theorem rep_second_prime_heavy_atom :
    let u : ℕ := 2 ^ 27
    let n : ℕ := 8 * u
    let t : ℕ := u + 2
    let R : ℕ := n ^ 2 / (512 * t)
    R + 12 + 4 * (1 + (4 * u - 4) - u / 32) < 16 * u := by
  norm_num

/-- Exact predecessor/failure counts and two-center line totals at the first
designated prime (`u = 2^28`, `n = 2^30`). -/
theorem rep_first_prime_exact_cutoff :
    let u : ℕ := 2 ^ 28
    let n : ℕ := 4 * u
    let t : ℕ := u + 2
    n - t = 805306366 ∧
    n - (u + 1) = 805306367 ∧
    2 + 2 + 2 * (2 * u - 2) = n ∧
    n < 4 * u + 1 := by
  norm_num

/-- Distinctness and upper bound of the six centre-pair sums for the
second-prime parabola construction with centers `a ∈ {1, 2, 4, 8}`. -/
theorem rep_parabola_centre_sums :
    1 + 2 = 3 ∧ 1 + 4 = 5 ∧ 2 + 4 = 6 ∧
    1 + 8 = 9 ∧ 2 + 8 = 10 ∧ 4 + 8 = 12 ∧
    12 < 16 + 1 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
