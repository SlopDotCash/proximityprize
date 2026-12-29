/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Field-Specific MCA Shift Packing Arithmetic

Formalizes the exact integer packing arithmetic converting the two-pole
evaluation cardinality `M = 90140802657788561460829600967711568` into
first-failure upper bounds at length `2^30`, dimension `2^29`, and tolerance
`2^-128` for the two designated primes.

Main results:
- `mca_deriv_first_prime_packing`: checks `r = 3773`, `g = 1111`, `r * g ≤ m`,
  `(2 * r - 1) * M^2 < p`, `B < r * M`, and the site total `132 * m - 1 + g`
  for `p = 65497 * 2^240 + 1`.
- `mca_deriv_second_prime_packing`: checks `r = 1713`, `g = 2448`, `r * g ≤ m`,
  `(2 * r - 1) * M^2 < p`, `B < r * M`, and the site total `132 * m - 1 + g`
  for `p = 118897 * 2^238 + 1`.
- `mca_deriv_shift_space`: for every `r ≥ 1` and `M`, `r * M^2 ≤ (2*r - 1) * M^2`.
- `mca_deriv_packing_bounds`: `r * g ≤ m` and `B < r * M` imply `g ≤ m / r`
  and `B / M < r`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact shift-packing verification for `p = 65497 * 2^240 + 1`:
`r = 3773` shifts per pole and `g = 1111` sites per shift yield
`r * M > floor(p / 2^128)` within `(2*r - 1) * M^2 < p`. -/
theorem mca_deriv_first_prime_packing :
    let m : ℕ := 2 ^ 22
    let p : ℕ := 65497 * 2 ^ 240 + 1
    let B : ℕ := p / 2 ^ 128
    let M : ℕ := 90140802657788561460829600967711568
    let r : ℕ := 3773
    let g : ℕ := 1111
    r = B / M + 1 ∧
    g = m / r ∧
    r * g ≤ m ∧
    (2 * r - 1) * M ^ 2 < p ∧
    B < r * M ∧
    2 ^ 30 - (132 * m - 1 + g) = 520092586 := by
  norm_num

/-- Exact shift-packing verification for `p = 118897 * 2^238 + 1`:
`r = 1713` shifts per pole and `g = 2448` sites per shift yield
`r * M > floor(p / 2^128)` within `(2*r - 1) * M^2 < p`. -/
theorem mca_deriv_second_prime_packing :
    let m : ℕ := 2 ^ 22
    let p : ℕ := 118897 * 2 ^ 238 + 1
    let B : ℕ := p / 2 ^ 128
    let M : ℕ := 90140802657788561460829600967711568
    let r : ℕ := 1713
    let g : ℕ := 2448
    r = B / M + 1 ∧
    g = m / r ∧
    r * g ≤ m ∧
    (2 * r - 1) * M ^ 2 < p ∧
    B < r * M ∧
    2 ^ 30 - (132 * m - 1 + g) = 520091249 := by
  norm_num

/-- The sharper shift-packing bound `r * M^2` is always bounded above by
`(2 * r - 1) * M^2` for `r ≥ 1`. -/
theorem mca_deriv_shift_space (r M : ℕ) (hr : 1 ≤ r) :
    r * M ^ 2 ≤ (2 * r - 1) * M ^ 2 := by
  have h1 : r ≤ 2 * r - 1 := by omega
  exact Nat.mul_le_mul_right (M ^ 2) h1

/-- Disjointness and budget coverage implications of `r * g ≤ m` and
`B < r * M`. -/
theorem mca_deriv_packing_bounds (r g m B M : ℕ)
    (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hfit : r * g ≤ m) (hcov : B < r * M) :
    g ≤ m / r ∧ B / M < r := by
  constructor
  · exact (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hfit)
  · exact (Nat.div_lt_iff_lt_mul hM).mpr hcov

end ArkLib.Research.ProximityGap.Frontier
