/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Four Error Graph Concentration

Exact moment-exponent, fibre-size, and symmetry-recovery identities from
`docs/research/proximity-gap/four-error-graph-concentration.md`.

Main results:
- `fegc_moment_exponents`: for `j in {2, 3}`, the graph-moment degree
  `2 * (j + 1)` equals `6` and `8`, and `j + 1/3` in thirds equals `7` and `10`.
- `fegc_size_lower_bound`: `m >= n / 2` implies `2 * m >= n - 1` for all `n`.
- `fegc_rate_valid`: every rate `k / n in {1/2, 1/4, 1/8, 1/16}` divides `n`
  whenever `16 ∣ n`.
- `fegc_shifted_sum_recovery`: over any field with `a != 0`, knowing
  `s1 = u + v` and `p1 = (u - a) * (v - a)` uniquely determines `u * v`
  via `u * v = p1 + a * s1 - a^2`.
- `fegc_cubic_e2_recovery`: over any field with `p != 0`, knowing
  `p = u * v * w` and `r = u⁻¹ + v⁻¹ + w⁻¹` yields `p * r = u*v + u*w + v*w`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Graph-moment orders `2*(j+1)` and scaled exponents `3*j+1` for `j in {2, 3}`. -/
theorem fegc_moment_exponents (j : ℕ) (hj : j = 2 ∨ j = 3) :
    (j = 2 → 2 * (j + 1) = 6 ∧ 3 * j + 1 = 7) ∧
    (j = 3 → 2 * (j + 1) = 8 ∧ 3 * j + 1 = 10) := by
  rcases hj with rfl | rfl <;> decide

/-- Subset lower bound `m >= n / 2` implies `n - 1 <= 2 * m`. -/
theorem fegc_size_lower_bound (m n : ℕ) (h : n / 2 ≤ m) :
    n - 1 ≤ 2 * m := by
  omega

/-- For `d in {2, 4, 8, 16}`, `16 ∣ n` implies `d ∣ n`. -/
theorem fegc_rate_valid (n d : ℕ) (h16 : 16 ∣ n)
    (hd : d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16) :
    d ∣ n := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact dvd_trans (by decide : (2 : ℕ) ∣ 16) h16
  · exact dvd_trans (by decide : (4 : ℕ) ∣ 16) h16
  · exact dvd_trans (by decide : (8 : ℕ) ∣ 16) h16
  · exact h16

/-- Shifted quadratic product recovery: `(u - a)*(v - a) + a*(u + v) - a^2 = u*v`. -/
theorem fegc_shifted_sum_recovery {R : Type*} [CommRing R] (u v a : R) :
    (u - a) * (v - a) + a * (u + v) - a ^ 2 = u * v := by
  ring

/-- Cubic second elementary symmetric recovery: `(u*v*w) * (u⁻¹ + v⁻¹ + w⁻¹) = u*v + u*w + v*w`. -/
theorem fegc_cubic_e2_recovery {K : Type*} [Field K] (u v w : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (u * v * w) * (u⁻¹ + v⁻¹ + w⁻¹) = u * v + u * w + v * w := by
  field_simp [hu, hv, hw]
  ring

end ArkLib.Research.ProximityGap.Frontier
