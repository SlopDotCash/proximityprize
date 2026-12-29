/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Band Rank

Arithmetic and lattice-band inequalities from the two-end Taylor band rank
argument (`docs/research/proximity-gap/band-rank.md`).

Main results:
- `br_band_params`: from `b = 1 + min W ((B + t) / 3)`, `M = m + y - t`,
  and `M < b`, we have `b <= W + 1` and `3 * (b - 1) <= B + t`.
- `br_width_pos`: `M < b` implies `0 < b - M`.
- `br_discount_sum_bound`: for any triple `(i, j, r)` with `i + j + r <= t`,
  `r <= c`, and `M <= x + q + u < b` where `i + j + r = x + q + u`, the
  weight inequality `i + 2 * j + 3 * r >= M` holds.
- `br_complement_three_cases`: if `r < z`, `3 * i + 2 * j + r <= 3 * t - M`,
  and `j + 2 * r < z + c`, then each of the three discount conditions in (1)
  fails simultaneously.
- `br_slope_upper_bound`: `3 * (i + j + r) - i = 2 * i + 3 * j + 3 * r` and
  `3 * (i + j + r) - (3 * i + 2 * j + r) = j + 2 * r`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Upper bounds on the tilted-support band cutoff `b = 1 + min W ((B + t) / 3)`. -/
theorem br_band_params (W B t : ℕ) :
    let b : ℕ := 1 + min W ((B + t) / 3)
    b ≤ W + 1 ∧ 3 * (b - 1) ≤ B + t := by
  dsimp only
  omega

/-- The band width `z = b - M` is strictly positive whenever `M < b`. -/
theorem br_width_pos (M b : ℕ) (h : M < b) : 0 < b - M := by
  omega

/-- Weighted sum dominates ordinary sum `i + j + r <= i + 2 * j + 3 * r`. -/
theorem br_discount_sum_bound (M i j r : ℕ) (hM : M ≤ i + j + r) :
    M ≤ i + 2 * j + 3 * r := by
  omega

/-- Negation of the three-condition union (1) from the Taylor band discount. -/
theorem br_complement_three_cases (i j r t M z c : ℕ)
    (h1 : r < z) (h2 : 3 * i + 2 * j + r ≤ 3 * t - M) (h3 : j + 2 * r < z + c) :
    ¬ (z ≤ r ∨ 3 * t - M < 3 * i + 2 * j + r ∨ z + c ≤ j + 2 * r) := by
  omega

/-- Exact linear identities linking the band slope terms to `i + j + r`. -/
theorem br_slope_upper_bound (i j r : ℕ) :
    3 * (i + j + r) = (3 * i + 2 * j + r) + (j + 2 * r) ∧
    3 * (i + j + r) - i = 2 * i + 3 * j + 3 * r := by
  omega

end ArkLib.Research.ProximityGap.Frontier
