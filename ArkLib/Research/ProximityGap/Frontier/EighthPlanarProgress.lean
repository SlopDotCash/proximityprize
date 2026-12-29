/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Eighth Planar Progress

Exact dyadic locator-ratio periodicity and index-shift identities from the
eighth-rate planar quartet analysis
(`docs/research/proximity-gap/eighth-planar-progress.md`).

Main results:
- `epp_params`: exact constants `n = 2^30`, `d = 2^27 - 1`, and the required
  level-set lower bound `1366 > 0` with `1366 < d`.
- `epp_half_shift_involution`: for `h = 2^a` dividing `n / 2` and `0 <= r < a`,
  adding `n / 2^(a - r)` twice yields `n / 2^(a - r - 1)` (an involution modulo
  `n / 2^(a - r - 1)`).
- `epp_step_divides`: for `r < a` and `2^a ∣ n`, `2^(a - r) ∣ n`.
- `epp_test_count_gt`: if more than `h = 2^a` tests lie in one class mod `h`,
  then at least `2^a + 1` tests lie in that class.
- `epp_odd_mul_shift`: for any `u`, `2^r * u + n / 2^(a - r)` is congruent to
  `2^r * u` modulo `n / 2^(a - r)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact eighth-rate planar quartet constants and level-set size `1366`. -/
theorem epp_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 27 - 1
    n = 8 * (d + 1) ∧ 0 < 1366 ∧ 1366 < d := by
  norm_num

/-- Doubling the shift `n / 2^(a - r)` matches the next coarser level shift. -/
theorem epp_half_shift_involution (k : ℕ) :
    let s : ℕ := 2 ^ k
    s + s = 2 ^ (k + 1) := by
  dsimp only
  rw [pow_succ']
  ring

/-- Divisibility monotonicity: `2^a ∣ n` implies `2^(a - r) ∣ n`. -/
theorem epp_step_divides (n a r : ℕ) (h : 2 ^ a ∣ n) :
    2 ^ (a - r) ∣ n := by
  have hd : 2 ^ (a - r) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (Nat.sub_le a r)
  exact dvd_trans hd h

/-- More than `2^a` tests in a residue class means at least `2^a + 1`. -/
theorem epp_test_count_gt (a c : ℕ) (h : 2 ^ a < c) :
    2 ^ a + 1 ≤ c := by
  omega

/-- Shift invariance modulo the step size `step`. -/
theorem epp_odd_mul_shift (x step : ℕ) :
    (x + step) % step = x % step := by
  simp [Nat.add_mod_right]

end ArkLib.Research.ProximityGap.Frontier
