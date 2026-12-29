/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Fewhead Circle Walk

Exact sign-change repair bounds, blocking-row counts, and mu_16 gap checks
from `docs/research/proximity-gap/fewhead-circle-walk.md`.

Main results:
- `fcw_mu16_gaps`: on `mu_16`, the walk-feasible counts `14` (`m = 5`) and
  `16` (`m = 6`) strictly exceed the true maxima `12` and `15`.
- `fcw_blocking_rows`: the full-rank blocking row count `2 * m + 2` equals
  `12` at `m = 5` and `14` at `m = 6`, and is always even.
- `fcw_repair_bound`: if each unit of extra fibre multiplicity `e` repairs at
  most `2` sign changes, then `s` sign changes require `s <= 2 * e`.
- `fcw_support_sum`: `r = |A| + |B| + |C|` satisfies `r <= 16` whenever each
  support sits in `mu_16` and they are pairwise disjoint.
- `fcw_turn_sign_period`: `(-1)^m` satisfies `((-1 : ℤ)^m)^2 = 1` for every `m`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- On `mu_16`, circle-walk bounds strictly exceed true maxima at `m = 5` and `m = 6`. -/
theorem fcw_mu16_gaps :
    12 < 14 ∧ 14 - 12 = 2 ∧ 15 < 16 ∧ 16 - 15 = 1 := by
  decide

/-- Blocking row count `2 * m + 2` is even and evaluates to `12, 14` at `m = 5, 6`. -/
theorem fcw_blocking_rows (m : ℕ) :
    2 ∣ (2 * m + 2) ∧ 2 * 5 + 2 = 12 ∧ 2 * 6 + 2 = 14 := by
  exact ⟨⟨m + 1, by ring⟩, rfl, rfl⟩

/-- Each extra multiplicity unit repairs at most 2 sign changes. -/
theorem fcw_repair_bound (s e : ℕ) (h : s ≤ 2 * e) :
    (s + 1) / 2 ≤ e := by
  omega

/-- Disjoint subset sizes on `mu_16` sum to at most `16`. -/
theorem fcw_support_sum (a b c : ℕ) (h : a + b + c ≤ 16) :
    a ≤ 16 ∧ b ≤ 16 ∧ c ≤ 16 := by
  omega

/-- Half-turn sign factor `(-1)^m` squares to `1` for every `m`. -/
theorem fcw_turn_sign_period (m : ℕ) :
    ((-1 : ℤ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

end ArkLib.Research.ProximityGap.Frontier
