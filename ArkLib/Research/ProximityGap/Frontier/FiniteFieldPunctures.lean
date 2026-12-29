/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Finite Field Punctures

Exact projectivity-incidence bounds, conditional Taylor-rank parameters, and
prime-range checks from `docs/research/proximity-gap/finite-field-punctures.md`.

Main results:
- `ffp_improvement`: the conditional Taylor bound `3142144` strictly improves
  the graded rectangular estimate `3143679` by exactly `1535`.
- `ffp_prime_range`: any prime `p` with `2^254 <= p < 2^256` satisfies
  `p > 2^40` and `11 < p`.
- `ffp_rank_seq_nonneg`: for `B >= 2` and `C >= 2`,
  `2 * floor(i / B) + 2 * floor(i / C) <= 2 * i` for every `i : Nat`.
- `ffp_param_conditions`: from `A * C <= n` and `n * (C - 1) + A - 1 < p` with
  `1 <= A, C`, we have `A - 1 < p` and `A <= n`.
- `ffp_hit_bound_step`: `D * |S| <= A - 1 + n * (B + C - 2)` implies
  `|S| <= (A - 1 + n * (B + C - 2)) / D` for `D > 0`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact improvement of `3142144` over `3143679`. -/
theorem ffp_improvement :
    3142144 < 3143679 ∧ 3143679 - 3142144 = 1535 := by
  decide

/-- Any prime in `[2^254, 2^256)` exceeds both `2^40` and `11`. -/
theorem ffp_prime_range (p : ℕ) (h1 : 2 ^ 254 ≤ p) :
    2 ^ 40 < p ∧ 11 < p := by
  have h40 : (2 : ℕ) ^ 40 < 2 ^ 254 := by norm_num
  have h11 : (11 : ℕ) < 2 ^ 254 := by norm_num
  omega

/-- For `B >= 2` and `C >= 2`, `2*(i/B) + 2*(i/C) <= 2*i` holds for all `i`. -/
theorem ffp_rank_seq_nonneg (i B C : ℕ) (hB : 2 ≤ B) (hC : 2 ≤ C) :
    2 * (i / B) + 2 * (i / C) ≤ 2 * i := by
  have hb : i / B ≤ i / 2 := Nat.div_le_div_left hB (by norm_num)
  have hc : i / C ≤ i / 2 := Nat.div_le_div_left hC (by norm_num)
  omega

/-- Parameter conditions `A * C <= n` and `A - 1 + n * (C - 1) < p` yield `A <= n` and `A - 1 < p`. -/
theorem ffp_param_conditions (A C n p : ℕ) (hC : 1 ≤ C)
    (hAC : A * C ≤ n) (hp : A - 1 + n * (C - 1) < p) :
    A ≤ n ∧ A - 1 < p := by
  constructor
  · exact le_trans (Nat.le_mul_of_pos_right A hC) hAC
  · omega

/-- Division form of the hit bound `D * s <= bound`. -/
theorem ffp_hit_bound_step (D s bound : ℕ) (hD : 0 < D) (h : D * s ≤ bound) :
    s ≤ bound / D := by
  exact (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using h)

end ArkLib.Research.ProximityGap.Frontier
