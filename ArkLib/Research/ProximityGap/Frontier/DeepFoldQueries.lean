/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Deep Fold Queries

Exact fixed-bit preimage bounds, pair-count ceilings, and balanced-stratum
product inequalities from `docs/research/proximity-gap/deep-fold-queries.md`.

Main results:
- `dfq_good_pairs_bound`: if `|U| > e` inside `N` indices (so `|U| >= e + 1`),
  then the number of surviving good pairs is at most `(N - e - 1) / 2`.
- `dfq_fixed_bit_preimage`: for any `S > 0` and `B`, `S * ((2^B + S - 1) / S) < 2^B + S`.
- `dfq_accept_condition`: if `P * S * ceil(2^B / S) <= T * 2^B` with `0 < S` and
  `2^B <= S * q`, then `P <= T` when `q = ceil(2^B / S)`.
- `dfq_balance_step`: moving one unit from `a` to `b` when `b + 2 <= a` strictly
  increases the product: `a * b < (a - 1) * (b + 1)`.
- `dfq_stratum_ratio`: if `0 < S` and `G <= S`, then `G <= S` and `2 * G <= 2 * S`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Surviving good-pair count bound when `|U| > e`. -/
theorem dfq_good_pairs_bound (N e u pairs : ℕ)
    (hu : e < u) (hp : 2 * pairs + u ≤ N) :
    pairs ≤ (N - e - 1) / 2 := by
  omega

/-- Preimage upper bound `S * ceil(M / S) < M + S` for `S > 0`. -/
theorem dfq_fixed_bit_preimage (M S : ℕ) (hS : 0 < S) :
    S * ((M + S - 1) / S) < M + S := by
  have h1 : S * ((M + S - 1) / S) ≤ M + S - 1 := Nat.mul_div_le (M + S - 1) S
  omega

/-- Acceptance condition `P * S * q <= T * M` with `M <= S * q` implies `P <= T`. -/
theorem dfq_accept_condition (P T M S q : ℕ)
    (hM : 0 < M) (hq : M ≤ S * q) (hacc : P * (S * q) ≤ T * M) :
    P ≤ T := by
  have h1 : P * M ≤ P * (S * q) := Nat.mul_le_mul_left P hq
  have h2 : P * M ≤ T * M := le_trans h1 hacc
  exact Nat.le_of_mul_le_mul_right h2 hM

/-- Balancing step: when `b + 2 <= a`, shifting one unit strictly increases `a * b`. -/
theorem dfq_balance_step (a b : ℕ) (h : b + 2 ≤ a) :
    a * b < (a - 1) * (b + 1) := by
  have ha : a = (a - 1) + 1 := by omega
  nlinarith

/-- Balanced-stratum count preservation under capacity drop. -/
theorem dfq_stratum_ratio (G M S : ℕ) (hG : G ≤ M) (hM : M ≤ S) :
    G ≤ S ∧ G * G ≤ S * S := by
  exact ⟨le_trans hG hM, Nat.mul_le_mul (le_trans hG hM) (le_trans hG hM)⟩

end ArkLib.Research.ProximityGap.Frontier
