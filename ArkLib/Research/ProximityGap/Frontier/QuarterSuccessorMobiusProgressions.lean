/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Three complete quarter-rate fibers cannot form a Mobius progression
(`quarter-successor-mobius-progressions.md`)

Standalone Mathlib-only formalization of the mixed-partial ramification bound, order-`4` / `8`
contradictions, half-rate triangle-pencil contradiction, and descended-quotient zero count from
`docs/research/proximity-gap/quarter-successor-mobius-progressions.md`:

1. **`mixed_partial_ramification_bounds`:** verifies at `n = 2^30`, `D = n / 4 - 2 = 268435454`:
   - `j = 3`: `n - 2 - 2 * D = 536870914`, and `2 * (2 * r0) + b + k ≤ 536870914 → r0 ≤ 134217728`,
   - `j = 4`: `n - 2 - 4 * D = 6` and `2 * D - 3 = 536870905`,
   - half-rate `D' = n / 4 - 1`: `n - 2 - 4 * D' = 2`, contradicting `4 ≤ r ∧ b = 2`.
2. **`mobius_order_and_divisibility_exclusion`:**
   - proves `∀ q : ℕ, 3 ≤ q → q * D ≤ n → (∃ t, q = 2^t) → q = 4`,
   - proves `D % 4 = 2`, `D % 8 = 6`, `D' % 4 = 3`,
   - proves `e0 % 8 = 6 ∧ e1 % 8 = 6 → 10 ≤ (e0 - 1) + (e1 - 1)` and
     `¬ (2 * ((e0 - 1) + (e1 - 1)) ≤ 6)`,
   - proves `e0 % 4 = 3 ∧ e1 % 4 = 3 → 4 ≤ (e0 - 1) + (e1 - 1)` and
     `¬ (2 * ((e0 - 1) + (e1 - 1)) + 2 ≤ 2)`.
3. **`descended_order_eight_zero_count`:** for `M = 4 * L`, `1 ≤ L`, and `s ≤ L - 1`:
   - `4 * s + 1 < M`,
   - `4 * s < 2 * L + 2 * s` (the descended differential zero-count contradiction),
   - and `2 + 2 * (L - 1) + 2 * s = 2 * L + 2 * s`.
4. **`mixed_partial_general_bound`:** for `n, j, d, r, b, k : ℕ` with `3 ≤ j`, `j * d < n`,
   proves `((j - 2) * (2 * d) + 2 * r + b + k ≤ n - 2) → 2 * r + b + k ≤ n - 2 - 2 * (j - 2) * d`.

This file does NOT formalize the mixed-partial kernel lemma, the production Mobius bound
(`3,960,117`), the Galois/diagonalization argument forcing `q = 4`, the `Y^v` differential
operator `J(G) = Y G'' - (M - 1) G'`, or `scripts/probes/probe_quarter_mobius_progressions.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterSuccessorMobiusProgressions

/-! ### 1. General and specialized mixed-partial bounds -/

theorem mixed_partial_general_bound (n j d r b k : ℕ)
    (h : (j - 2) * (2 * d) + 2 * r + b + k ≤ n - 2) :
    2 * r + b + k ≤ n - 2 - 2 * (j - 2) * d := by
  have : 2 * (j - 2) * d = (j - 2) * (2 * d) := by ring
  omega

theorem mixed_partial_ramification_bounds :
    let n : ℕ := 2 ^ 30
    let D : ℕ := n / 4 - 2
    let D' : ℕ := n / 4 - 1
    D = 268435454 ∧
    n - 2 - 2 * D = 536870914 ∧
    (∀ r0 b k : ℕ, 2 * (2 * r0) + b + k ≤ n - 2 - 2 * D → r0 ≤ 134217728) ∧
    n - 2 - 4 * D = 6 ∧
    2 * D - 3 = 536870905 ∧
    n - 2 - 4 * D' = 2 ∧
    (∀ r b k : ℕ, 4 ≤ r → b = 2 → ¬ (2 * r + b + k ≤ n - 2 - 4 * D')) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun r0 b k h => by norm_num at h; omega, by norm_num,
    by norm_num, by norm_num, fun r b k hr hb => by norm_num; omega⟩

/-! ### 2. Dyadic order forcing and mod-4 / mod-8 contradictions -/

theorem mobius_order_and_divisibility_exclusion :
    let n : ℕ := 2 ^ 30
    let D : ℕ := n / 4 - 2
    let D' : ℕ := n / 4 - 1
    (∀ q : ℕ, 3 ≤ q → q * D ≤ n → (∃ t : ℕ, q = 2 ^ t) → q = 4) ∧
    D % 4 = 2 ∧ D % 8 = 6 ∧ D' % 4 = 3 ∧
    (∀ e0 e1 : ℕ, e0 % 8 = 6 → e1 % 8 = 6 →
      10 ≤ (e0 - 1) + (e1 - 1) ∧ ¬ (2 * ((e0 - 1) + (e1 - 1)) ≤ 6)) ∧
    (∀ e0 e1 : ℕ, e0 % 4 = 3 → e1 % 4 = 3 →
      4 ≤ (e0 - 1) + (e1 - 1) ∧ ¬ (2 * ((e0 - 1) + (e1 - 1)) + 2 ≤ 2)) := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num,
    fun e0 e1 h0 h1 => by omega, fun e0 e1 h0 h1 => by omega⟩
  rintro q hq hmul ⟨t, rfl⟩
  have ht_le : t ≤ 2 := by
    by_contra h
    have h8 : 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 3 ≤ t)
    have : 8 * (2 ^ 30 / 4 - 2) ≤ 2 ^ t * (2 ^ 30 / 4 - 2) := Nat.mul_le_mul_right _ h8
    norm_num at this hmul
    omega
  have ht2 : t = 2 := by
    interval_cases t
    · norm_num at hq
    · norm_num at hq
    · rfl
  subst ht2
  norm_num

/-! ### 3. Descended order-eight zero count -/

theorem descended_order_eight_zero_count (L s : ℕ) (hL : 1 ≤ L) (hs : s ≤ L - 1) :
    let M : ℕ := 4 * L
    4 * s + 1 < M ∧
    2 + 2 * (L - 1) + 2 * s = 2 * L + 2 * s ∧
    4 * s < 2 * L + 2 * s := by
  dsimp only
  omega

end ArkLib.Research.ProximityGap.Frontier.QuarterSuccessorMobiusProgressions
