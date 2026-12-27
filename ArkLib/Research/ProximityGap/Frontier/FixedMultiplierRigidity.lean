/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Which fixed multipliers permit a single scalar? (`fixed-multiplier-rigidity.md`)

Standalone Mathlib-only formalization of the rank-one Hankel rectangle classification and the
moment-count dimension bounds from `docs/research/proximity-gap/fixed-multiplier-rigidity.md`:

1. **`rank_one_hankel_classification`:** over any field `K`, for `rLen cLen : ℕ` with `2 ≤ rLen`
   and `2 ≤ cLen`, let `N = rLen + cLen - 1`. If `S : ℕ → K` satisfies all `2 x 2` minor equations
   `S (i₁ + j₁) * S (i₂ + j₂) = S (i₁ + j₂) * S (i₂ + j₁)` for `i₁, i₂ < rLen`, `j₁, j₂ < cLen`,
   then either:
   - `∀ i < N - 1, S i = 0` (identically zero, or only the terminal moment `S (N - 1)` is nonzero),
   - or `S 0 ≠ 0` and with `z = S 1 / S 0`, `∀ i < N, S i = S 0 * z ^ i`.
2. **`terminal_impulse_nonzero_excluded`:** if `S 0 = 0` and `∀ i < N - 1, S i = 0` while `S`
   satisfies the `n`-step monic recurrence `S (m + n) = ∑ j ∈ Finset.range n, c j * S (m + j)`
   for `m = N - 1 - n` (when `n < N`, matching the `N > n` last-block argument), then
   `S (N - 1) = 0`.
3. **`moment_dimension_bounds`:** for `2 ≤ d ≤ n` and `1 ≤ k ≤ n - 2`, letting `N = n - k + d - 1`:
   - `2 ≤ n - k` and `2 ≤ d` (so the Hankel matrix has both dimensions at least two),
   - `N ≤ n ↔ d ≤ k + 1`,
   - `d > k + 1 ↔ n < N`.

This file does NOT formalize the Reed-Solomon check matrix `(x^r / Z'(x))`, the Vandermonde rank,
interpolation-based multiplier representatives (`1/(x-z)`, `1_{z}`, `x^{k-d+1}`), the full physical
fibre decomposition over `X^b`, or any computational script.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FixedMultiplierRigidity

/-! ### 1. Rank-one Hankel rectangle classification over any field -/

theorem rank_one_hankel_classification {K : Type*} [Field K]
    (rLen cLen : ℕ) (hr : 2 ≤ rLen) (hc : 2 ≤ cLen) (S : ℕ → K)
    (hminor : ∀ i₁ i₂ j₁ j₂ : ℕ, i₁ < rLen → i₂ < rLen → j₁ < cLen → j₂ < cLen →
      S (i₁ + j₁) * S (i₂ + j₂) = S (i₁ + j₂) * S (i₂ + j₁)) :
    let N := rLen + cLen - 1
    (∀ i < N - 1, S i = 0) ∨ (S 0 ≠ 0 ∧ ∀ i < N, S i = S 0 * (S 1 / S 0) ^ i) := by
  dsimp only
  by_cases h0 : S 0 = 0
  · left
    intro m hm
    by_contra hSm
    have hex : ∃ t, t < rLen + cLen - 2 ∧ S t ≠ 0 := ⟨m, hm, hSm⟩
    classical
    let t := Nat.find hex
    have ht_spec : t < rLen + cLen - 2 ∧ S t ≠ 0 := Nat.find_spec hex
    have ht_pos : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by omega
      rw [ht0] at ht_spec
      exact ht_spec.2 h0
    let i := min (t - 1) (rLen - 2)
    let j := (t - 1) - i
    have hi : i + 1 < rLen := by omega
    have hj : j + 1 < cLen := by omega
    have hij : i + j = t - 1 := by omega
    have hprev : S (i + j) = 0 := by
      have hlt : i + j < t := by omega
      by_contra hne
      exact Nat.find_min hex hlt ⟨by omega, hne⟩
    have hm_eq := hminor i (i + 1) j (j + 1) (by omega) hi (by omega) hj
    rw [hprev, zero_mul] at hm_eq
    have heq1 : i + (j + 1) = t := by omega
    have heq2 : (i + 1) + j = t := by omega
    rw [heq1, heq2] at hm_eq
    exact ht_spec.2 (mul_self_eq_zero.mp hm_eq.symm)
  · right
    refine ⟨h0, ?_⟩
    set z : K := S 1 / S 0
    have hstep : ∀ k, k < rLen + cLen - 1 → S k = S 0 * z ^ k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k with
        | 0 => simp
        | 1 =>
          simp only [pow_one, z]
          field_simp [h0]
        | k + 2 =>
          let i := min (k + 1) (rLen - 1)
          let j := (k + 2) - i
          have hi : i < rLen := by omega
          have hj : j < cLen := by omega
          have hilt : i < k + 2 := by omega
          have hjlt : j < k + 2 := by omega
          have hij : i + j = k + 2 := by omega
          have hm_eq := hminor 0 i 0 j (by omega) hi (by omega) hj
          simp only [zero_add, add_zero] at hm_eq
          rw [hij, ih j hjlt (by omega), ih i hilt (by omega)] at hm_eq
          have hrhs : S 0 * z ^ j * (S 0 * z ^ i) = S 0 * (S 0 * z ^ (k + 2)) := by
            rw [← hij, pow_add]
            ring
          rw [hrhs] at hm_eq
          exact mul_left_cancel₀ h0 hm_eq
    exact hstep

/-! ### 2. Recurrence rules out a terminal impulse when `N > n` -/

theorem terminal_impulse_nonzero_excluded {K : Type*} [Ring K]
    (n N : ℕ) (hnN : n < N) (S c : ℕ → K)
    (hinit : ∀ i < N - 1, S i = 0)
    (hrec : S (N - 1) = ∑ j ∈ Finset.range n, c j * S (N - 1 - n + j)) :
    S (N - 1) = 0 := by
  rw [hrec]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  rw [hinit (N - 1 - n + j) (by omega), mul_zero]

/-! ### 3. Hankel dimensions and `N ≤ n` threshold -/

theorem moment_dimension_bounds (n k d : ℕ) (hd1 : 2 ≤ d) (hd2 : d ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    let N := n - k + d - 1
    2 ≤ n - k ∧ 2 ≤ d ∧ (N ≤ n ↔ d ≤ k + 1) ∧ (n < N ↔ k + 1 < d) := by
  dsimp only
  omega

end ArkLib.Research.ProximityGap.Frontier.FixedMultiplierRigidity
