/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Weighted projections for quadratic residue codes in odd characteristic
(`paley-prime-alphabets.md`)

Standalone Mathlib-only formalization of the weighted-direction inequality equivalence, the
large-distance branch `p ≤ (ℓ - 1) * s → 4 * p < s ^ 2` implying both distance inequalities
of `(1)`, the missed-color summation bound `(ℓ + 1) * (2 * p + 2) ≤ ℓ * W ^ 2 + 2 * W`, and the
four small-code table checks from `docs/research/proximity-gap/paley-prime-alphabets.md`:

1. **`weighted_direction_ineq`:** for `ℓ n a c p m : ℕ` with `n = c * p + ℓ * m`:
   `p < 2 * (a + m) + 1 ↔ 2 * c * p + ℓ * p < 2 * (n + ℓ * a) + ℓ`.
2. **`large_s_trivial_bound`:** for `ℓ p s : ℕ` with `2 ≤ ℓ`, `4 * (ℓ - 1) ^ 2 < p`, and
   `p ≤ (ℓ - 1) * s`, proves:
   - `4 * p < s ^ 2`,
   - `2 * p + 2 ≤ (s + 1) ^ 2`,
   - `2 * (ℓ + 1) * (p + 1) ≤ ℓ * (s + 1) ^ 2 + 2 * (s + 1)`.
3. **`missed_color_sum_bound`:** for `ℓ p W : ℕ` and `D n_corr : Fin (ℓ + 1) → ℕ` with
   `(∑ z, D z) = W ^ 2`, `(∑ z, n_corr z) ≤ 2 * W`, and
   `∀ z, 2 * p + 2 + D z ≤ W ^ 2 + n_corr z`, proves
   `2 * (ℓ + 1) * (p + 1) ≤ ℓ * W ^ 2 + 2 * W`.
4. **`small_code_table_checks`:** verifies primality, `p > 4 * (ℓ - 1) ^ 2`, and `(1)` for
   `ℓ = 3` at `(p, s, q) ∈ {(23, 8, 3), (37, 10, 3), (17, 7, 9), (19, 9, 9)}`.

This file does NOT formalize the character-projector eigenvalue proof, the multiset polynomial
differentiation argument, the convolution identity over `F_q`, or
`scripts/probes/probe_paley_prime_alphabets.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPrimeAlphabets

/-! ### 1. Equivalence of the weighted direction inequality `(2)` -/

theorem weighted_direction_ineq (ℓ n a c p m : ℕ) (hℓ : 1 ≤ ℓ) (hn : n = c * p + ℓ * m) :
    p < 2 * (a + m) + 1 ↔ 2 * c * p + ℓ * p < 2 * (n + ℓ * a) + ℓ := by
  have hmul : 2 * (n + ℓ * a) + ℓ = 2 * c * p + ℓ * (2 * (a + m) + 1) := by
    rw [hn]; ring
  rw [hmul]
  constructor
  · intro h
    have hlt : ℓ * p < ℓ * (2 * (a + m) + 1) := Nat.mul_lt_mul_of_pos_left h (by omega)
    omega
  · intro h
    have hlt : ℓ * p < ℓ * (2 * (a + m) + 1) := by omega
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le ℓ)

/-! ### 2. Large-distance branch `p ≤ (ℓ - 1) * s` implies `(1)` -/

theorem large_s_trivial_bound (ℓ p s : ℕ)
    (hℓ : 2 ≤ ℓ) (hp : 4 * (ℓ - 1) ^ 2 < p) (hs : p ≤ (ℓ - 1) * s) :
    4 * p < s ^ 2 ∧
    2 * p + 2 ≤ (s + 1) ^ 2 ∧
    2 * (ℓ + 1) * (p + 1) ≤ ℓ * (s + 1) ^ 2 + 2 * (s + 1) := by
  have hsq : p ^ 2 ≤ (ℓ - 1) ^ 2 * s ^ 2 := by
    calc p ^ 2 ≤ ((ℓ - 1) * s) ^ 2 := Nat.pow_le_pow_left hs 2
      _ = (ℓ - 1) ^ 2 * s ^ 2 := by ring
  have h4p : 4 * p < s ^ 2 := by
    have hlt : 4 * (ℓ - 1) ^ 2 * p < (ℓ - 1) ^ 2 * s ^ 2 := by
      calc 4 * (ℓ - 1) ^ 2 * p < p * p := Nat.mul_lt_mul_of_pos_right hp (by omega)
        _ = p ^ 2 := by ring
        _ ≤ (ℓ - 1) ^ 2 * s ^ 2 := hsq
    nlinarith
  have h1 : 2 * p + 2 ≤ (s + 1) ^ 2 := by nlinarith
  have h2 : 2 * (ℓ + 1) * (p + 1) ≤ ℓ * (s + 1) ^ 2 + 2 * (s + 1) := by
    have hℓ_bound : ℓ + 1 ≤ 2 * ℓ := by omega
    have hstep1 : 2 * (ℓ + 1) * (p + 1) ≤ 4 * ℓ * (p + 1) := by nlinarith
    have hstep2 : 4 * (p + 1) ≤ (s + 1) ^ 2 := by
      have hs1 : 2 ≤ s := by nlinarith
      nlinarith
    nlinarith
  exact ⟨h4p, h1, h2⟩

/-! ### 3. Summing the missed-color inequality over `G` of order `ℓ + 1` -/

theorem missed_color_sum_bound (ℓ p W : ℕ) (D n_corr : Fin (ℓ + 1) → ℕ)
    (hD : ∑ z, D z = W ^ 2)
    (hcorr : ∑ z, n_corr z ≤ 2 * W)
    (hline : ∀ z, 2 * p + 2 + D z ≤ W ^ 2 + n_corr z) :
    2 * (ℓ + 1) * (p + 1) ≤ ℓ * W ^ 2 + 2 * W := by
  have hsum : ∑ z : Fin (ℓ + 1), (2 * p + 2 + D z) ≤
      ∑ z : Fin (ℓ + 1), (W ^ 2 + n_corr z) :=
    Finset.sum_le_sum fun z _ => hline z
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hD] at hsum
  nlinarith

/-! ### 4. Small-code table checks for `ℓ = 3` -/

theorem small_code_table_checks :
    (Nat.Prime 23 ∧ 4 * (3 - 1) ^ 2 < 23 ∧ 2 * 23 + 2 ≤ (8 + 1) ^ 2) ∧
    (Nat.Prime 37 ∧ 4 * (3 - 1) ^ 2 < 37 ∧ 2 * 37 + 2 ≤ (10 + 1) ^ 2) ∧
    (Nat.Prime 17 ∧ 4 * (3 - 1) ^ 2 < 17 ∧
      2 * (3 + 1) * (17 + 1) ≤ 3 * (7 + 1) ^ 2 + 2 * (7 + 1)) ∧
    (Nat.Prime 19 ∧ 4 * (3 - 1) ^ 2 < 19 ∧
      2 * (3 + 1) * (19 + 1) ≤ 3 * (9 + 1) ^ 2 + 2 * (9 + 1)) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyPrimeAlphabets
