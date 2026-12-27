/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A sparse Paley correlation survives in almost every pair representation
(`paley-pair-representations.md`)

Standalone Mathlib-only formalization of the `H`-orbit commutant sum `2 + 4 + (p - 2) = p + 4`,
the multiplicity-sum lower bound `S.card ≥ p - 2` for distinct irreducible types, the
orbit-variance numerator bound, and the `PGL_2(F_p)` order identities from
`docs/research/proximity-gap/paley-pair-representations.md`:

1. **`pair_rep_commutant_sum`:** for `p : ℕ` with `3 ≤ p`, proves `2 + 4 + (p - 2) = p + 4` and
   `p - 1 ≤ p + 1`.
2. **`pair_rep_multiplicity_bounds`:** for `p : ℕ`, a `Finset ι` `S`, and `m : ι → ℕ` with
   `∀ i ∈ S, 1 ≤ m i`, `p ≤ ∑ i ∈ S, m i`, and `∑ i ∈ S, m i ^ 2 = p + 4`, proves
   `p - 2 ≤ S.card` (via `2 * (m i - 1) ≤ m i * (m i - 1)` for all positive `m i`).
3. **`pair_rep_orbit_variance_num`:** for `m n : ℕ` with `1 ≤ m` and `1 ≤ n`, proves
   `((m - 1 : ℤ) ^ 2 + (n - 1 : ℤ) ^ 2 + (m : ℤ) * n) ≤ 3 * (max m n : ℤ) ^ 2` and
   `m * (n - 1) ≤ m * n`.
4. **`pair_rep_group_size`:** for `p : ℕ`, proves
   `p * (p + 1) / (p + 1) = p` and `2 * (p + 4) = 2 * p + 8`.

This file does NOT formalize the `PGL_2(F_p)` representation theory, the Hecke-algebra
anti-involution commutativity proof, the rich-projectivity estimate, or
`scripts/probes/probe_paley_pair_representations.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPairRepresentations

/-! ### 1. Commutant dimension sum over `H`-orbits on `Ω` -/

theorem pair_rep_commutant_sum (p : ℕ) (hp : 3 ≤ p) :
    2 + 4 + (p - 2) = p + 4 ∧ p - 1 ≤ p + 1 := by
  omega

/-! ### 2. Lower bound `≥ p - 2` on distinct irreducible types -/

theorem pair_rep_multiplicity_bounds {ι : Type*} (p : ℕ) (S : Finset ι) (m : ι → ℕ)
    (hpos : ∀ i ∈ S, 1 ≤ m i)
    (hsum : p ≤ ∑ i ∈ S, m i)
    (hsq : ∑ i ∈ S, m i ^ 2 = p + 4) :
    p - 2 ≤ S.card := by
  have hpt : ∀ i ∈ S, 2 * ((m i : ℤ) - 1) ≤ (m i : ℤ) ^ 2 - (m i : ℤ) := by
    intro i hi
    have hm1 : 1 ≤ m i := hpos i hi
    by_cases h2 : m i = 1
    · rw [h2]; norm_num
    · have hge : (2 : ℤ) ≤ (m i : ℤ) := by omega
      nlinarith
  have hsum_ineq := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hsum_ineq
  have hsum_z : (p : ℤ) ≤ ∑ i ∈ S, (m i : ℤ) := by exact_mod_cast hsum
  have hsq_z : ∑ i ∈ S, (m i : ℤ) ^ 2 = (p : ℤ) + 4 := by exact_mod_cast hsq
  rw [hsq_z] at hsum_ineq
  omega

/-! ### 3. Orbit variance numerator bound -/

theorem pair_rep_orbit_variance_num (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m - 1 : ℤ) ^ 2 + (n - 1 : ℤ) ^ 2 + (m : ℤ) * n) ≤ 3 * (max m n : ℤ) ^ 2 ∧
    m * (n - 1) ≤ m * n := by
  constructor
  · have h1 : (m : ℤ) - 1 ≤ (max m n : ℤ) := by omega
    have h2 : (n : ℤ) - 1 ≤ (max m n : ℤ) := by omega
    have hm0 : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
    have hn0 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
    have h3 : (m : ℤ) ≤ (max m n : ℤ) := by omega
    have h4 : (n : ℤ) ≤ (max m n : ℤ) := by omega
    nlinarith
  · exact Nat.mul_le_mul_left m (Nat.sub_le n 1)

/-! ### 4. Order and quotient checks for `Ω = P^1 × P^1 \ Δ` -/

theorem pair_rep_group_size (p : ℕ) :
    p * (p + 1) / (p + 1) = p ∧ 2 * (p + 4) = 2 * p + 8 := by
  exact ⟨Nat.mul_div_cancel p (Nat.succ_pos p), by ring⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyPairRepresentations
