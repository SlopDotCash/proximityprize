/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Two-channel velocity matrix rank barrier (`velocity-rank-barrier.md`)

Standalone Mathlib-only formalization of the linear-algebraic degree bound `ρ ≤ ⌊2m / 3⌋`, the
residue-decomposition pullback scaling invariance `ρ(pullback s) = s * ρ`, and the explicit
three-fiber cubic witness on `μ_16` from `docs/research/proximity-gap/velocity-rank-barrier.md`:

1. **`velocity_degree_upper_bound`:** for any `m : ℕ`, setting `q = 2 * m / 3`:
   - `2 * m < 3 * (q + 1)` (so a homogeneous system of `2 * m` linear equations in `3 * (q + 1)`
     coefficients always has a nonzero solution `(S, b, c)`),
   - for `1 ≤ m`, `q < m`.
2. **`velocity_kernel_nonzero_S`:** over any field `K`, for `q < m` and polynomials `S, b, c`
   with `b.natDegree ≤ q`, `c.natDegree ≤ q` satisfying `S * vA = b` on `A` (`|A| = m`) and
   `S * vB = c` on `B` (`|B| = m`), any nonzero tuple `(S, b, c)` has `S ≠ 0`.
3. **`velocity_pullback_scaling_arith`:** for `ρ q s : ℕ`, if some residue `r < s` satisfies
   `ρ ≤ (q - r) / s`, then `s * ρ ≤ q`.
4. **`cubic_witness_mu16_disjoint`:** verifies that the three exponent triples `(0, 1, 8)`,
   `(2, 9, 10)`, and `(3, 5, 7)` in `Fin 16` are pairwise disjoint, have cardinality `3` each, and
   contain `9` distinct elements of `μ_16`; also verifies at `s = 2^26` (`n = 2^30`):
   - `16 * s = n`, `3 * s = 3 * n / 16 < n / 4 - 2`, `2 * s = 134217728 = 2 * (3 * s) / 3`.

This file does NOT formalize the polynomial rank-6 check at degree 1 for the cubic witness over
the first named prime `2^30 * (2^128 + 192) + 1`, the `X ↦ X^s` velocity formula over the finite
field, the `μ_32` degree-7 example over `F_97`, the `F_17` marked-quartet controls, or
`scripts/probes/probe_velocity_rank_barrier.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.VelocityRankBarrier

/-! ### 1. Dimension count `ρ ≤ ⌊2m / 3⌋` and `S ≠ 0` forcing -/

theorem velocity_degree_upper_bound (m : ℕ) :
    let q : ℕ := 2 * m / 3
    2 * m < 3 * (q + 1) ∧ (1 ≤ m → q < m) := by
  dsimp only
  omega

theorem velocity_kernel_nonzero_S {K : Type*} [Field K]
    (m q : ℕ) (hqm : q < m) (S b c : Polynomial K)
    (hbdeg : b.natDegree ≤ q) (hcdeg : c.natDegree ≤ q)
    (A B : Finset K) (hAcard : A.card = m) (hBcard : B.card = m)
    (vA vB : K → K)
    (heqA : ∀ x ∈ A, S.eval x * vA x = b.eval x)
    (heqB : ∀ x ∈ B, S.eval x * vB x = c.eval x)
    (hne : S ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    S ≠ 0 := by
  classical
  intro hS0
  subst hS0
  have hb0 : b = 0 := by
    by_contra hbne
    have hroots : A ⊆ b.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hbne]
      have := heqA x hx
      simpa using this.symm
    have hcard_le : A.card ≤ b.natDegree := by
      calc A.card ≤ b.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ b.roots.card := Multiset.toFinset_card_le _
        _ ≤ b.natDegree := Polynomial.card_roots' b
    omega
  have hc0 : c = 0 := by
    by_contra hcne
    have hroots : B ⊆ c.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hcne]
      have := heqB x hx
      simpa using this.symm
    have hcard_le : B.card ≤ c.natDegree := by
      calc B.card ≤ c.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ c.roots.card := Multiset.toFinset_card_le _
        _ ≤ c.natDegree := Polynomial.card_roots' c
    omega
  rcases hne with h | h | h
  · exact h rfl
  · exact h hb0
  · exact h hc0

/-! ### 2. Pullback scaling arithmetic `ρ(pullback s) = s * ρ` -/

theorem velocity_pullback_scaling_arith (ρ q s : ℕ)
    (hres : ∃ r : ℕ, r < s ∧ ρ ≤ (q - r) / s) :
    s * ρ ≤ q := by
  rcases hres with ⟨r, _, hle⟩
  have h1 : s * ρ ≤ s * ((q - r) / s) := Nat.mul_le_mul_left s hle
  have h2 : s * ((q - r) / s) ≤ q - r := Nat.mul_div_le (q - r) s
  omega

/-! ### 3. Cubic witness on `μ_16` and production pullback at `s = 2^26` -/

private def fibA : List (Fin 16) := [0, 1, 8]
private def fibB : List (Fin 16) := [2, 9, 10]
private def fibC : List (Fin 16) := [3, 5, 7]

theorem cubic_witness_mu16_disjoint :
    fibA.Nodup ∧ fibB.Nodup ∧ fibC.Nodup ∧
    fibA.length = 3 ∧ fibB.length = 3 ∧ fibC.length = 3 ∧
    (fibA ++ fibB ++ fibC).Nodup ∧
    (fibA ++ fibB ++ fibC).length = 9 ∧
    (let n : ℕ := 2 ^ 30; let s : ℕ := 2 ^ 26;
      16 * s = n ∧ 3 * s = 3 * n / 16 ∧ 3 * s < n / 4 - 2 ∧
      2 * s = 134217728 ∧ 2 * (3 * s) / 3 = 2 * s) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.VelocityRankBarrier
