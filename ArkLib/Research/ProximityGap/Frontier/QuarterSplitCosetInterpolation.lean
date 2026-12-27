/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Coset interpolation for the unrestricted first-prime quarter-rate pencil
(`quarter-split-coset-interpolation.md`)

Standalone Mathlib-only formalization of the interpolation degree/root counts, the whole-coset
upper bound `2 * ⌊d / q⌋`, the two-generator module degree invariants, and the production
quarter-rate endpoints from `docs/research/proximity-gap/quarter-split-coset-interpolation.md`:

1. **`coset_interp_count_bound`:** for `q b d : ℕ` with `1 ≤ q`, putting `h = b / 2`, proves:
   - `b < 2 * (h + 1)` (the `2 * (h + 1)` coefficients of `(A, B)` with `deg A, deg B ≤ h` admit a
     nonzero solution to `b` homogeneous equations),
   - for `b = 2 * (d / q) + 1`, `d + q * (b / 2) < q * b` (so at most `2 * (d / q)` whole cosets
     of `μ_q` can be constant for `R ∉ K(X^q)`).
2. **`coset_matched_root_bound`:** over any field `K`, for polynomials `P Q A B : Polynomial K`
   with `P.natDegree ≤ d`, `Q.natDegree ≤ d`, `A.natDegree ≤ h`, `B.natDegree ≤ h`, and `1 ≤ q`,
   if `H = P * B.comp (X^q) - Q * A.comp (X^q) ≠ 0`, then any finite set `S : Finset K` of roots
   of `H` has `S.card ≤ d + q * h`.
3. **`module_step_degree_balance`:** proves that for `a c b L : ℕ`:
   - `a + c = b → (a + 1) + c = b + 1 ∧ a + (c + 1) = b + 1`,
   - if `a + c = 2 * L`, `a ≤ L`, and `c ≤ L`, then `a = L ∧ c = L` (the equality case
     forcing `deg F ≤ d - q * L`, `deg G ≤ d - q * L`).
4. **`production_quarter_coset_caps`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 28 - 2`:
   - `D = 268435454`,
   - `2 * (D / 2 ^ 27) = 2` (at most `2` constant cosets of `μ_{2^27}`),
   - `2 * (D / 2 ^ 26) = 6` (at most `6` constant cosets of `μ_{2^26}`),
   - `447392428 < n` and `n - 447392428 = 626349396`.

This file does NOT formalize the production equivalence at `447392428` errors
(`quarter-successor-split-pencil.md`), the module basis construction proving `U, V` exist, or the
projectivity nonsingularity away from the `2 * L` constant cosets.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterSplitCosetInterpolation

/-! ### 1. Coefficient count and whole-coset upper bound `2 * ⌊d / q⌋` -/

theorem coset_interp_count_bound (q b d : ℕ) (hq : 1 ≤ q) :
    let h : ℕ := b / 2
    b < 2 * (h + 1) ∧
    (let b0 : ℕ := 2 * (d / q) + 1; d + q * (b0 / 2) < q * b0) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  have hdiv : (2 * (d / q) + 1) / 2 = d / q := by omega
  rw [hdiv]
  have hmod : d = q * (d / q) + d % q := (Nat.div_add_mod d q).symm
  have hlt : d % q < q := Nat.mod_lt d (by omega)
  nlinarith

/-! ### 2. Polynomial root bound `|S| ≤ d + q * h` -/

theorem coset_matched_root_bound {K : Type*} [Field K] (d q h : ℕ)
    (P Q A B : Polynomial K)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hA : A.natDegree ≤ h) (hB : B.natDegree ≤ h)
    (hne : P * B.comp (Polynomial.X ^ q) - Q * A.comp (Polynomial.X ^ q) ≠ 0)
    (S : Finset K)
    (hroots : ∀ x ∈ S, (P * B.comp (Polynomial.X ^ q) - Q * A.comp (Polynomial.X ^ q)).eval x = 0) :
    S.card ≤ d + q * h := by
  classical
  set H : Polynomial K := P * B.comp (Polynomial.X ^ q) - Q * A.comp (Polynomial.X ^ q)
  have hdeg1 : (P * B.comp (Polynomial.X ^ q)).natDegree ≤ d + q * h := by
    calc (P * B.comp (Polynomial.X ^ q)).natDegree
        ≤ P.natDegree + (B.comp (Polynomial.X ^ q)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ P.natDegree + B.natDegree * (Polynomial.X ^ q : Polynomial K).natDegree :=
            Nat.add_le_add_left Polynomial.natDegree_comp_le _
      _ ≤ d + h * q := by
            have hx : (Polynomial.X ^ q : Polynomial K).natDegree ≤ q := by simp
            exact Nat.add_le_add hP (Nat.mul_le_mul hB hx)
      _ = d + q * h := by ring
  have hdeg2 : (Q * A.comp (Polynomial.X ^ q)).natDegree ≤ d + q * h := by
    calc (Q * A.comp (Polynomial.X ^ q)).natDegree
        ≤ Q.natDegree + (A.comp (Polynomial.X ^ q)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ Q.natDegree + A.natDegree * (Polynomial.X ^ q : Polynomial K).natDegree :=
            Nat.add_le_add_left Polynomial.natDegree_comp_le _
      _ ≤ d + h * q := by
            have hx : (Polynomial.X ^ q : Polynomial K).natDegree ≤ q := by simp
            exact Nat.add_le_add hQ (Nat.mul_le_mul hA hx)
      _ = d + q * h := by ring
  have hHdeg : H.natDegree ≤ d + q * h :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
  have hsub : S ⊆ H.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hroots x hx
  calc S.card ≤ H.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ H.roots.card := Multiset.toFinset_card_le _
    _ ≤ H.natDegree := Polynomial.card_roots' H
    _ ≤ d + q * h := hHdeg

/-! ### 3. Two-generator module degree invariants -/

theorem module_step_degree_balance (a c b L : ℕ) :
    (a + c = b → (a + 1) + c = b + 1 ∧ a + (c + 1) = b + 1) ∧
    (a + c = 2 * L → a ≤ L → c ≤ L → a = L ∧ c = L) := by
  omega

/-! ### 4. Production quarter-rate coset caps at `D = 2^28 - 2` -/

theorem production_quarter_coset_caps :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 28 - 2
    D = 268435454 ∧
    2 * (D / 2 ^ 27) = 2 ∧
    2 * (D / 2 ^ 26) = 6 ∧
    447392428 < n ∧
    n - 447392428 = 626349396 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterSplitCosetInterpolation
