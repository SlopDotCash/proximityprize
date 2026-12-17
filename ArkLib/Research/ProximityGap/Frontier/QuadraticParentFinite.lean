/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticTaylorParent

/-! # Finite residual dimensions for a common Taylor parent -/
set_option autoImplicit false
namespace ProximityGap.QuadraticParentFinite
open MvPolynomial Module LinearMap Finset
open QuadraticTaylorParent SecondOrderBlockCounts
noncomputable section

abbrev Exp := Fin 3 →₀ ℕ

/-- Dense encoding of a homogeneous ternary monomial. -/
def exponent (a b c : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![a,b,c]

private theorem total_weight (e : Exp) :
    e.weight (fun _ => (1 : ℕ)) = e 0 + e 1 + e 2 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ]
  omega

private theorem output_weight (e : Exp) :
    e.weight outputWeight = e 1 + 2 * e 2 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ, outputWeight]
  omega

/-- All output monomials of one total degree below the specified contact weight. -/
def outputs (t c : ℕ) : Set Exp := {e | e 0 + e 1 + e 2 = t ∧ e 1 + 2 * e 2 < c}

private def outputsEquiv (t c : ℕ) : outputs t c ≃ Slice t 0 c where
  toFun e := ⟨(e.val 1,e.val 2), by have := e.property; dsimp [outputs] at *; omega⟩
  invFun q := ⟨exponent (t - q.val.1 - q.val.2) q.val.1 q.val.2, by
    have h := q.property
    simp [outputs, exponent]
    omega⟩
  left_inv e := by
    apply Subtype.ext
    ext k
    have h := e.property
    fin_cases k <;> simp [exponent, outputs] at *; omega
  right_inv q := by
    apply Subtype.ext
    simp [exponent]

instance (t c : ℕ) : Fintype (outputs t c) := Fintype.ofEquiv _ (outputsEquiv t c).symm

theorem outputs_card (t c : ℕ) : Fintype.card (outputs t c) = countBelow t c := by
  rw [Fintype.card_congr (outputsEquiv t c), card_slice]
  simp [countBelow, unrestricted, triangle]

private theorem taylor_homogeneous {F : Type*} [Field F] {P : MvPolynomial (Fin 3) F}
    {t : ℕ} (hP : P.IsWeightedHomogeneous (fun _ => (1 : ℕ)) t) :
    (taylor P).IsWeightedHomogeneous (fun _ => (1 : ℕ)) t := by
  apply hP.bind₁
  intro i
  fin_cases i
  · exact ((isWeightedHomogeneous_X F _ (0 : Fin 3)).sub
      (isWeightedHomogeneous_X F _ (1 : Fin 3))).add
      (isWeightedHomogeneous_X F _ (2 : Fin 3))
  · exact isWeightedHomogeneous_X F _ (0 : Fin 3)
  · exact isWeightedHomogeneous_X F _ (1 : Fin 3)

/-- A homogeneous residual map has only the indicated low-weight output coefficients. -/
theorem residual_rank {F : Type*} [Field F] (U : Finset Exp) (t c : ℕ)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 = t) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (U : Set Exp)))) ≤
      countBelow t c := by
  let S := restrictSupport F (outputs t c)
  have hfinite : Module.Finite F S := Module.Finite.of_basis (basisRestrictSupport F _)
  have hdim : finrank F S = countBelow t c := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _), outputs_card]
  rw [← hdim]
  apply Submodule.finrank_mono
  rintro Q ⟨P,rfl⟩
  change ∀ e ∈ (weightedTruncation outputWeight c (taylor P.val)).support, e ∈ outputs t c
  intro e he
  have hn := mem_support_iff.mp he
  change (weightedTruncation outputWeight c (taylor P.val)).coeff e ≠ 0 at hn
  rw [coeff_weightedTruncation] at hn
  split_ifs at hn with hc
  · have hP : P.val.IsWeightedHomogeneous (fun _ => (1 : ℕ)) t := by
      intro u hu
      rw [total_weight]
      exact ht u (P.property (mem_support_iff.mpr hu))
    have heq := taylor_homogeneous hP hn
    rw [total_weight] at heq
    rw [output_weight] at hc
    exact ⟨heq,hc⟩
  · exact False.elim (hn rfl)

/-- The finite common-parent bound; all parent multiples may be charged together. -/
theorem finite_parent_rank {F : Type*} [Field F] (S U : Finset Exp) (j t c : ℕ)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 = t)
    (hS : ∀ e ∈ U, (conic ^ j * monomial e (1 : F)).support ⊆ S) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) + U.card ≤
      S.card + countBelow t (c - 2 * j) := by
  have hmem : ∀ Q ∈ restrictSupport F (U : Set Exp),
      conic ^ j * Q ∈ restrictSupport F (S : Set Exp) := by
    intro Q hQ
    rw [Q.as_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : conic ^ j * monomial e (1 : F) ∈ restrictSupport F (S : Set Exp) :=
      hS e (hQ he)
    have hh' := (restrictSupport F (S : Set Exp)).smul_mem (Q.coeff e) hh
    simpa only [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one] using hh'
  let _ : Module.Finite F (restrictSupport F (S : Set Exp)) :=
    Module.Finite.of_basis (basisRestrictSupport F _)
  let _ : Module.Finite F (restrictSupport F
    (U : Set Exp)) := Module.Finite.of_basis (basisRestrictSupport F _)
  have h := conic_parent_rank (restrictSupport F (S : Set Exp))
    (restrictSupport F (U : Set Exp)) j c hmem
  have hdim (V : Finset Exp) : finrank F (restrictSupport F (V : Set Exp)) = V.card := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hdim, hdim] at h
  exact h.trans (Nat.add_le_add_left (residual_rank U t (c - 2 * j) ht) _)

/-- The finite common-parent bound; all parent multiples may be charged together. -/
theorem finite_polynomial_parent_rank {F : Type*} [Field F] (S U : Finset Exp)
    (P : MvPolynomial (Fin 3) F) (s t c : ℕ)
    (hne : P ≠ 0) (horder : taylor P ∈ restrictWeightedOrder outputWeight s)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 = t)
    (hS : ∀ e ∈ U, (P * monomial e (1 : F)).support ⊆ S) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) + U.card ≤
      S.card + countBelow t (c - s) := by
  have hmem : ∀ Q ∈ restrictSupport F (U : Set Exp),
      P * Q ∈ restrictSupport F (S : Set Exp) := by
    intro Q hQ
    rw [Q.as_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : P * monomial e (1 : F) ∈ restrictSupport F (S : Set Exp) :=
      hS e (hQ he)
    have hh' := (restrictSupport F (S : Set Exp)).smul_mem (Q.coeff e) hh
    simpa only [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one] using hh'
  let _ : Module.Finite F (restrictSupport F (S : Set Exp)) :=
    Module.Finite.of_basis (basisRestrictSupport F _)
  let _ : Module.Finite F (restrictSupport F
    (U : Set Exp)) := Module.Finite.of_basis (basisRestrictSupport F _)
  have h := polynomial_parent_rank (restrictSupport F (S : Set Exp))
    (restrictSupport F (U : Set Exp)) P s c hne horder hmem
  have hdim (V : Finset Exp) : finrank F (restrictSupport F (V : Set Exp)) = V.card := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hdim, hdim] at h
  exact h.trans (Nat.add_le_add_left (residual_rank U t (c - s) ht) _)

#print axioms outputs_card
#print axioms residual_rank
#print axioms finite_parent_rank
#print axioms finite_polynomial_parent_rank
end
end ProximityGap.QuadraticParentFinite
