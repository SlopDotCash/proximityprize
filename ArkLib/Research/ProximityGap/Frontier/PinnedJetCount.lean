/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedLocalTests
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.DirectJetList

/-! # The regular Taylor count with pinned agreements

The regular family is projected to its finite set of initial jets.
The polynomial carried by each jet supplies the finite-family tests.
No equations of the shortened prefix have to extend to a whole prime.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedJetCuts
open MvPolynomial PolynomialDifferential Finset
open ReedSolomon ReedSolomon.HiddenDerivative
noncomputable section
variable {F : Type*} [Field F] {r k n A ν : ℕ}

/-- A common regular centre avoiding the whole evaluation grid. -/
theorem center_off_grid [Infinite F] (Q : DifferentialPolynomial F r) (dom : Fin n ↪ F)
    (T : Finset (Polynomial F))
    (hT : ∀ P ∈ T, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0) :
    ∃ ξ : F, (∀ i, dom i ≠ ξ) ∧
      ∀ P ∈ T, jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ P) ≠ 0 := by
  classical
  let U := T.image (differentialSpecialization (separant Q (Fin.last r)))
  let V := univ.image (fun i => Polynomial.X - Polynomial.C (dom i))
  have hn : ∀ q ∈ U ∪ V, q ≠ 0 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨P, hp, rfl⟩ := mem_image.mp h
      exact hT P hp
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact Polynomial.X_sub_C_ne_zero _
  obtain ⟨ξ, hξ⟩ := Polynomial.exists_forall_eval_ne_zero (U ∪ V) id hn
  refine ⟨ξ, ?_, ?_⟩
  · intro i hi
    have he := hξ _ (mem_union_right U (mem_image_of_mem _ (mem_univ i)))
    simp [hi] at he
  · intro P hp
    rw [← eval_differentialSpecialization]
    exact hξ _ (mem_union_left V (mem_image_of_mem _ hp))

/-- The pinned agreement bound on actual solutions over an algebraically closed field. -/
theorem regular_closed [IsAlgClosed F] (Q : DifferentialPolynomial F r)
    (hd : jetTotalDegree Q ≤ ν) (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (T : Finset (Polynomial F))
    (hdeg : ∀ P ∈ T, P.degree < k)
    (hsol : ∀ P ∈ T, differentialSpecialization Q P = 0)
    (hsep : ∀ P ∈ T, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hA : ∀ P ∈ T, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (T.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * rate n A k ν ^ r := by
  classical
  obtain ⟨ξ, hoff, hξ⟩ := center_off_grid Q dom T hsep
  let J := T.image (polynomialJet (d := r) ξ)
  have hcard : J.card = T.card := card_image_polynomialJet ξ Q k hbin T hdeg hsol hξ
  have hex : ∀ x ∈ J, ∃ p ∈ T, polynomialJet (d := r) ξ p = x :=
    fun _ h => mem_image.mp h
  choose! p hmem hjet using hex
  let H := initialJetPrimeFamily ξ Q
  have hcover : ∀ x ∈ J, ∃ P ∈ H, x ∈ zeroLocus F P := by
    intro x hx
    have hp := hmem x hx
    rw [← hjet x hx]
    apply exists_mem_initialJetPrimeFamily_of_regular ξ Q
    · exact aeval_initialJetEquation_polynomialJet ξ Q (p x) (hsol _ hp)
    · rw [aeval_initialJetSeparant]
      exact hξ _ hp
  let rel := fun (x : Fin (r + 1) → F) i => (p x).eval (dom i) = y i
  have hprice := rate_one_le hk hkA hAn ν
  have hsum : (∑ P ∈ H, affineDegree P) ≤ jetTotalDegree Q := by
    simpa only [H, Nat.cast_one, one_pow, mul_one] using
      sum_affineDegree_mul_pow_initialJetPrimeFamily_le_jetTotalDegree ξ Q 1
  rw [← hcard]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (pow_nonneg (zero_le_one.trans hprice) r))
  rw [sum_mul]
  refine card_le_sum_of_forall_mem_zeroLocus H _ J hcover ?_
  intro P hP
  have : P.IsPrime := isPrime_of_mem_initialJetPrimeFamily hP
  let U := J.filter (· ∈ zeroLocus F P)
  have hsub : U ⊆ J := filter_subset _ _
  have heq : (J : Set (Fin (r + 1) → F)) ∩ zeroLocus F P = ↑U := by
    ext x
    simp [U]
  rw [heq, Set.ncard_coe_finset]
  have hdim := natDegree_affineHilbertPolynomial_of_mem_initialJetPrimeFamily hP
  have he : rate n A k ν ^ (affineHilbertPolynomial P).natDegree = rate n A k ν ^ r :=
    congrArg (fun j : ℕ => rate n A k ν ^ j) hdim
  rw [← he]
  apply LocalIncidence.card_le rel hprice U (fun _ h => (mem_filter.mp h).2)
    (fun x hx => hA _ (hmem x (hsub hx)))
  intro V hV hmany
  refine local_tests ξ Q hd dom y hoff hkA hAn hbin p V ?_ hmany
  intro x hx
  have hj := hsub (hV hx)
  have hp := hmem x hj
  refine ⟨hjet x hj, hdeg _ hp, hsol _ hp, ?_⟩
  rw [← hjet x hj]
  exact hξ _ hp

/-- Base change gives the pinned price over arbitrary fields, including finite fields.
The upper degree `ν` sets the per-dimension price. The actual jet degree of `Q`
appears as the multiplier, so the bound can be summed over irreducible factors. -/
theorem regular (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (S : Finset (Polynomial F))
    (hsep : ∀ P ∈ S, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * rate n A k ν ^ r := by
  classical
  let E := AlgebraicClosure F
  let f : F →+* E := algebraMap F E
  let D := dom.trans ⟨f, f.injective⟩
  let T := S.image (Polynomial.map f)
  have hm := map_regularSolutionFamily f.injective Q S (Fin.last r) k
    (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).1) hsep
  have hb : ∀ i, r < i → i < k → (i.choose r : E) ≠ 0 := by
    intro i hri hik hz
    exact hbin i hri hik (f.injective (by simpa using hz))
  have ha : ∀ P ∈ T, A ≤ {i | P.eval (D i) = f (y i)}.ncard := by
    intro P hP
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hP
    have h : A ≤ {i | P.eval (dom i) = y i}.ncard := by
      have he : {i | P.eval (dom i) = y i} =
          (↑(univ.filter fun i => P.eval (dom i) = y i) : Set (Fin n)) := by ext; simp
      rw [he, Set.ncard_coe_finset]
      simpa [ReedSolomon.closePolynomialSet, ReedSolomon.polynomialAgreementSet]
        using (hS P hp).2.2
    apply h.trans
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro i hi
    change (P.map f).eval (f (dom i)) = f (y i)
    rw [Polynomial.eval_map_apply, show P.eval (dom i) = y i from hi]
  have hbound := regular_closed (MvPolynomial.map f Q) ((jetTotalDegree_map_eq
    f.injective Q).le.trans hd) D (fun i => f (y i)) hk hkA hAn hb T
    (fun P h => (hm P h).1) (fun P h => (hm P h).2.1) (fun P h => (hm P h).2.2) ha
  simpa only [T, card_image_of_injective _ (Polynomial.map_injective f f.injective),
    jetTotalDegree_map_eq f.injective] using hbound

#print axioms center_off_grid
#print axioms regular_closed
#print axioms regular
end
end ProximityGap.PinnedJetCuts
