/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGradeTaylor
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount

/-! # Regular solution counts from one true affine grade

Adapted from `WeightedPinnedCount` by the Proximity Prize Contributors.
The single cap J controls every Taylor numerator through `SupportWeightOffset`.
Initial weights, density rate, and exact lift multiplicity retain the published API.
The numerator of the final bound is the actual affine weighted degree of Q.
-/
set_option autoImplicit false
namespace ProximityGap.AffineGradeTaylor
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor
open ReedSolomon ReedSolomon.HiddenDerivative ShiftedPowerLift
noncomputable section
variable {F : Type*} [Field F] {r k n A J u b : ℕ}

/-- Regular price per unit of actual affine grade. -/
def price (r n A k u b J : ℕ) : ℚ :=
  rate n A k (cost r u b J) ^ r / multiplicity r u b

theorem price_nonneg (r n A k u b J : ℕ) : 0 ≤ price r n A k u b J := by
  unfold price rate
  positivity

/-- A subset larger than a whole fibre has at least two different images. -/
private theorem distinct_images {σ τ : Type*} (π : σ → τ)
    (U : Finset σ) (M : ℕ) (hU : ∀ x ∈ U, ∀ V ⊆ U,
      (∀ z ∈ V, π z = π x) → V.card ≤ M)
    (V : Finset σ) (hV : V ⊆ U) (h : M < V.card) :
    ∃ x ∈ V, ∃ z ∈ V, π x ≠ π z := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt h)
  refine ⟨x, hx, ?_⟩
  by_contra! he
  exact h.not_ge (hU x (hV hx) V hV fun z hz => (he z hz).symm)

/-- The regular count over an algebraic closure. -/
theorem regular_closed [IsAlgClosed F] (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hu : 0 < u) (hcost : u ≤ b + loss r u b J)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hM : (multiplicity r u b : ℚ) ≤ rate n A k (cost r u b J))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (T : Finset (Polynomial F))
    (hdeg : ∀ P ∈ T, P.degree < k)
    (hsol : ∀ P ∈ T, differentialSpecialization Q P = 0)
    (hsep : ∀ P ∈ T, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hA : ∀ P ∈ T, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (T.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      price r n A k u b J := by
  classical
  obtain ⟨ξ, hoff, hξ⟩ := PinnedJetCuts.center_off_grid Q dom T hsep
  let jets := T.image (polynomialJet (d := r) ξ)
  have hcard : jets.card = T.card := card_image_polynomialJet ξ Q k hbin T hdeg hsol hξ
  by_cases hn : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (price_nonneg ..)
  let w : Fin (r + 1) → ℕ := weight u b
  have hwpos : ∀ i, 0 < w i := fun i => Nat.add_pos_left hu _
  obtain ⟨γ, U, _, hU, hm, hfib⟩ := exists_finite_lift w hwpos hchar jets
  let π := powerMap w γ
  let g := pullback w γ (initialJetEquation ξ Q)
  let f := fun i => (X i ^ w i + C (γ i) : MvPolynomial (Fin (r + 1)) F)
  have hf : ∀ i, (f i).totalDegree ≤ w i := by
    intro i
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · simp
  have hg : g ≠ 0 := by
    intro he
    have h0 := pullback_injective w hwpos γ (he.trans (map_zero (pullback w γ)).symm)
    apply initialJetEquation_ne_zero_of_initialJetSeparant_ne_zero ξ Q _ h0
    obtain ⟨P, hp⟩ := hn
    intro h
    apply hξ P hp
    rw [← aeval_initialJetSeparant, h, map_zero]
  have hdeg_g : g.totalDegree ≤ Q.weightedTotalDegree (jetWeight u b) :=
    (totalDegree_pullback_le w γ _).trans (initial ξ Q u b)
  have hex : ∀ x ∈ U, ∃ p ∈ T, polynomialJet (d := r) ξ p = π x :=
    fun x hx => mem_image.mp ((hm x).mp hx)
  choose! p hmem hjet using hex
  have hzero : ∀ x ∈ U, aeval x g = 0 := by
    intro x hx
    have hh : aeval x g = aeval (π x) (initialJetEquation ξ Q) :=
      eval_pullback w γ x _
    rw [hh, ← hjet x hx]
    exact aeval_initialJetEquation_polynomialJet ξ Q (p x) (hsol _ (hmem x hx))
  let rel := fun x i => (p x).eval (dom i) = y i
  let R := rate n A k (cost r u b J)
  have hR : 1 ≤ R := rate_one_le hk hkA hAn (hu.trans_le (le_max_left _ _))
  have ht : ∀ V ⊆ U, R < (V.card : ℚ) → LocalIncidence.LocalCuts rel A R V := by
    intro V hV hv
    have hv' : multiplicity r u b < V.card := by exact_mod_cast hM.trans_lt hv
    refine local_tests ξ Q hJ hcost f hf π (fun x P => eval_pullback w γ x P)
      dom y hoff hkA hAn hbin p V ?_ (distinct_images π U _ ?_ V hV hv')
    · intro x hx
      have hp := hmem x (hV hx)
      refine ⟨hjet x (hV hx), hdeg _ hp, hsol _ hp, ?_⟩
      rw [← hjet x (hV hx)]
      exact hξ _ hp
    · intro x hx S hS hs
      refine le_trans (card_le_card ?_) (hfib (π x) ((hm x).mp hx)).le
      exact fun z hz => mem_filter.mpr ⟨hS hz, hs z hz⟩
  have hbound := LocalIncidence.hypersurface_of_large rel hR U g hg hzero
    (fun x hx => hA _ (hmem x hx)) ht
  rw [Nat.card_fin, Nat.add_sub_cancel, hU, hcard, Nat.cast_mul] at hbound
  unfold price
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast
    (multiplicity_pos r b hu) : (0 : ℚ) < multiplicity r u b)]
  exact hbound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_g)
    (pow_nonneg (zero_le_one.trans hR) r))

/-- Weighted regular count over an arbitrary field by injective base change. -/
theorem regular (Q : DifferentialPolynomial F r) (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hu : 0 < u) (hcost : u ≤ b + loss r u b J)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hM : (multiplicity r u b : ℚ) ≤ rate n A k (cost r u b J))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (S : Finset (Polynomial F))
    (hsep : ∀ P ∈ S, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      price r n A k u b J := by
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
  have he (w : JetVariable r → ℕ) :
      (MvPolynomial.map f Q).weightedTotalDegree w = Q.weightedTotalDegree w := by
    unfold weightedTotalDegree
    rw [MvPolynomial.support_map_of_injective Q f.injective]
  have hchar' : ∀ i : Fin (r + 1), (weight u b i : E) ≠ 0 := by
    intro i hi
    exact hchar i (f.injective (by simpa using hi))
  have hbound := regular_closed (MvPolynomial.map f Q) ((he _).le.trans hJ) hu hcost hchar' hM D
    (fun i => f (y i)) hk hkA hAn hb T
    (fun P h => (hm P h).1) (fun P h => (hm P h).2.1) (fun P h => (hm P h).2.2) ha
  simpa only [T, card_image_of_injective _ (Polynomial.map_injective f f.injective),
    he] using hbound

#print axioms price_nonneg
#print axioms regular_closed
#print axioms regular
end
end ProximityGap.AffineGradeTaylor
