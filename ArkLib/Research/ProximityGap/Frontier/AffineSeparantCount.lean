/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.AffineSeparantCuts
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount
import ArkLib.Research.ProximityGap.Frontier.WeightedFiberPricing
import ArkLib.Research.ProximityGap.Frontier.FiberCutIncidence

/-! # Regular solution counts charging the actual separant grade

Adapted from `WeightedPinnedFiniteMap` and `AffineGradeCount`, by the
Proximity Prize Contributors. The lift and base change are unchanged. The new differential
recurrence uses cost max(u,b+delta+s), with s bounding the actual separant grade.
The finite-map incidence theorem handles single-image
subfamilies by coordinate cuts. For `r < k` their degrees fit the Taylor
price, independently of the number of sheets in the lift.
-/
set_option autoImplicit false
namespace ProximityGap.AffineSeparantFlow
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor
open ReedSolomon ReedSolomon.HiddenDerivative ShiftedPowerLift
noncomputable section
variable {F : Type*} [Field F] {r k n A J u b s : ℕ}

/-- The new regular price, using the actual separant budget s. -/
def price (r n A k u b J s : ℕ) : ℚ :=
  rate n A k (cost r u b J s)^r / multiplicity r u b

theorem price_nonneg (r n A k u b J s : ℕ) : 0 ≤ price r n A k u b J s := by
  unfold price rate
  positivity

/-- Each affine weight is paid for by k copies of the Taylor cost. -/
theorem weight_le_mul_cost (hkr : r < k) (i : Fin (r + 1)) :
    weight u b i ≤ k * cost r u b J s := by
  have hu : u ≤ cost r u b J s := le_max_left _ _
  have hb : b ≤ cost r u b J s := by unfold cost; omega
  calc
    weight u b i ≤ cost r u b J s + cost r u b J s * i.val :=
      Nat.add_le_add hu (Nat.mul_le_mul_right _ hb)
    _ = (i.val + 1) * cost r u b J s := by ring
    _ ≤ k * cost r u b J s := Nat.mul_le_mul_right _ (by omega)

/-- The geometric coordinate price is automatic in the usual Taylor range.
No hypothesis on the product of weights is used. -/
theorem weight_le_rate (hkr : r < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (i : Fin (r + 1)) : (weight u b i : ℚ) ≤ rate n A k (cost r u b J s) := by
  have hw : (weight u b i : ℚ) ≤ ((k * cost r u b J s : ℕ) : ℚ) :=
    Nat.cast_le.mpr (weight_le_mul_cost hkr i)
  apply hw.trans
  unfold rate
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)).mpr
  have h : k * cost r u b J s * A ≤ k * n * cost r u b J s := by
    calc
      _ ≤ k * cost r u b J s * n := Nat.mul_le_mul_left _ hAn
      _ = _ := by ring
  exact_mod_cast h

/-- The regular count over an algebraic closure, with no sheet-count guard. -/
theorem regular_closed [IsAlgClosed F] (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hsepGrade : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) (hu : 0 < u)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hkr : r < k)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hfac : ∀ j < k, (j.factorial : F) ≠ 0)
    (T : Finset (Polynomial F))
    (hdeg : ∀ P ∈ T, P.degree < k)
    (hsol : ∀ P ∈ T, differentialSpecialization Q P = 0)
    (hsep : ∀ P ∈ T, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hA : ∀ P ∈ T, A ≤ {i | P.eval (dom i) = y i}.ncard) :
    (T.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      price r n A k u b J s := by
  classical
  have hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0 := by
    intro i hri hik heq
    have hh := congrArg (fun N : ℕ => (N : F)) (Nat.choose_mul_factorial_mul_factorial hri.le)
    simp only [Nat.cast_mul, heq, zero_mul] at hh
    exact hfac i hik hh.symm
  obtain ⟨ξ, hoff, hξ⟩ := PinnedJetCuts.center_off_grid Q dom T hsep
  let jets := T.image (polynomialJet (d := r) ξ)
  have hcard : jets.card = T.card := card_image_polynomialJet ξ Q k hbin T hdeg hsol hξ
  by_cases hn : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (price_nonneg ..)
  let w : Fin (r + 1) → ℕ := weight u b
  have hwpos : ∀ i, 0 < w i := fun i => Nat.add_pos_left hu _
  obtain ⟨γ, U, _, hU, hm, _⟩ := exists_finite_lift w hwpos hchar jets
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
  let R := rate n A k (cost r u b J s)
  have hR : 1 ≤ R := rate_one_le hk hkA hAn (hu.trans_le (le_max_left _ _))
  have ht : ∀ V ⊆ U, (∃ x ∈ V, ∃ z ∈ V, π x ≠ π z) →
      LocalIncidence.LocalCuts rel A R V := by
    intro V hV hv
    refine local_tests ξ Q hJ hsepGrade hs f hf π (fun x P => eval_pullback w γ x P)
      dom y hoff hkA hAn hfac p V ?_ hv
    intro x hx
    have hp := hmem x (hV hx)
    refine ⟨hjet x (hV hx), hdeg _ hp, hsol _ hp, ?_⟩
    rw [← hjet x (hV hx)]
    exact hξ _ hp
  have hcoord : ∀ i, ((f i).totalDegree : ℚ) ≤ R := fun i =>
    (Nat.cast_le.mpr (hf i)).trans (weight_le_rate hkr hkA hAn i)
  have hbound := LocalIncidence.hypersurface_of_finite_map rel hR f hcoord
    (coordinate_fiber_finite w hwpos γ) U g hg hzero
    (fun x hx => hA _ (hmem x hx)) (by
      intro V hV hv
      apply ht V hV
      simpa only [f, coordinate_evaluation] using hv)
  rw [Nat.card_fin, Nat.add_sub_cancel, hU, hcard, Nat.cast_mul] at hbound
  unfold price
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast
    (multiplicity_pos r b hu) : (0 : ℚ) < multiplicity r u b)]
  exact hbound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_g)
    (pow_nonneg (zero_le_one.trans hR) r))

/-- The regular solution bound over any field, with no sheet-count guard.
The order restriction `r < k` pays for every coordinate cut. -/
theorem regular (Q : DifferentialPolynomial F r) (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hsepGrade : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) (hu : 0 < u)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hkr : r < k)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hfac : ∀ j < k, (j.factorial : F) ≠ 0)
    (S : Finset (Polynomial F))
    (hsep : ∀ P ∈ S, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      price r n A k u b J s := by
  classical
  let E := AlgebraicClosure F
  let f : F →+* E := algebraMap F E
  let D := dom.trans ⟨f, f.injective⟩
  let T := S.image (Polynomial.map f)
  have hm := map_regularSolutionFamily f.injective Q S (Fin.last r) k
    (fun P hP => (hS P hP).2.1) (fun P hP => (hS P hP).1) hsep
  have hb : ∀ j < k, (j.factorial : E) ≠ 0 := by
    intro j hj hz
    exact hfac j hj (f.injective (by simpa using hz))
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
  have hS' : (separant (MvPolynomial.map f Q) (Fin.last r)).weightedTotalDegree
      (jetWeight u b) ≤ s := by
    rw [← map_separant]
    unfold weightedTotalDegree
    rw [MvPolynomial.support_map_of_injective _ f.injective]
    exact hsepGrade
  have hbound := regular_closed (MvPolynomial.map f Q) ((he _).le.trans hJ) hS' hs hu hchar' hkr D
    (fun i => f (y i)) hk hkA hAn hb T
    (fun P h => (hm P h).1) (fun P h => (hm P h).2.1) (fun P h => (hm P h).2.2) ha
  simpa only [T, card_image_of_injective _ (Polynomial.map_injective f f.injective),
    he] using hbound

#print axioms price_nonneg
#print axioms weight_le_mul_cost
#print axioms weight_le_rate
#print axioms regular_closed
#print axioms regular
end
end ProximityGap.AffineSeparantFlow
