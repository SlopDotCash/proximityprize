/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.AffineSeparantFlow

/-! # Pinned cuts charging the actual separant grade -/
set_option autoImplicit false
namespace ProximityGap.AffineSeparantFlow
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor
noncomputable section
variable {F : Type*} [Field F] {r u b J s k n A : ℕ}

def cost (r u b J s : ℕ) : ℕ := max u (b+AffineGradeTaylor.loss r u b J+s)

def commonAt (ξ : F) (Q : DifferentialPolynomial F r) (L j : ℕ) :
    MvPolynomial (Fin (r + 1)) F :=
  initialJetEquation ξ (SeparatedDenominatorTaylor.common (velocity Q)
    (separant Q (Fin.last r)) (some 0) L j)

theorem commonAt_degree (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hS : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) {L j : ℕ} (hj : j < L) :
    (commonAt ξ Q L j).weightedTotalDegree (weight u b) ≤ L * cost r u b J s :=
  (initial ξ _ u b).trans (common_degree Q hJ hS hs hj)

theorem eval_commonAt (ξ : F) (Q : DifferentialPolynomial F r) (P : Polynomial F)
    (hQ : differentialSpecialization Q P = 0) {L j : ℕ} (hj : j < L)
    (hchar : (j.factorial : F) ≠ 0) :
    aeval (polynomialJet ξ P) (commonAt ξ Q L j) =
      (aeval (polynomialJet ξ P) (initialJetSeparant ξ Q)) ^ (2*(L-1)) *
        (Polynomial.taylor ξ P).coeff j := by
  let S := separant Q (Fin.last r)
  let M := SeparatedDenominatorTaylor.numerator (velocity Q) S (some 0) j
  have hn : differentialSpecialization M P = differentialSpecialization S P ^ (2*j) *
      Polynomial.derivative^[j] P := solution_numerator Q P hQ j
  have hc : differentialSpecialization
      (SeparatedDenominatorTaylor.common (velocity Q) S (some 0) L j) P =
      Polynomial.C ((j.factorial : F)⁻¹) * differentialSpecialization M P *
        differentialSpecialization S P ^ (2*(L-1-j)) := by
    change (differentialSpecializationHom P) (_ * _) = _
    rw [map_mul, map_mul, map_pow]
    simp only [differentialSpecializationHom_apply, differentialSpecialization_C, M]
  have hf := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) (k := j)) P
  change j.factorial • Polynomial.hasseDeriv j P = Polynomial.derivative^[j] P at hf
  have hpow : 2*j + 2*(L-1-j) = 2*(L-1) := by omega
  have hinit (G : DifferentialPolynomial F r) :
      aeval (polynomialJet ξ P) (initialJetEquation ξ G) =
        (differentialSpecialization G P).eval ξ := by
    rw [aeval_initialJetEquation, ← eval_differentialSpecialization]
  change aeval (polynomialJet ξ P) (initialJetEquation ξ _) = _
  rw [hinit, hc, hn, ← hf]
  rw [aeval_initialJetSeparant, ← eval_differentialSpecialization]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    nsmul_eq_mul, Polynomial.eval_natCast, Polynomial.taylor_coeff]
  change (j.factorial:F)⁻¹ * ((differentialSpecialization S P).eval ξ ^ (2*j) *
    ((j.factorial:F) * (Polynomial.hasseDeriv j P).eval ξ)) *
      (differentialSpecialization S P).eval ξ ^ (2*(L-1-j)) = _
  calc
    _ = ((j.factorial:F)⁻¹ * (j.factorial:F)) *
        ((differentialSpecialization S P).eval ξ ^ (2*j) *
          (differentialSpecialization S P).eval ξ ^ (2*(L-1-j))) *
            (Polynomial.hasseDeriv j P).eval ξ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hchar, one_mul, ← pow_add, hpow]

def cut (ξ : F) (Q : DifferentialPolynomial F r) (L : ℕ) (a : Fin L → F) (d : F) :
    MvPolynomial (Fin (r + 1)) F :=
  (∑ j, C (a j) * commonAt ξ Q L j.val) + C d * initialJetSeparant ξ Q ^ (2*(L-1))

theorem cut_degree (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hS : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) {L : ℕ} (a : Fin L → F) (d : F)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight u b i) :
    (aeval f (cut ξ Q L a d)).totalDegree ≤ L * cost r u b J s := by
  unfold cut
  rw [map_add, map_sum]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j _
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (pull _ f hf _).trans (commonAt_degree ξ Q hJ hS hs j.isLt)
  · rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (pull _ f hf _).trans
    have hsep := (initial ξ (separant Q (Fin.last r)) u b).trans hS
    have hp := (weightedTotalDegree_pow_le (weight u b) (initialJetSeparant ξ Q) (2*(L-1))).trans
      (Nat.mul_le_mul_left _ hsep)
    apply hp.trans
    have hc : 2*s ≤ cost r u b J s := (by omega : 2*s ≤ b+AffineGradeTaylor.loss r u b J+s).trans
      (le_max_right _ _)
    calc
      _ = (L-1)*(2*s) := by ring
      _ ≤ L*(2*s) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ hc

theorem eval_cut (ξ : F) (Q : DifferentialPolynomial F r) (P : Polynomial F)
    (hQ : differentialSpecialization Q P = 0)
    (hsep : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ P) ≠ 0)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    {L : ℕ} (hL : L ≤ k) (a : Fin L → F) (d : F) :
    aeval (polynomialJet ξ P) (cut ξ Q L a d) = 0 ↔
      (∑ j : Fin L, a j * (Polynomial.taylor ξ P).coeff j.val) + d = 0 := by
  let S := aeval (polynomialJet ξ P) (initialJetSeparant ξ Q)
  have hs : S ≠ 0 := by simpa only [S, aeval_initialJetSeparant] using hsep
  have ht (j : Fin L) : aeval (polynomialJet ξ P) (C (a j) * commonAt ξ Q L j.val) =
      S ^ (2*(L-1)) * (a j * (Polynomial.taylor ξ P).coeff j.val) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_self_apply,
      eval_commonAt ξ Q P hQ j.isLt (hchar j.val (j.isLt.trans_le hL))]
    ring
  unfold cut
  rw [map_add, map_sum]
  simp_rw [ht]
  rw [← mul_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_pow]
  change S ^ _ * _ + d*S^_ = 0 ↔ _
  rw [mul_comm d, ← mul_add, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

/-- Each lifted jet represents a solution of the same equation. Two distinct
images ensure fewer than k sites are shared, even when the lift has nontrivial fibres.
The set of pinned sites is chosen using just these solutions. -/
theorem local_tests (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hS : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight u b i)
    (π : (τ → F) → Fin (r + 1) → F)
    (hπ : ∀ x (P : MvPolynomial (Fin (r + 1)) F), aeval x (aeval f P) = aeval (π x) P)
    (dom : Fin n ↪ F) (y : Fin n → F) (hoff : ∀ i, dom i ≠ ξ)
    (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    (p : (τ → F) → Polynomial F) (T : Finset (τ → F))
    (hT : ∀ x ∈ T, polynomialJet (d := r) ξ (p x) = π x ∧ (p x).degree < k ∧
      differentialSpecialization Q (p x) = 0 ∧
      jetEvaluation (separant Q (Fin.last r)) ξ (π x) ≠ 0)
    (htwo : ∃ x ∈ T, ∃ z ∈ T, π x ≠ π z) :
    LocalIncidence.LocalCuts (fun x i => (p x).eval (dom i) = y i)
      A (rate n A k (cost r u b J s)) T := by
  classical
  let pins := univ.filter fun i => ∀ x ∈ T, (p x).eval (dom i) = y i
  have hpin (x) (hx : x ∈ T) (i) (hi : i ∈ pins) :
      (p x).eval (dom i) = y i := (mem_filter.mp hi).2 x hx
  have hu : pins.card < k := by
    obtain ⟨x, hx, z, hz, hne⟩ := htwo
    by_contra! h
    have heq : p x = p z := Polynomial.eq_of_degree_sub_lt_of_eval_index_eq
      pins dom.injective.injOn ((Polynomial.degree_sub_le _ _).trans_lt
        ((max_lt (hT x hx).2.1 (hT z hz).2.1).trans_le (Nat.cast_le.mpr h)))
      (fun i hi => (hpin x hx i hi).trans (hpin z hz i hi).symm)
    exact hne ((hT x hx).1.symm.trans ((congrArg (polynomialJet (d := r) ξ) heq).trans
      (hT z hz).1))
  let sites := pins.image dom
  have hsites : sites.card = pins.card := card_image_of_injective pins dom.injective
  have hout : ξ ∉ sites := by
    rintro h
    obtain ⟨i, _, he⟩ := mem_image.mp h
    exact hoff i he
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let vals : sites → F := fun z => y (Function.invFun dom z.val)
  have hval (x) (hx : x ∈ T) (z : sites) : (p x).eval z.val = vals z := by
    obtain ⟨i, hi, he⟩ := mem_image.mp z.property
    unfold vals
    rw [← he, Function.leftInverse_invFun dom.injective i]
    exact hpin x hx i hi
  choose w c happ using fun i => PinnedTaylor.eval_affine k hout (dom i) vals
  refine ⟨pins, (k - sites.card) * cost r u b J s, fun i =>
    aeval f (cut ξ Q (k - sites.card) (w i) (c i - y i)),
    hu.trans_le hkA, ?_, ?_⟩
  · rw [hsites, Fintype.card_fin]
    exact short_price hu hkA hAn
  intro i hi
  refine ⟨cut_degree ξ Q hJ hS hs _ _ f hf, ?_, ?_⟩
  · by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  intro x hx
  obtain ⟨hjet, hdeg, hsol, hsep⟩ := hT x hx
  have hsep' : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ (p x)) ≠ 0 :=
    hjet.symm ▸ hsep
  have he := eval_cut ξ Q (p x) hsol hsep' hchar
    (Nat.sub_le k sites.card) (w i) (c i - y i)
  rw [hjet] at he
  change (p x).eval (dom i) = y i ↔ _
  rw [hπ, he, happ i (p x) hdeg (hval x hx), ← add_sub_assoc, sub_eq_zero]

#print axioms local_tests
#print axioms commonAt_degree
#print axioms eval_commonAt
#print axioms cut_degree
#print axioms eval_cut
end
end ProximityGap.AffineSeparantFlow
