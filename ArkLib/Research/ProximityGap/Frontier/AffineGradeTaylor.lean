/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTests

/-! # Taylor cuts from a single affine grade

The support-offset argument adapts Quang Dao's `TaylorIndexWeight`.
The numerator induction and pinned cuts adapt `WeightedPinnedTaylor` and
`WeightedPinnedTests`, by the Proximity Prize Contributors. A single true
weighted-degree cap is preserved through substitution; separate maxima of
jet degree and derivative index are never added.
-/
set_option autoImplicit false
namespace ProximityGap.AffineGradeTaylor
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor
noncomputable section
variable {F : Type*} [Field F] {r u b J k n A : ℕ}

/-- The top separant removes the weight of the last jet. -/
def loss (r u b J : ℕ) : ℕ := J - (u + b * r)

/-- Cost of one necessary cleared Taylor coefficient. -/
def cost (r u b J : ℕ) : ℕ := max u (b + 2 * loss r u b J)

/-- Each universal jet has affine weight at most b times its displacement
exponent plus the weight of its source jet. -/
theorem jet_supportOffset (K j u b : ℕ) :
    SupportWeightOffset
      (Finsupp.weight (fun o : Option (Fin K) => o.elim 0 (weight u b)))
      (b • Finsupp.applyAddHom none) (u + b * j)
      (universalTaylorJet (F := F) K j) := by
  classical
  apply SupportWeightOffset.sum
  intro l hl
  apply SupportWeightOffset.monomial
  have hj := (Finset.mem_filter.mp hl).2
  simp only [map_add, Finsupp.weight_single, Option.elim_some,
    Option.elim_none, AddMonoidHom.smul_apply,
    Finsupp.applyAddHom_apply, Finsupp.single_apply, Option.some_ne_none,
    ↓reduceIte, smul_eq_mul, weight]
  have he : b * (l.val - j) + b * j = b * l.val := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  omega

/-- Taylor substitution preserves the true affine grade with an additive
allowance for the displacement degree. -/
theorem residual_supportOffset (K : ℕ) (ξ : F) (Q : DifferentialPolynomial F r)
    (u b : ℕ) :
    SupportWeightOffset
      (Finsupp.weight (fun o : Option (Fin K) => o.elim 0 (weight u b)))
      (b • Finsupp.applyAddHom none) (Q.weightedTotalDegree (jetWeight u b))
      (universalTaylorResidual K ξ Q) := by
  apply supportWeightOffset_aeval
  intro i
  cases i with
  | none =>
    apply SupportWeightOffset.add
    · exact SupportWeightOffset.C ξ
    · apply SupportWeightOffset.monomial
      simp [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
  | some j =>
    simpa only [jetWeight, jetDegreeWeight, indexWeight, Option.elim_some,
      mul_one] using jet_supportOffset (F := F) K j.val u b

/-- The coefficient of displacement order h spends at most b*h extra grade. -/
theorem weight_le_of_mem_residual_coeff (K : ℕ) (ξ : F)
    (Q : DifferentialPolynomial F r) (u b h : ℕ) (m : Fin K →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin K)
      (universalTaylorResidual K ξ Q)).coeff h).support) :
    Finsupp.weight (weight u b) m ≤ b * h + Q.weightedTotalDegree (jetWeight u b) := by
  have hbound := residual_supportOffset K ξ Q u b (m.optionElim h)
    ((mem_support_coeff_optionEquivLeft F).mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index] at hbound
  · simpa [Finsupp.weight_apply] using hbound
  · intro i
    simp
  · intro i c d
    exact add_smul c d _

/-- Below the last-jet weight there is no top separant at all. This explains
why truncating the loss at zero introduces no spurious regular solutions. -/
theorem separant_eq_zero_of_grade_lt (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J) (hlt : J < u + b * r) :
    separant Q (Fin.last r) = 0 := by
  ext m
  have hz : Q.coeff (m + Finsupp.single (some (Fin.last r)) 1) = 0 := by
    by_contra hn
    have h := (le_weightedTotalDegree (jetWeight u b) (mem_support_iff.mpr hn)).trans hJ
    rw [map_add, Finsupp.weight_single, one_smul] at h
    have he : jetWeight u b (some (Fin.last r)) = u + b * r := by
      simp [jetWeight, jetDegreeWeight, indexWeight]
    rw [he] at h
    omega
  simp [separant, coeff_pderiv, hz]

theorem sep (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J) :
    (initialJetSeparant ξ Q).weightedTotalDegree (weight u b) ≤ loss r u b J := by
  apply (initial ξ (separant Q (Fin.last r)) u b).trans
  apply (weightedTotalDegree_pderiv_le_sub (jetWeight u b) (some (Fin.last r)) Q).trans
  have he : jetWeight u b (some (Fin.last r)) = u + b * r := by
    simp [jetWeight, jetDegreeWeight, indexWeight]
  rw [he]
  exact Nat.sub_le_sub_right hJ _

private theorem residual (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (l : ℕ) (hl : r < l) (m : Fin l →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin l)
      (universalTaylorResidual l ξ Q)).coeff (l - r)).support) :
    Finsupp.weight (weight u b) m ≤ loss r u b J + (u + b * l) := by
  have hh := (weight_le_of_mem_residual_coeff l ξ Q u b (l - r) m hm).trans
    (Nat.add_le_add_left hJ _)
  have hδ : J ≤ loss r u b J + (u + b * r) := by unfold loss; omega
  have hx : b * l = b * r + b * (l - r) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hl.le]
  rw [hx]
  omega

/-- Clearing the l-th Taylor coefficient uses precisely the usual denominator exponent. -/
theorem numerator (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J) (l : ℕ) :
    (rationalTaylorNumerator ξ Q l).weightedTotalDegree (weight u b) ≤
      (2 * (l - r) - 1) * loss r u b J + (u + b * l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rw [rationalTaylorNumerator]
    split_ifs with hl
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      apply X_mem_restrictWeightedDegree
      exact Nat.le_add_left _ _
    · have hden : ∀ m ∈ ((optionEquivLeft F (Fin l)
          (universalTaylorResidual l ξ Q)).coeff (l - r)).support,
          Finsupp.weight (fun i : Fin l => 2 * (i.val - r) - 1) m ≤ 2 * (l - r) - 2 := by
        intro m hm
        exact denominator_weight_le_of_mem_universalTaylorResidual_coeff
          (by omega : l ≤ r + (l - r)) ξ Q m hm
      have he := weightedTotalDegree_clearedSubstitution_le_of_coeff C
        (initialJetSeparant ξ Q) (fun i : Fin l => rationalTaylorNumerator ξ Q i.val)
        (fun i => 2 * (i.val - r) - 1) (weight u b) (weight u b)
        (2 * (l - r) - 2) (loss r u b J) (loss r u b J + (u + b * l))
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l ξ Q)).coeff (l - r))
        (sep ξ Q hJ) (fun i => ih i.val i.isLt) hden (by
          intro m hm
          rw [weightedTotalDegree_C, zero_add]
          exact residual ξ Q hJ l (by omega) m hm)
      refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      rw [← map_neg, weightedTotalDegree_C, zero_add]
      have hstep : 2 * (l - r) - 1 = 2 * (l - r) - 2 + 1 := by omega
      rw [hstep, Nat.add_mul (2 * (l - r) - 2) 1, Nat.one_mul, Nat.add_assoc]
      exact he

theorem common (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hcost : u ≤ b + loss r u b J) {l : ℕ} (j : Fin l) :
    (commonTaylorNumerator ξ Q (2 * l - 1) j.val).weightedTotalDegree (weight u b) ≤
      l * cost r u b J := by
  unfold commonTaylorNumerator
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add (numerator ξ Q hJ _)
    ((weightedTotalDegree_pow_le _ _ _).trans
      (Nat.mul_le_mul_left _ (sep ξ Q hJ)))).trans ?_
  let δ := loss r u b J
  have he : (2 * (j.val - r) - 1) + (2 * l - 1 - (2 * (j.val - r) - 1)) = 2 * l - 1 :=
    Nat.add_sub_of_le (by omega)
  have hbound : u ≤ b + δ := hcost
  rw [Nat.add_right_comm, ← Nat.add_mul, he]
  have hb : b * j.val + b ≤ l * b := by
    rw [mul_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  have hδ : (2 * l - 1) * δ + δ = l * (2 * δ) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show 2 * l - 1 + 1 = 2 * l by omega]
    ring
  apply le_trans _ (Nat.mul_le_mul_left l (le_max_right u (b + 2 * δ)))
  rw [Nat.mul_add]
  change (2 * l - 1) * δ + (u + b * j.val) ≤ _
  omega

/-- The pullback of a pinned affine evaluation condition. -/
theorem cut_degree (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hcost : u ≤ b + loss r u b J) {l : ℕ} (a : Fin l → F) (c : F)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight u b i) :
    (aeval f (PinnedJetCuts.cut ξ Q l a c)).totalDegree ≤ l * cost r u b J := by
  unfold PinnedJetCuts.cut
  rw [map_add, map_sum]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j _
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (pull _ f hf _).trans (common ξ Q hJ hcost j)
  · rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (pull _ f hf _).trans
    refine (weightedTotalDegree_pow_le _ _ _).trans ?_
    refine (Nat.mul_le_mul (Nat.sub_le (2 * l) 1) (sep ξ Q hJ)).trans ?_
    rw [Nat.mul_comm 2 l, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (le_max_right _ _))

/-- Each lifted jet represents a solution of the same equation. Two distinct
images ensure fewer than k sites are shared, even when the lift has nontrivial fibres.
The set of pinned sites is chosen using just these solutions. -/
theorem local_tests (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hcost : u ≤ b + loss r u b J)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight u b i)
    (π : (τ → F) → Fin (r + 1) → F)
    (hπ : ∀ x (P : MvPolynomial (Fin (r + 1)) F), aeval x (aeval f P) = aeval (π x) P)
    (dom : Fin n ↪ F) (y : Fin n → F) (hoff : ∀ i, dom i ≠ ξ)
    (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (p : (τ → F) → Polynomial F) (T : Finset (τ → F))
    (hT : ∀ x ∈ T, polynomialJet (d := r) ξ (p x) = π x ∧ (p x).degree < k ∧
      differentialSpecialization Q (p x) = 0 ∧
      jetEvaluation (separant Q (Fin.last r)) ξ (π x) ≠ 0)
    (htwo : ∃ x ∈ T, ∃ z ∈ T, π x ≠ π z) :
    LocalIncidence.LocalCuts (fun x i => (p x).eval (dom i) = y i)
      A (rate n A k (cost r u b J)) T := by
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
  let s := pins.image dom
  have hs : s.card = pins.card := card_image_of_injective pins dom.injective
  have hout : ξ ∉ s := by
    rintro h
    obtain ⟨i, _, he⟩ := mem_image.mp h
    exact hoff i he
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let vals : s → F := fun z => y (Function.invFun dom z.val)
  have hval (x) (hx : x ∈ T) (z : s) : (p x).eval z.val = vals z := by
    obtain ⟨i, hi, he⟩ := mem_image.mp z.property
    unfold vals
    rw [← he, Function.leftInverse_invFun dom.injective i]
    exact hpin x hx i hi
  choose w c happ using fun i => PinnedTaylor.eval_affine k hout (dom i) vals
  refine ⟨pins, (k - s.card) * cost r u b J, fun i =>
    aeval f (PinnedJetCuts.cut ξ Q (k - s.card) (w i) (c i - y i)),
    hu.trans_le hkA, ?_, ?_⟩
  · rw [hs, Fintype.card_fin]
    exact short_price hu hkA hAn
  intro i hi
  refine ⟨cut_degree ξ Q hJ hcost _ _ f hf, ?_, ?_⟩
  · by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  intro x hx
  obtain ⟨hjet, hdeg, hsol, hsep⟩ := hT x hx
  have hsep' : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ (p x)) ≠ 0 :=
    hjet.symm ▸ hsep
  have he := PinnedJetCuts.eval_cut ξ Q (p x) hsol hsep' hbin
    (Nat.sub_le k s.card) (w i) (c i - y i)
  rw [hjet] at he
  change (p x).eval (dom i) = y i ↔ _
  rw [hπ, he, happ i (p x) hdeg (hval x hx), ← add_sub_assoc, sub_eq_zero]

#print axioms jet_supportOffset
#print axioms residual_supportOffset
#print axioms weight_le_of_mem_residual_coeff
#print axioms separant_eq_zero_of_grade_lt
#print axioms sep
#print axioms numerator
#print axioms common
#print axioms cut_degree
#print axioms local_tests
end
end ProximityGap.AffineGradeTaylor
