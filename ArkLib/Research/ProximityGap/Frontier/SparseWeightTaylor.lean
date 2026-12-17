/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTests
import ArkLib.Research.ProximityGap.Frontier.JointJetResultantDegree

/-! # Taylor cuts for weights with bounded increments

Adapted from `AffineGradeTaylor` and `WeightedPinnedTaylor` (Proximity Prize
Contributors), with support-offset infrastructure by Quang Dao. The initial
weights need not be affine. Above the differential order they continue with
slope b; all forward increments are at most b per index.
-/
set_option autoImplicit false
namespace ProximityGap.SparseWeightTaylor
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor
noncomputable section
variable {F : Type*} [Field F] {r b J k n A : ℕ}

/-- Restriction of a sequence to a finite jet tuple. -/
def weight (w : ℕ → ℕ) {l : ℕ} (i : Fin l) : ℕ := w i

abbrev jetWeight {d : ℕ} (w : ℕ → ℕ) : JetVariable d → ℕ :=
  JointJetResultantDegree.jetWeight w

/-- Bounded forward increments and an affine continuation above order r. -/
structure Transport (w : ℕ → ℕ) (r b : ℕ) : Prop where
  step : ∀ i j, i ≤ j → w j ≤ w i + b * (j - i)
  tail : ∀ l, r < l → w l = w r + b * (l - r)

/-- Affine weights are a special case; no separate degree caps are needed. -/
theorem Transport.affine (r u b : ℕ) : Transport (fun i => u + b * i) r b := by
  constructor
  · intro i j hij
    have h : j = i + (j - i) := by omega
    rw [h, Nat.mul_add]
    simp [Nat.add_assoc]
  · intro l hl
    have h : l = r + (l - r) := by omega
    rw [h, Nat.mul_add]
    simp [Nat.add_assoc]

/-- Constant positive-slot weights, then an affine continuation. This can use
an independent cap on the total number of positive-slot factors. -/
def plateau (r u b i : ℕ) : ℕ := u + b * (min i 1 + (i - r))

theorem Transport.plateau {r : ℕ} (hr : 1 ≤ r) (u b : ℕ) :
    Transport (SparseWeightTaylor.plateau r u b) r b := by
  constructor
  · intro i j hij
    have h : min j 1 + (j - r) ≤ min i 1 + (i - r) + (j - i) := by omega
    have hh := Nat.mul_le_mul_left b h
    simp only [Nat.mul_add] at hh
    unfold SparseWeightTaylor.plateau
    simp only [Nat.mul_add]
    omega
  · intro l hl
    have h : min l 1 + (l - r) = min r 1 + (r - r) + (l - r) := by omega
    simp only [SparseWeightTaylor.plateau, h, Nat.mul_add]
    omega

def loss (r J : ℕ) (w : ℕ → ℕ) : ℕ := J - w r
def cost (r b J : ℕ) (w : ℕ → ℕ) : ℕ := max (w 0) (b + 2 * loss r J w)

variable {w : ℕ → ℕ}

theorem initial (ξ : F) (Q : DifferentialPolynomial F r) :
    (initialJetEquation ξ Q).weightedTotalDegree (weight w) ≤
      Q.weightedTotalDegree (jetWeight w) := by
  apply weightedTotalDegree_aeval_le_of_le
  rintro (_ | i)
  · exact (weightedTotalDegree_C _ _).le.trans (Nat.zero_le _)
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    exact X_mem_restrictWeightedDegree _ _ _ (by rfl)

/-- Each universal jet has affine weight at most b times its displacement
exponent plus the weight of its source jet. -/
theorem jet_supportOffset (K j : ℕ) (ht : Transport w r b) :
    SupportWeightOffset
      (Finsupp.weight (fun o : Option (Fin K) => o.elim 0 (weight w)))
      (b • Finsupp.applyAddHom none) (w j)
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
  simpa [Nat.add_comm] using ht.step j l.val hj

/-- Taylor substitution preserves the true affine grade with an additive
allowance for the displacement degree. -/
theorem residual_supportOffset (K : ℕ) (ξ : F) (Q : DifferentialPolynomial F r)
    (ht : Transport w r b) :
    SupportWeightOffset
      (Finsupp.weight (fun o : Option (Fin K) => o.elim 0 (weight w)))
      (b • Finsupp.applyAddHom none) (Q.weightedTotalDegree (jetWeight w))
      (universalTaylorResidual K ξ Q) := by
  apply supportWeightOffset_aeval
  intro i
  cases i with
  | none =>
    apply SupportWeightOffset.add
    · exact SupportWeightOffset.C ξ
    · apply SupportWeightOffset.monomial
      simp [Finsupp.weight_single, jetWeight, JointJetResultantDegree.jetWeight]
  | some j =>
    exact jet_supportOffset (F := F) K j.val ht

/-- The coefficient of displacement order h spends at most b*h extra grade. -/
theorem weight_le_of_mem_residual_coeff (K : ℕ) (ξ : F)
    (Q : DifferentialPolynomial F r) (ht : Transport w r b) (h : ℕ) (m : Fin K →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin K)
      (universalTaylorResidual K ξ Q)).coeff h).support) :
    Finsupp.weight (weight w) m ≤ b * h + Q.weightedTotalDegree (jetWeight w) := by
  have hbound := residual_supportOffset K ξ Q ht (m.optionElim h)
    ((mem_support_coeff_optionEquivLeft F).mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index] at hbound
  · simpa [Finsupp.weight_apply] using hbound
  · intro i
    simp
  · intro i c d
    exact add_smul c d _

theorem separant_eq_zero_of_grade_lt (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J) (hlt : J < w r) :
    separant Q (Fin.last r) = 0 := by
  ext m
  have hz : Q.coeff (m + Finsupp.single (some (Fin.last r)) 1) = 0 := by
    by_contra hn
    have h := (le_weightedTotalDegree (jetWeight w) (mem_support_iff.mpr hn)).trans hJ
    rw [map_add, Finsupp.weight_single, one_smul] at h
    have he : jetWeight w (some (Fin.last r)) = w r := by
      rfl
    rw [he] at h
    omega
  simp [separant, coeff_pderiv, hz]

theorem sep (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J) :
    (initialJetSeparant ξ Q).weightedTotalDegree (weight w) ≤ loss r J w := by
  apply (initial ξ (separant Q (Fin.last r))).trans
  apply (weightedTotalDegree_pderiv_le_sub (jetWeight w) (some (Fin.last r)) Q).trans
  have he : jetWeight w (some (Fin.last r)) = w r := by
    rfl
  rw [he]
  exact Nat.sub_le_sub_right hJ _

private theorem residual (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (ht : Transport w r b) (l : ℕ) (hl : r < l) (m : Fin l →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin l)
      (universalTaylorResidual l ξ Q)).coeff (l - r)).support) :
    Finsupp.weight (weight w) m ≤ loss r J w + w l := by
  have hh := (weight_le_of_mem_residual_coeff l ξ Q ht (l - r) m hm).trans
    (Nat.add_le_add_left hJ _)
  have hδ : J ≤ loss r J w + w r := by unfold loss; omega
  rw [ht.tail l hl]
  omega

/-- Clearing the l-th Taylor coefficient uses precisely the usual denominator exponent. -/
theorem numerator (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J) (ht : Transport w r b) (l : ℕ) :
    (rationalTaylorNumerator ξ Q l).weightedTotalDegree (weight w) ≤
      (2 * (l - r) - 1) * loss r J w + w l := by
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
        (fun i => 2 * (i.val - r) - 1) (weight w) (weight w)
        (2 * (l - r) - 2) (loss r J w) (loss r J w + w l)
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l ξ Q)).coeff (l - r))
        (sep ξ Q hJ) (fun i => ih i.val i.isLt) hden (by
          intro m hm
          rw [weightedTotalDegree_C, zero_add]
          exact residual ξ Q hJ ht l (by omega) m hm)
      refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      rw [← map_neg, weightedTotalDegree_C, zero_add]
      have hstep : 2 * (l - r) - 1 = 2 * (l - r) - 2 + 1 := by omega
      rw [hstep, Nat.add_mul (2 * (l - r) - 2) 1, Nat.one_mul, Nat.add_assoc]
      exact he

theorem common (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (ht : Transport w r b) (hcost : w 0 ≤ b + loss r J w) {l : ℕ} (j : Fin l) :
    (commonTaylorNumerator ξ Q (2 * l - 1) j.val).weightedTotalDegree (weight w) ≤
      l * cost r b J w := by
  unfold commonTaylorNumerator
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add (numerator ξ Q hJ ht _)
    ((weightedTotalDegree_pow_le _ _ _).trans
      (Nat.mul_le_mul_left _ (sep ξ Q hJ)))).trans ?_
  let δ := loss r J w
  have he : (2 * (j.val - r) - 1) + (2 * l - 1 - (2 * (j.val - r) - 1)) = 2 * l - 1 :=
    Nat.add_sub_of_le (by omega)
  have hbound : w 0 ≤ b + δ := hcost
  rw [Nat.add_right_comm, ← Nat.add_mul, he]
  have hb : b * j.val + b ≤ l * b := by
    rw [mul_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  have hδ : (2 * l - 1) * δ + δ = l * (2 * δ) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show 2 * l - 1 + 1 = 2 * l by omega]
    ring
  apply le_trans _ (Nat.mul_le_mul_left l (le_max_right (w 0) (b + 2 * δ)))
  rw [Nat.mul_add]
  change (2 * l - 1) * δ + w j.val ≤ _
  have hj := ht.step 0 j.val (Nat.zero_le _)
  simp only [Nat.sub_zero] at hj
  omega

/-- The pullback of a pinned affine evaluation condition. -/
theorem cut_degree (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (ht : Transport w r b) (hcost : w 0 ≤ b + loss r J w) {l : ℕ} (a : Fin l → F) (c : F)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight w i) :
    (aeval f (PinnedJetCuts.cut ξ Q l a c)).totalDegree ≤ l * cost r b J w := by
  unfold PinnedJetCuts.cut
  rw [map_add, map_sum]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j _
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (WeightedPinnedTaylor.pull _ f hf _).trans (common ξ Q hJ ht hcost j)
  · rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (WeightedPinnedTaylor.pull _ f hf _).trans
    refine (weightedTotalDegree_pow_le _ _ _).trans ?_
    refine (Nat.mul_le_mul (Nat.sub_le (2 * l) 1) (sep ξ Q hJ)).trans ?_
    rw [Nat.mul_comm 2 l, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (le_max_right _ _))

/-- Each lifted jet represents a solution of the same equation. Two distinct
images ensure fewer than k sites are shared, even when the lift has nontrivial fibres.
The set of pinned sites is chosen using just these solutions. -/
theorem local_tests (ξ : F) (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (ht : Transport w r b) (hcost : w 0 ≤ b + loss r J w)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight w i)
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
      A (rate n A k (cost r b J w)) T := by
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
  choose coeffs c happ using fun i => PinnedTaylor.eval_affine k hout (dom i) vals
  refine ⟨pins, (k - s.card) * cost r b J w, fun i =>
    aeval f (PinnedJetCuts.cut ξ Q (k - s.card) (coeffs i) (c i - y i)),
    hu.trans_le hkA, ?_, ?_⟩
  · rw [hs, Fintype.card_fin]
    exact short_price hu hkA hAn
  intro i hi
  refine ⟨cut_degree ξ Q hJ ht hcost _ _ f hf, ?_, ?_⟩
  · by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  intro x hx
  obtain ⟨hjet, hdeg, hsol, hsep⟩ := hT x hx
  have hsep' : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ (p x)) ≠ 0 :=
    hjet.symm ▸ hsep
  have he := PinnedJetCuts.eval_cut ξ Q (p x) hsol hsep' hbin
    (Nat.sub_le k s.card) (coeffs i) (c i - y i)
  rw [hjet] at he
  change (p x).eval (dom i) = y i ↔ _
  rw [hπ, he, happ i (p x) hdeg (hval x hx), ← add_sub_assoc, sub_eq_zero]

#print axioms Transport.affine
#print axioms Transport.plateau
#print axioms initial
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
end ProximityGap.SparseWeightTaylor
