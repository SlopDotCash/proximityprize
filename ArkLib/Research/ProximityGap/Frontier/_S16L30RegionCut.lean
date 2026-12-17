/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaTests
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTaylor
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionExponents
import ArkLib.ToMathlib.MvPolynomial.OptionWeightedDegree

/-! # The joint shortened cut lies in the index-capped region

For a second-order equation `Q` over the challenge ring `E[Z]` with challenge height `h`, jet
degree `v` and index (`Y_i` of weight `i`) at most `W`:

* `jointInitialJetEquation_mem_region`: the joint initial equation is supported in
  `region h v (2 * ((W + 1) / 2))`;
* `jointCut_mem_region`: the cleared cut with `l` Taylor coefficients is supported in
  `region (l α) (l β) (l (2g))`, `α = max 1 (2h)`, `β = unitCost v`, `g = max 1 (W - 1)`.

The index bound adapts `WeightedPinnedTaylor.numerator` to the numerators over the coefficient
algebra (`rationalTaylorNumeratorOver`); the challenge and jet degree bounds are lane 27's
`jointCut_mem`. No threshold is claimed.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset
open ProximityGap.WeightedPinnedTaylor (weight jetWeight loss cost)

noncomputable section

section Over

variable (F : Type*) {A : Type*} [Field F] [CommRing A] [Algebra F A] {r ν W : ℕ}

private theorem weight_affine {σ : Type*} (u b : ℕ) (f g : σ → ℕ) (m : σ →₀ ℕ) :
    Finsupp.weight (fun i => u * f i + b * g i) m =
      u * Finsupp.weight f m + b * Finsupp.weight g m := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem degreeOver (Q : DifferentialPolynomial A r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ) :
    Q.weightedTotalDegree (jetWeight u b) ≤ u * ν + b * W := by
  apply Finset.sup_le
  intro m hm
  unfold jetWeight
  rw [weight_affine]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((le_weightedTotalDegree _ hm).trans hd))
    (Nat.mul_le_mul_left _ ((le_weightedTotalDegree _ hm).trans hw))

theorem initialOver (ξ : A) (Q : DifferentialPolynomial A r) (u b : ℕ) :
    (initialJetEquation ξ Q).weightedTotalDegree (weight u b) ≤
      Q.weightedTotalDegree (jetWeight u b) := by
  apply weightedTotalDegree_aeval_le_of_le
  rintro (_ | i)
  · exact (weightedTotalDegree_C _ _).le.trans (Nat.zero_le _)
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    exact X_mem_restrictWeightedDegree _ _ _ (by simp [jetWeight, jetDegreeWeight,
      weight, indexWeight])

theorem sepOver (ξ : A) (Q : DifferentialPolynomial A r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ) :
    (initialJetSeparant ξ Q).weightedTotalDegree (weight u b) ≤ loss r u b ν W := by
  apply (initialOver ξ (separant Q (Fin.last r)) u b).trans
  apply (weightedTotalDegree_pderiv_le_sub (jetWeight u b) (some (Fin.last r)) Q).trans
  have he : jetWeight u b (some (Fin.last r)) = u + b * r := by
    simp [jetWeight, jetDegreeWeight, indexWeight]
  rw [he]
  exact Nat.sub_le_sub_right (degreeOver Q hd hw u b) _

private theorem residualOver (ξ : A) (Q : DifferentialPolynomial A r)
    (hd : jetTotalDegree Q ≤ ν) (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W)
    (u b l : ℕ) (hl : r < l) (m : Fin l →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft A (Fin l)
      (universalTaylorResidual l ξ Q)).coeff (l - r)).support) :
    Finsupp.weight (weight u b) m ≤ loss r u b ν W + (u + b * l) := by
  have h₁ := (le_weightedTotalDegree (1 : Fin l → ℕ) hm).trans
    ((weightedTotalDegree_one _).le.trans
      ((totalDegree_universalTaylorResidual_coeff_le l ξ Q (l - r)).trans hd))
  have h₂ := (indexWeight_le_of_mem_universalTaylorResidual_coeff l ξ Q
    (l - r) m hm).trans (Nat.add_le_add_left hw _)
  have he : weight u b = fun i : Fin l => u * (1 : Fin l → ℕ) i + b * i.val := by
    funext i
    simp [weight]
  rw [he, weight_affine]
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)).trans
  have hδ : u * ν + b * W ≤ loss r u b ν W + (u + b * r) := by unfold loss; omega
  have hx : b * l = b * r + b * (l - r) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hl.le]
  rw [Nat.mul_add b (l - r) W, hx]
  omega

/-- The weighted degree of a numerator over the coefficient algebra. -/
theorem numeratorOver (ξ : A) (Q : DifferentialPolynomial A r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b l : ℕ) :
    (rationalTaylorNumeratorOver F ξ Q l).weightedTotalDegree (weight u b) ≤
      (2 * (l - r) - 1) * loss r u b ν W + (u + b * l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rw [rationalTaylorNumeratorOver]
    split_ifs with hl
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      apply X_mem_restrictWeightedDegree
      exact Nat.le_add_left _ _
    · have hden : ∀ m ∈ ((optionEquivLeft A (Fin l)
          (universalTaylorResidual l ξ Q)).coeff (l - r)).support,
          Finsupp.weight (fun i : Fin l => 2 * (i.val - r) - 1) m ≤ 2 * (l - r) - 2 := by
        intro m hm
        exact denominator_weight_le_of_mem_universalTaylorResidual_coeff
          (by omega : l ≤ r + (l - r)) ξ Q m hm
      have he := weightedTotalDegree_clearedSubstitution_le_of_coeff C
        (initialJetSeparant ξ Q) (fun i : Fin l => rationalTaylorNumeratorOver F ξ Q i.val)
        (fun i => 2 * (i.val - r) - 1) (weight u b) (weight u b)
        (2 * (l - r) - 2) (loss r u b ν W) (loss r u b ν W + (u + b * l))
        ((optionEquivLeft A (Fin l) (universalTaylorResidual l ξ Q)).coeff (l - r))
        (sepOver ξ Q hd hw u b) (fun i => ih i.val i.isLt) hden (by
          intro m hm
          rw [weightedTotalDegree_C, zero_add]
          exact residualOver ξ Q hd hw u b l (by omega) m hm)
      refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      rw [← map_neg, weightedTotalDegree_C, zero_add]
      have hstep : 2 * (l - r) - 1 = 2 * (l - r) - 2 + 1 := by omega
      rw [hstep, Nat.add_mul (2 * (l - r) - 2) 1, Nat.one_mul, Nat.add_assoc]
      exact he

theorem commonOver (ξ : A) (Q : DifferentialPolynomial A r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ)
    (hcost : u ≤ b + loss r u b ν W) {l : ℕ} (j : Fin l) :
    (commonTaylorNumeratorOver F ξ Q (2 * l - 1) j.val).weightedTotalDegree (weight u b) ≤
      l * cost r u b ν W := by
  unfold commonTaylorNumeratorOver
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add (numeratorOver F ξ Q hd hw u b _)
    ((weightedTotalDegree_pow_le _ _ _).trans
      (Nat.mul_le_mul_left _ (sepOver ξ Q hd hw u b)))).trans ?_
  let δ := loss r u b ν W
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

end Over

/-! ### Transport to joint coordinates -/

variable {E : Type*} [Field E]

theorem indexWeight_eq_elim (r : ℕ) :
    indexWeight (r + 1) = fun v : Option (Fin (r + 1)) => v.elim 0 (weight (l := r + 1) 0 1) := by
  funext v
  cases v <;> simp [weight, indexWeight]

theorem index_optionEquivRight_symm {r : ℕ} (P : MvPolynomial (Fin (r + 1)) (Polynomial E)) :
    ((optionEquivRight E (Fin (r + 1))).symm P).weightedTotalDegree (indexWeight (r + 1)) =
      P.weightedTotalDegree (weight 0 1) := by
  rw [indexWeight_eq_elim, ← weightedTotalDegree_optionEquivRight, AlgEquiv.apply_symm_apply]

/-- The index weight of a monomial of `Option (Fin 3)`. -/
theorem weight_index_three (m : Option (Fin 3) →₀ ℕ) :
    Finsupp.weight (indexWeight 3) m = m (some 1) + 2 * m (some 2) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option,
    Fin.sum_univ_three]
  simp [indexWeight]
  ring

theorem some_degree_three (m : Option (Fin 3) →₀ ℕ) :
    m.some.degree = m (some 0) + m (some 1) + m (some 2) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp [Finsupp.some_apply]

open ProximityGap.S16L27PinnedMca in
/-- The joint cut lies in the `l`-fold index-capped region. -/
theorem jointCut_mem_region (ξ : E) (Q : DifferentialPolynomial (Polynomial E) 2) {h v W l : ℕ}
    (hl : 0 < l) (hheight : CoeffNatDegreeLE Q h) (hjet : jetTotalDegree Q ≤ v)
    (hw : Q.weightedTotalDegree (indexWeight 3) ≤ W) (a : Fin l → E) (c₀ c₁ : E) :
    jointCut ξ Q l a c₀ c₁ ∈ restrictSupport E
      (region (l * max 1 (2 * h)) (l * PinnedJetCuts.unitCost v) (l * (2 * max 1 (W - 1)))) := by
  classical
  have hbi := jointCut_mem ξ Q hl hheight hjet a c₀ c₁
  -- index bound
  have hcost : cost 2 0 1 v W ≤ 2 * max 1 (W - 1) := by
    unfold cost loss
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.zero_le, max_eq_right]
    omega
  have hN (j : Fin l) : (jointCommonTaylorNumerator ξ Q (2 * l - 1) j).weightedTotalDegree
      (indexWeight 3) ≤ l * cost 2 0 1 v W := by
    rw [jointCommonTaylorNumerator, index_optionEquivRight_symm]
    exact commonOver E (Polynomial.C ξ) Q hjet hw 0 1 (Nat.zero_le _) j
  have hS : (jointInitialJetSeparant ξ Q).weightedTotalDegree (indexWeight 3) ≤
      loss 2 0 1 v W := by
    rw [jointInitialJetSeparant, index_optionEquivRight_symm]
    exact sepOver (Polynomial.C ξ) Q hjet hw 0 1
  have hSpow : (jointInitialJetSeparant ξ Q ^ (2 * l - 1)).weightedTotalDegree
      (indexWeight 3) ≤ l * cost 2 0 1 v W := by
    refine (weightedTotalDegree_pow_le _ _ _).trans ?_
    refine (Nat.mul_le_mul (Nat.sub_le (2 * l) 1) hS).trans ?_
    rw [Nat.mul_comm 2 l, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (le_max_right _ _))
  have hA : (C c₀ + X none * C c₁ : MvPolynomial (Option (Fin 3)) E).weightedTotalDegree
      (indexWeight 3) ≤ 0 := by
    apply Finset.sup_le
    intro m hm
    have hm' := MvPolynomial.support_add hm
    rcases Finset.mem_union.mp hm' with h0 | h1
    · rw [support_C] at h0
      split_ifs at h0 <;> simp_all
    · have := MvPolynomial.support_mul _ _ h1
      rw [support_X, support_C] at this
      split_ifs at this with hc
      · simp at this
      · simp only [Finset.singleton_add_singleton, add_zero, Finset.mem_singleton] at this
        subst this
        simp [Finsupp.weight_apply, Finsupp.sum_single_index, indexWeight]
  let D := l * cost 2 0 1 v W
  let M := restrictSupport E {m : Option (Fin 3) →₀ ℕ | Finsupp.weight (indexWeight 3) m ≤ D}
  have hmem : ∀ p : MvPolynomial (Option (Fin 3)) E, p.weightedTotalDegree (indexWeight 3) ≤ D →
      p ∈ M := fun p hp m hm => (le_weightedTotalDegree _ hm).trans hp
  have hcut : jointCut ξ Q l a c₀ c₁ ∈ M := by
    unfold jointCut
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
    · rw [C_mul']
      exact Submodule.smul_mem _ _ (hmem _ (hN j))
    · apply hmem
      refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      have := Nat.add_le_add hA hSpow
      simpa using this
  intro m hm
  have h1 := (mem_restrictBidegree.mp hbi) m hm
  have h2 : Finsupp.weight (indexWeight 3) m ≤ D := hcut hm
  rw [weight_index_three] at h2
  rw [some_degree_three] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  have : D ≤ l * (2 * max 1 (W - 1)) := Nat.mul_le_mul_left _ hcost
  omega

open ProximityGap.S16L27PinnedMca in
/-- The joint initial equation lies in the region of its own bounds, with the index rounded up
to an even number. -/
theorem jointInitialJetEquation_mem_region (ξ : E) (Q : DifferentialPolynomial (Polynomial E) 2)
    {h v W : ℕ} (hheight : CoeffNatDegreeLE Q h) (hjet : jetTotalDegree Q ≤ v)
    (hw : Q.weightedTotalDegree (indexWeight 3) ≤ W) :
    jointInitialJetEquation ξ Q ∈ restrictSupport E (region h v (2 * ((W + 1) / 2))) := by
  classical
  have hbi := initialJetEquation_mem_restrictBidegree ξ Q h v hheight hjet
  have hidx : (jointInitialJetEquation ξ Q).weightedTotalDegree (indexWeight 3) ≤ W := by
    rw [jointInitialJetEquation, index_optionEquivRight_symm]
    refine (initialOver (Polynomial.C ξ) Q 0 1).trans ?_
    refine (degreeOver Q hjet hw 0 1).trans ?_
    simp
  intro m hm
  have h1 := (mem_restrictBidegree.mp hbi) m hm
  have h2 := (le_weightedTotalDegree _ hm).trans hidx
  rw [weight_index_three] at h2
  rw [some_degree_three] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  omega

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.jointCut_mem_region
#print axioms ProximityGap.S16L30Region.jointInitialJetEquation_mem_region
