/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original author: Quang Dao
Modifications (c) 2026 Proximity Prize Contributors.
New contributions are released under both MIT and Apache-2.0. See LICENSE-MIT and LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedJetCuts
import ArkLib.Data.Polynomial.Differential.TaylorIndexWeight

/-! # Affine jet weights in the pinned Taylor chart

Give the i-th initial jet weight u + b i. The coefficient-index accounting
of TaylorIndexWeight and the degree accounting of RationalTaylor control
the same monomials, so the two bounds can be added before each division.
This adapts the proof of totalDegree_rationalTaylorNumerator_le to weighted
degrees. All denominators are still powers of the initial separant.
-/
set_option autoImplicit false
namespace ProximityGap.WeightedPinnedTaylor
open MvPolynomial PolynomialDifferential Finset
noncomputable section
variable {F : Type*} [Field F] {r u b ν W : ℕ}

/-- The cost of a coefficient increases linearly with its index. -/
def weight {l : ℕ} (u b : ℕ) (i : Fin l) : ℕ := u + b * i.val

/-- The independent variable has weight zero. -/
def jetWeight {r : ℕ} (u b : ℕ) (i : JetVariable r) : ℕ :=
  u * jetDegreeWeight i + b * indexWeight (r + 1) i

/-- Weighted degree lost to each copy of the separant. -/
def loss (r u b ν W : ℕ) : ℕ := u * ν + b * W - (u + b * r)

/-- Per necessary Taylor coefficient after clearing. -/
def cost (r u b ν W : ℕ) : ℕ := max u (b + 2 * loss r u b ν W)

private theorem weight_affine {σ : Type*} (f g : σ → ℕ) (m : σ →₀ ℕ) :
    Finsupp.weight (fun i => u * f i + b * g i) m =
      u * Finsupp.weight f m + b * Finsupp.weight g m := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem degree (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ) :
    Q.weightedTotalDegree (jetWeight u b) ≤ u * ν + b * W := by
  apply Finset.sup_le
  intro m hm
  unfold jetWeight
  rw [weight_affine]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((le_weightedTotalDegree _ hm).trans hd))
    (Nat.mul_le_mul_left _ ((le_weightedTotalDegree _ hm).trans hw))

theorem initial (ξ : F) (Q : DifferentialPolynomial F r) (u b : ℕ) :
    (initialJetEquation ξ Q).weightedTotalDegree (weight u b) ≤
      Q.weightedTotalDegree (jetWeight u b) := by
  apply weightedTotalDegree_aeval_le_of_le
  rintro (_ | i)
  · exact (weightedTotalDegree_C _ _).le.trans (Nat.zero_le _)
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    exact X_mem_restrictWeightedDegree _ _ _ (by simp [jetWeight, jetDegreeWeight,
      weight, indexWeight])

theorem sep (ξ : F) (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ) :
    (initialJetSeparant ξ Q).weightedTotalDegree (weight u b) ≤ loss r u b ν W := by
  apply (initial ξ (separant Q (Fin.last r)) u b).trans
  apply (weightedTotalDegree_pderiv_le_sub (jetWeight u b) (some (Fin.last r)) Q).trans
  have he : jetWeight u b (some (Fin.last r)) = u + b * r := by
    simp [jetWeight, jetDegreeWeight, indexWeight]
  rw [he]
  exact Nat.sub_le_sub_right (degree Q hd hw u b) _

private theorem residual (ξ : F) (Q : DifferentialPolynomial F r)
    (hd : jetTotalDegree Q ≤ ν) (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W)
    (u b l : ℕ) (hl : r < l) (m : Fin l →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin l)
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

/-- Clearing the l-th Taylor coefficient uses precisely the usual denominator exponent. -/
theorem numerator (ξ : F) (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b l : ℕ) :
    (rationalTaylorNumerator ξ Q l).weightedTotalDegree (weight u b) ≤
      (2 * (l - r) - 1) * loss r u b ν W + (u + b * l) := by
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
        (2 * (l - r) - 2) (loss r u b ν W) (loss r u b ν W + (u + b * l))
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l ξ Q)).coeff (l - r))
        (sep ξ Q hd hw u b) (fun i => ih i.val i.isLt) hden (by
          intro m hm
          rw [weightedTotalDegree_C, zero_add]
          exact residual ξ Q hd hw u b l (by omega) m hm)
      refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      rw [← map_neg, weightedTotalDegree_C, zero_add]
      have hstep : 2 * (l - r) - 1 = 2 * (l - r) - 2 + 1 := by omega
      rw [hstep, Nat.add_mul (2 * (l - r) - 2) 1, Nat.one_mul, Nat.add_assoc]
      exact he

theorem common (ξ : F) (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ)
    (hcost : u ≤ b + loss r u b ν W) {l : ℕ} (j : Fin l) :
    (commonTaylorNumerator ξ Q (2 * l - 1) j.val).weightedTotalDegree (weight u b) ≤
      l * cost r u b ν W := by
  unfold commonTaylorNumerator
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add (numerator ξ Q hd hw u b _)
    ((weightedTotalDegree_pow_le _ _ _).trans
      (Nat.mul_le_mul_left _ (sep ξ Q hd hw u b)))).trans ?_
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

/-- Composition with degree-bounded coordinates converts the weighted estimate
to an ordinary total-degree bound over the same field. -/
theorem pull {σ τ : Type*} (w : σ → ℕ) (f : σ → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ w i) (P : MvPolynomial σ F) :
    (aeval f P).totalDegree ≤ P.weightedTotalDegree w := by
  rw [← weightedTotalDegree_one]
  exact weightedTotalDegree_aeval_le_of_le _ _ _ _ fun i => by
    rw [weightedTotalDegree_one]
    exact hf i

/-- The pullback of a pinned affine evaluation condition. -/
theorem cut_degree (ξ : F) (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W) (u b : ℕ)
    (hcost : u ≤ b + loss r u b ν W) {l : ℕ} (a : Fin l → F) (c : F)
    {τ : Type*} (f : Fin (r + 1) → MvPolynomial τ F)
    (hf : ∀ i, (f i).totalDegree ≤ weight u b i) :
    (aeval f (PinnedJetCuts.cut ξ Q l a c)).totalDegree ≤ l * cost r u b ν W := by
  unfold PinnedJetCuts.cut
  rw [map_add, map_sum]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j _
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (pull _ f hf _).trans (common ξ Q hd hw u b hcost j)
  · rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (pull _ f hf _).trans
    refine (weightedTotalDegree_pow_le _ _ _).trans ?_
    refine (Nat.mul_le_mul (Nat.sub_le (2 * l) 1) (sep ξ Q hd hw u b)).trans ?_
    rw [Nat.mul_comm 2 l, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (le_max_right _ _))

#print axioms cut_degree
#print axioms degree
#print axioms sep
#print axioms numerator
#print axioms common
end
end ProximityGap.WeightedPinnedTaylor
