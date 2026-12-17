/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SparseStratifiedCount
import ArkLib.Research.ProximityGap.Frontier.SupportBudgetDescent
import ArkLib.Research.ProximityGap.Frontier.StratifiedListStep

/-! # Complete list counts from sparse support budgets

Adapted from `StratifiedListStep` (Proximity Prize Contributors). Nonterminal
charts share a single hypersurface budget. The terminal derivative retains
all support weights and pays only for its smaller ordinary degree.
-/
set_option autoImplicit false
namespace ProximityGap.SparseStratifiedList
open MvPolynomial PolynomialDifferential Finset
open ReedSolomon ReedSolomon.HiddenDerivative
open WeightedPinnedTaylor (rate rate_one_le)
open SparseWeightTaylor StratifiedListStep
noncomputable section
variable {F : Type*} [Field F] {r k n A ν J u b : ℕ} {w : ℕ → ℕ}

/-- The actual top exponent removes both ordinary degree and weighted grade. -/
def tailCap (ν J u top c : ℕ) : ℕ := min (ν - c) ((J - c * top) / u)

/-- The full finite solution list is counted from the equation alone.
All characteristic, binomial, lifting and degree guards are explicit; there is
no unproved geometric or list-count hypothesis. The lower-order budget uses both the total-degree and support-grade deductions.
Its Taylor cap is reset to the smaller remaining degree, with a floor of two. -/
theorem card_le (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hν : 2 ≤ ν) (hd : jetTotalDegree Q ≤ ν)
    (hJ : Q.weightedTotalDegree (jetWeight w) ≤ J)
    (hu : 0 < u) (hw : ∀ i, u ≤ w i)
    (htrans : Transport w (r + 1) b) (hcost : w 0 ≤ b + loss (r + 1) J w)
    (hweights : ∀ i : Fin (r + 2), (weight w i : F) ≠ 0)
    (hM : (SparseStratifiedCount.multiplicity (r + 1) w : ℚ) ≤ rate n A k (cost (r + 1) b J w))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hlowchar : ringChar F = 0 ∨ max (k - 1) ν < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight w)) : ℚ) *
      StratifiedPolarIncidence.price (rate n A k (cost (r + 1) b J w))
        (loss (r + 1) J w) (r + 1) / SparseStratifiedCount.multiplicity (r + 1) w +
      (tailCap ν J u (w (r + 1)) (jetDegree Q (Fin.last (r + 1))) : ℚ) *
        allPrice (rate n A k (max 1 (2 * (max 2
          (tailCap ν J u (w (r + 1)) (jetDegree Q (Fin.last (r + 1)))) - 1))))
          (max 2 (tailCap ν J u (w (r + 1)) (jetDegree Q (Fin.last (r + 1)))) - 1 : ℕ) r := by
  classical
  have hcast := jetDegreeCastsNeZero_of_jetTotalDegree_charGuard hd
    (hlowchar.imp_right (fun h => (Nat.le_max_right _ _).trans_lt h)) (Fin.last (r + 1))
  have hbin : ∀ i, r + 1 < i → i < k → (i.choose (r + 1) : F) ≠ 0 := by
    intro i hri hik
    have hg := hlowchar.imp_right (fun h => (Nat.le_max_left _ _).trans_lt h)
    have hh := natCast_choose_ne_zero_of_ringChar (D := k - 1) (s := r + 1)
      hg (i - (r + 1)) (by omega)
    simpa only [Nat.sub_add_cancel hri.le] using hh
  let c := jetDegree Q (Fin.last (r + 1))
  let D := derivativeDescent Q (Fin.last (r + 1))
  obtain ⟨q, hq, hqbudgets, hqspec⟩ := SupportBudgetDescent.lower_tail Q hQ hcast
  have hone {d : ℕ} : (jetWeight (fun _ => 1) : JetVariable d → ℕ) = jetDegreeWeight := by
    funext i
    cases i <;> rfl
  have hqd0 : jetTotalDegree q ≤ ν - c := by
    have hh := hqbudgets (fun _ => 1)
    simp only [hone, Nat.mul_one] at hh
    exact hh.trans (Nat.sub_le_sub_right hd c)
  have hqJ : q.weightedTotalDegree (jetWeight w) ≤ J - c * w (r + 1) :=
    (hqbudgets w).trans (Nat.sub_le_sub_right hJ _)
  let μ := tailCap ν J u (w (r + 1)) c
  let L := max 2 μ
  have hqd : jetTotalDegree q ≤ μ :=
    le_min hqd0 (SupportBudgetDescent.degree_le_div q w hu hw hqJ)
  have hLν : L ≤ ν := by
    apply max_le hν
    exact (min_le_left _ _).trans (Nat.sub_le _ _)
  have hqs (P : Polynomial F) (hP : differentialSpecialization D P = 0) :
      differentialSpecialization q P = 0 := (hqspec P).trans hP
  let regular := S.filter fun P => differentialSpecialization D P ≠ 0
  let tail := S.filter fun P => ¬differentialSpecialization D P ≠ 0
  have high := SparseStratifiedCount.nonterminal Q hJ (fun i => hu.trans_le (hw i)) htrans hcost hweights hM dom y
    hk hkA hAn hbin c regular
    (fun P hP => (hS P (mem_filter.mp hP).1).2.1)
    (fun P hP => (hS P (mem_filter.mp hP).1).1)
    (fun P hP => (mem_filter.mp hP).2) (by
      intro P hP
      have hh := (hS P (mem_filter.mp hP).1).2.2
      have heq : {i | P.eval (dom i) = y i} =
          (↑(univ.filter fun i => P.eval (dom i) = y i) : Set (Fin n)) := by ext; simp
      rw [heq, Set.ncard_coe_finset]
      simpa [ReedSolomon.closePolynomialSet, ReedSolomon.polynomialAgreementSet] using hh)
  have low := unweighted_degree_card q hq (le_max_left 2 μ) (hqd.trans (le_max_right 2 μ))
    dom y hk hkA hAn (hlowchar.imp_right (fun h =>
      (max_le_max_left (k - 1) hLν).trans_lt h)) tail (by
      intro P hP
      have hh := mem_filter.mp hP
      exact ⟨hqs P (not_ne_iff.mp hh.2), (hS P hh.1).2⟩)
  have low' : (tail.card : ℚ) ≤ (μ : ℚ) *
      allPrice (rate n A k (max 1 (2 * (L - 1)))) (L - 1 : ℕ) r := low.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqd)
      (allPrice_nonneg (zero_le_one.trans (rate_one_le hk hkA hAn (by omega)))
        (Nat.cast_nonneg _) r))
  have hsplit : regular.card + tail.card = S.card := card_filter_add_card_filter_not
    (s := S) (p := fun P => differentialSpecialization D P ≠ 0)
  rw [← hsplit, Nat.cast_add]
  exact add_le_add high low'


#print axioms card_le
end
end ProximityGap.SparseStratifiedList
