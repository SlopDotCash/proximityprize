/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointInterpolationRank
import ArkLib.Research.ProximityGap.Frontier.GradedPinnedList

/-! # Consuming the joint-product interpolation count

The regular and singular geometry is entirely `GradedPinnedLists`.
This client supplies its interpolation certificate from the two explicit
source and product-rank sums, with nonrectangular derivative and joint caps.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointProfileList
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open Classical
open ThirdJointGradeCount ThirdJointInterpolationRank
open private weight_affine from ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTaylor
noncomputable section

/-- Explicit production conditions, without a local-rank or kernel assumption. -/
structure Sound (n k A m V c J u b : ℕ) (W K : ℕ → ℕ) : Prop where
  two : 2 ≤ k
  kA : k ≤ A
  An : A ≤ n
  vp : 0 < V
  cp : 0 < c
  antitoneW : Antitone W
  antitoneK : Antitone K
  top : ∀ t ≤ V, W t < 3*(c+1)
  affine : ∀ t ≤ V, u*t+b*W t ≤ J
  surplus : n*profile m V W K < sourceCount (k-1) (m*A) V W K
  admissible : GradedPinnedLists.Admissible 3 n A k J u b

/-- Every center has the fully charged list bound, including singular solutions. -/
theorem Sound.close_list {n k A m V c J u b : ℕ} {W K : ℕ → ℕ}
    (h : Sound n k A m V c J u b W K) {F : Type} [Field F]
    (ch : ringChar F = 0 ∨ max (k-1) (RecursiveResultantLists.height 3 c V) < ringChar F)
    (dom : Fin n ↪ F) (received : Fin n → F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet dom received k A ∧
      (list.card : ℚ) ≤ GradedPinnedLists.charge 2 n A k c V J u b := by
  obtain ⟨cert,hsupp⟩ := certificate_of_counts (A:=A) (k:=k) (ℓ:=0) (V:=V) (m:=m) (D:=k-1) (L:=m*A)
    W K h.antitoneW h.antitoneK dom (fun i => Polynomial.C (received i))
    (by intro i; simp) le_rfl (by have := h.two; omega) h.surplus
  apply GradedPinnedLists.close_list_le dom received cert ?_ ?_ h.admissible
    h.cp (by have := h.two; omega) h.kA h.An h.vp ch
  · intro e he
    have hw := (hsupp e he).1
    have hb := h.top _ (cert.totalJetDegree_le e he)
    have : fullDerivativeJetWeight e = e (some 1)+2*e (some 2)+3*e (some 3) := by
      simp [fullDerivativeJetWeight,jetDerivativeWeight,Finsupp.weight_eq_sum,
        Fintype.sum_option,Fin.sum_univ_succ,Nat.mul_comm,Nat.add_assoc]
    change e (some 3) ≤ c
    omega
  · intro e he
    have hh := h.affine _ (cert.totalJetDegree_le e he)
    have hw := (hsupp e he).1
    unfold WeightedPinnedTaylor.jetWeight
    rw [weight_affine]
    have hi : indexWeight 4 = (jetDerivativeWeight (d:=3)) := by
      funext i; cases i <;> rfl
    rw [hi]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left b hw) _).trans hh

#print axioms Sound.close_list
end
end ProximityGap.ThirdJointProfileList
