/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount
import ArkLib.Research.ProximityGap.Frontier.WeightedRegularStep
import ArkLib.Research.ProximityGap.Frontier.PinnedResultantList

/-! # A weighted top-order list bound with recursive singular elimination

The regular estimate uses the affine weights. At the first singular step
we switch to the ordinary degree, then repeat the pinned resultant count.
Only the top equation needs the derivative-index cap.
-/
set_option autoImplicit false
namespace ProximityGap.WeightedPinnedLists
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential AllOrderResultantLists
open MvPolynomial WeightedPinnedTaylor
open RecursiveResultantLists (height)
noncomputable section
variable {F : Type*} [Field F] {r : ℕ}

/-- Full list budget, including all orders of the singular part. -/
def charge (r n A k c ν W u b : ℕ) : ℚ :=
  ((u * ν + b * W : ℕ) : ℚ) * price (r + 1) n A k u b ν W +
    (ν : ℚ) * (2 * c : ℕ) * PinnedResultantLists.price n A k r (2 * c * ν) (2 * c * ν)

/-- Conditions on the affine weights. -/
structure Admissible (r n A k ν W u b : ℕ) : Prop where
  positive : 0 < u
  small : u + b * r ≤ k - 1
  growth : u ≤ b + loss r u b ν W
  fibre : (multiplicity r u b : ℚ) ≤ rate n A k (cost r u b ν W)

/-- Bound every finite collection of solutions, including singular trajectories. -/
theorem degree_card {n A c ν W u b : ℕ}
    (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hc : 0 < c) (hν : 0 < ν) (hdegree : jetTotalDegree Q ≤ ν)
    (hindex : Q.weightedTotalDegree (indexWeight (r + 2)) ≤ W)
    (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (k : ℕ) (hk : 0 < k) (hw : Admissible (r + 1) n A k ν W u b)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (height (r + 1) c ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ charge r n A k c ν W u b := by
  rw [height] at hchar
  have hguard : ringChar F = 0 ∨ k - 1 < ringChar F :=
    hchar.imp_right (fun h => (le_max_left _ _).trans_lt h)
  have hnow := hchar.imp_right (fun h =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h)
  have hnext := hchar.imp_right (fun h =>
    (max_le_max_left (k - 1) (le_max_right _ _)).trans_lt h)
  have high : WeightedRegularStep.DivisorRegularBound Q (jetWeight u b)
      A k ν (u * ν + b * W) domain received (price (r + 1) n A k u b ν W) := by
    intro g hg hd _ _ T hs ht
    have hi := (weightedTotalDegree_le_of_dvd (indexWeight (r + 2)) hg hQ).trans hindex
    refine regular g hd hi hw.positive hw.growth ?_ hw.fibre domain received
      hk hkA hAn ?_ T hs ht
    · intro i
      exact natCast_ne_zero_of_ringChar_eq_zero_or_lt hguard
        (Nat.add_pos_left hw.positive _)
        ((Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.le_of_lt_succ i.isLt)) u).trans hw.small)
    · intro i hdi hik
      have h := natCast_choose_ne_zero_of_ringChar
        (D := k - 1) (s := r + 1) hguard (i - (r + 1)) (by omega)
      simpa only [Nat.sub_add_cancel hdi.le] using h
  have low : LowerBound r A k (2 * c * ν) domain received
      (PinnedResultantLists.price n A k r (2 * c * ν) (2 * c * ν)) := by
    intro q hq hqd T hT
    have hR : 0 < 2 * c * ν := by positivity
    exact PinnedResultantLists.degree_card q hq hR hR hqd ((jetDegree_le_total q _).trans hqd)
      k hk domain received hkA hAn hnext T hT
  have hwt := WeightedPinnedTaylor.degree Q hdegree hindex u b
  refine (WeightedRegularStep.step_with Q hQ (jetWeight u b) hc hdegree hwt htop k
    domain received hnow (price_nonneg ..) high (PinnedResultantLists.price_nonneg ..)
    low S hS).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwt) (price_nonneg ..))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdegree) (Nat.cast_nonneg _))
      (PinnedResultantLists.price_nonneg ..))

open Classical in
/-- A supported received-curve certificate retains its index bound. -/
theorem close_list_le {F : Type} [Field F] {n k A ν c H W u b : ℕ}
    (domain : Fin n ↪ F) (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν (r + 1) H domain
      (fun i => Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last (r + 1))) ≤ c)
    (hind : ∀ m ∈ cert.Q.support, Finsupp.weight (indexWeight (r + 2)) m ≤ W)
    (hw : Admissible (r + 1) n A k ν W u b)
    (hc : 0 < c) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n) (hν : 0 < ν)
    (hchar : ringChar F = 0 ∨ max (k - 1) (height (r + 1) c ν) < ringChar F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ charge r n A k c ν W u b := by
  classical
  let Q : DifferentialPolynomial F (r + 1) :=
    MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id F) 0) cert.Q
  obtain ⟨hQ,hdegree,hsound⟩ := cert.specialization_sound (RingHom.id F) (0:F)
  have htop' : jetDegree Q (Fin.last (r + 1)) ≤ c := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro u hu
    exact htop u (MvPolynomial.support_map_subset _ _ hu)
  have hi : Q.weightedTotalDegree (indexWeight (r + 2)) ≤ W := by
    apply Finset.sup_le
    intro m hm
    exact hind m (MvPolynomial.support_map_subset _ _ hm)
  have hbound (S : Finset (Polynomial F)) (hS : (S : Set (Polynomial F)) ⊆
      closePolynomialSet domain received k A) :
      (S.card : ℚ) ≤ charge r n A k c ν W u b := by
    refine degree_card Q hQ hc hν hdegree hi htop' k hk hw domain received hkA hAn hchar S ?_
    intro P hP
    have hm := hS hP
    refine ⟨?_,hm⟩
    let indices := Finset.univ.filter fun i => P.eval (domain i) = received i
    apply hsound indices P hm.1 hm.2
    intro i hi
    simpa only [RingHom.id_apply, Polynomial.eval₂_C] using (Finset.mem_filter.mp hi).2
  have hfinite : (closePolynomialSet domain received k A).Finite :=
    Set.finite_of_forall_finset_card_le hbound
  exact ⟨hfinite.toFinset, hfinite.coe_toFinset, hbound hfinite.toFinset (by simp)⟩

#print axioms degree_card
#print axioms close_list_le
end
end ProximityGap.WeightedPinnedLists
