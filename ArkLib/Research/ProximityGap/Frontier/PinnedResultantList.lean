/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.RecursiveResultantList
import ArkLib.Research.ProximityGap.Frontier.PinnedJetCount

/-! # Recursive resultant counting with pinned agreements

After each factorization, the regular solutions are counted by tests chosen for
the remaining finite set. The same price applies to every irreducible factor,
including those of successive singular resultants.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedResultantLists
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential AllOrderResultantLists
open PinnedJetCuts
open RecursiveResultantLists (height order_zero_card)
noncomputable section
variable {F : Type*} [Field F]

/-- Cost per actual degree. One may factor again after each elimination. -/
def price (n A k : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | d + 1, c, ν => rate n A k ν ^ (d + 1) +
      (2 * c : ℕ) * price n A k d (2 * c * ν) (2 * c * ν)

theorem price_nonneg (n A k d c ν : ℕ) : 0 ≤ price n A k d c ν := by
  induction d generalizing c ν with
  | zero => simp [price]
  | succ d ih =>
    rw [price, rate]
    have hl := ih (2 * c * ν) (2 * c * ν)
    positivity

/-- The recursive inequality retains the actual degree on the right. This permits
summing the charges for all irreducible factors of each successive resultant. -/
theorem degree_card {n A d c ν : ℕ} (Q : DifferentialPolynomial F d) (hQ : Q ≠ 0)
    (hc : 0 < c) (hν : 0 < ν) (hdegree : jetTotalDegree Q ≤ ν)
    (htop : jetDegree Q (Fin.last d) ≤ c)
    (k : ℕ) (hk : 0 < k)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (height d c ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * price n A k d c ν := by
  induction d generalizing c ν S with
  | zero =>
    rw [price, mul_one]
    exact_mod_cast order_zero_card Q hQ S (fun P hP => (hS P hP).1)
  | succ d ih =>
    rw [price]
    rw [height] at hchar
    have hnow := hchar.imp_right (fun h =>
      (max_le_max_left (k - 1) (le_max_left _ _)).trans_lt h)
    have hnext := hchar.imp_right (fun h =>
      (max_le_max_left (k - 1) (le_max_right _ _)).trans_lt h)
    have high : RegularBound (d + 1) A k ν domain received (rate n A k ν ^ (d + 1)) := by
      intro g hg _ T hs ht
      refine regular g hg domain received hk hkA hAn ?_ T hs ht
      intro i hdi hik
      have hguard : ringChar F = 0 ∨ k - 1 < ringChar F :=
        hnow.imp_right (fun h => (Nat.le_max_left _ _).trans_lt h)
      have h := natCast_choose_ne_zero_of_ringChar
        (D := k - 1) (s := d + 1) hguard (i - (d + 1)) (by omega)
      simpa only [Nat.sub_add_cancel hdi.le] using h
    have hpos := pow_nonneg (zero_le_one.trans (rate_one_le hk hkA hAn ν)) (d + 1)
    refine step_with Q hQ hc hdegree htop k domain received
      (hnow.imp_right (fun h => (Nat.le_max_right _ _).trans_lt h))
      hpos high (price_nonneg ..) ?_ S hS
    intro q hq hqd T hT
    have hR : 0 < 2 * c * ν := by positivity
    exact ih q hq hR hR hqd ((jetDegree_le_total q _).trans hqd) hnext T hT

variable {r : ℕ}
open Classical in
/-- A supported received-curve certificate now yields the recursive list charge. -/
theorem close_list_le {F : Type} [Field F] {n k A ν c H : ℕ}
    (domain : Fin n ↪ F) (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν (r + 1) H domain
      (fun i => Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last (r + 1))) ≤ c)
    (hc : 0 < c) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n) (hν : 0 < ν)
    (hchar : ringChar F = 0 ∨ max (k - 1) (height (r + 1) c ν) < ringChar F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ (ν : ℚ) * price n A k (r + 1) c ν := by
  classical
  let Q : DifferentialPolynomial F (r + 1) :=
    MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id F) 0) cert.Q
  obtain ⟨hQ,hdegree,hsound⟩ := cert.specialization_sound (RingHom.id F) (0:F)
  have htop' : jetDegree Q (Fin.last (r + 1)) ≤ c := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro u hu
    exact htop u (MvPolynomial.support_map_subset _ _ hu)
  have hbound (S : Finset (Polynomial F)) (hS : (S : Set (Polynomial F)) ⊆
      closePolynomialSet domain received k A) :
      (S.card : ℚ) ≤ (ν : ℚ) * price n A k (r + 1) c ν := by
    have hd : (jetTotalDegree Q : ℚ) ≤ ν := by exact_mod_cast hdegree
    refine (degree_card Q hQ hc hν hdegree htop' k hk domain received
      hkA hAn hchar S ?_).trans (mul_le_mul_of_nonneg_right hd (price_nonneg ..))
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

#print axioms price_nonneg
#print axioms degree_card
#print axioms close_list_le
end
end ProximityGap.PinnedResultantLists
