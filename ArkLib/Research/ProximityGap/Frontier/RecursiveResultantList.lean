/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AllOrderResultantList

/-! # Iterated resultant counting for polynomial solutions

Each elimination can be factored again. A lower-order factor pays its actual
jet degree times the common price at that order. This avoids applying a
quadratic list bound to an entire, possibly reducible, resultant.

The independent coordinate is retained as a polynomial coefficient.
The unknown itself becomes the root variable, as in the challenge-dependent
construction in `PolynomialDifferential.RootPresentation`. -/
set_option autoImplicit false
namespace ProximityGap.RecursiveResultantLists
open PolynomialDifferential MvPolynomial
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F]

private def rootForm (Q : DifferentialPolynomial F 0) : Polynomial (Polynomial F) :=
  Polynomial.map (uniqueAlgEquiv F (Fin 1)).toRingHom
    (optionEquivLeft F (Fin 1) (renameEquiv F (Equiv.swap none (some 0)) Q))

private theorem rootForm_ne_zero {Q : DifferentialPolynomial F 0} (hQ : Q ≠ 0) :
    rootForm Q ≠ 0 := by
  intro hz
  apply hQ
  apply (renameEquiv F (Equiv.swap none (some (0 : Fin 1)))).injective
  apply (optionEquivLeft F (Fin 1)).injective
  apply Polynomial.map_injective (uniqueAlgEquiv F (Fin 1)).toRingHom
    (uniqueAlgEquiv F (Fin 1)).injective
  simpa only [rootForm, map_zero, Polynomial.map_zero] using hz

private theorem rootForm_degree (Q : DifferentialPolynomial F 0) :
    (rootForm Q).natDegree = jetDegree Q 0 := by
  rw [rootForm, Polynomial.natDegree_map_eq_of_injective
    (f := (uniqueAlgEquiv F (Fin 1)).toRingHom) (uniqueAlgEquiv F (Fin 1)).injective,
    natDegree_optionEquivLeft]
  simpa only [jetDegree, renameEquiv_apply, Equiv.swap_apply_right] using
    degreeOf_rename_of_injective (p := Q)
      (Equiv.swap none (some (0 : Fin 1))).injective (some 0)

private theorem rootForm_eval (Q : DifferentialPolynomial F 0) (P : Polynomial F) :
    (rootForm Q).eval P = differentialSpecialization Q P := by
  change _ = differentialSpecializationHom P Q
  induction Q using MvPolynomial.induction_on with
  | C c => simp [rootForm]
  | add Q S hQ hS =>
    simpa only [rootForm, map_add, Polynomial.map_add, Polynomial.eval_add]
      using congrArg₂ (· + ·) hQ hS
  | mul_X Q i hQ =>
    have hX : (rootForm (MvPolynomial.X i)).eval P =
        differentialSpecializationHom P (MvPolynomial.X i) := by
      cases i with
      | none => simp [rootForm]
      | some i =>
        have hi : i = 0 := by omega
        subst i
        simp [rootForm]
    simpa only [rootForm, map_mul, Polynomial.map_mul, Polynomial.eval_mul]
      using congrArg₂ (· * ·) hQ hX

/-- No binomial or characteristic guard is needed at the bottom of the recursion. -/
theorem order_zero_card (Q : DifferentialPolynomial F 0) (hQ : Q ≠ 0)
    (S : Finset (Polynomial F)) (hS : ∀ P ∈ S, differentialSpecialization Q P = 0) :
    S.card ≤ jetTotalDegree Q := by
  apply le_trans _ (jetDegree_le_total Q 0)
  rw [← rootForm_degree]
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (rootForm_ne_zero hQ) Function.injective_id.injOn
  intro P hP
  exact (rootForm_eval Q P).trans (hS P hP)


open ReedSolomon ReedSolomon.HiddenDerivative AllOrderResultantLists

/-- A uniform upper bound on the jet degrees used by all recursive steps. -/
def height : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, c, ν => max (2 * c * ν) (height d (2 * c * ν) (2 * c * ν))

/-- Cost per unit of jet degree. The order-zero equation is counted by its root degree. -/
def price (n A k K : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | d + 1, c, ν =>
    stepPrice d n A k K c ν (price n A k K d (2 * c * ν) (2 * c * ν))

theorem price_nonneg (n A k K d c ν : ℕ) : 0 ≤ price n A k K d c ν := by
  induction d generalizing c ν with
  | zero => simp [price]
  | succ d ih =>
    rw [price, stepPrice]
    have h := dimensionSensitiveIncidenceProduct_nonneg n A k 1 (d + 1)
    have hl := ih (2 * c * ν) (2 * c * ν)
    positivity

/-- The recursive inequality retains the actual degree on the right. This permits
summing the charges for all irreducible factors of each successive resultant. -/
theorem degree_card {n A d c ν : ℕ} (Q : DifferentialPolynomial F d) (hQ : Q ≠ 0)
    (hc : 0 < c) (hν : 0 < ν) (hdegree : jetTotalDegree Q ≤ ν)
    (htop : jetDegree Q (Fin.last d) ≤ c)
    (K k : ℕ) (hK : d < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A)
    (hchar : ringChar F = 0 ∨ max (K - 1) (height d c ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * price n A k K d c ν := by
  induction d generalizing c ν S with
  | zero =>
    rw [price, mul_one]
    exact_mod_cast order_zero_card Q hQ S (fun P hP => (hS P hP).1)
  | succ d ih =>
    rw [price]
    rw [height] at hchar
    have hnow := hchar.imp_right (fun h =>
      (max_le_max_left (K - 1) (le_max_left _ _)).trans_lt h)
    have hnext := hchar.imp_right (fun h =>
      (max_le_max_left (K - 1) (le_max_right _ _)).trans_lt h)
    refine step Q hQ hc hdegree htop K k hK hkK domain received hkA hnow
      (price_nonneg ..) ?_ S hS
    intro q hq hqd T hT
    have hR : 0 < 2 * c * ν := by positivity
    exact ih q hq hR hR hqd ((jetDegree_le_total q _).trans hqd) (by omega) hnext T hT

variable {r : ℕ}
open Classical in
/-- A supported received-curve certificate now yields the recursive list charge. -/
theorem close_list_le {F : Type} [Field F] {n k A ν c H : ℕ}
    (domain : Fin n ↪ F) (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν (r + 1) H domain
      (fun i => Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last (r + 1))) ≤ c)
    (hc : 0 < c) (hk : r + 2 ≤ k) (hkA : k ≤ A) (hν : 0 < ν)
    (hchar : ringChar F = 0 ∨ max (k - 1) (height (r + 1) c ν) < ringChar F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ (ν : ℚ) * price n A k k (r + 1) c ν := by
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
      (S.card : ℚ) ≤ (ν : ℚ) * price n A k k (r + 1) c ν := by
    have hd : (jetTotalDegree Q : ℚ) ≤ ν := by exact_mod_cast hdegree
    refine (degree_card Q hQ hc hν hdegree htop' k k (by omega) le_rfl domain received
      hkA hchar S ?_).trans (mul_le_mul_of_nonneg_right hd (price_nonneg ..))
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

#print axioms order_zero_card
#print axioms degree_card
#print axioms close_list_le
end
end ProximityGap.RecursiveResultantLists
