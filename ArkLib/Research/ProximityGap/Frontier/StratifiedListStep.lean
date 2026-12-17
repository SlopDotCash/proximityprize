/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StratifiedJetCount
import ArkLib.Research.ProximityGap.Frontier.JetResultantDegree

/-! # An unconditional list step with no top-order resultant

The nonterminal derivatives share the initial hypersurface degree budget.
The remaining solutions satisfy the nonzero final derivative, which has lower
order and total jet degree at most `ν - c` for the actual top degree `c`.
Every lower order repeats the same shared chart argument at the original cap.
No expanded resultant degree enters any singular charge. The order-zero polynomial root argument is reproduced privately from
`RecursiveResultantList`; the imported elimination module supplies only its
coordinate presentation and coefficient-degree lemmas.
-/
set_option autoImplicit false
namespace ProximityGap.StratifiedListStep
open MvPolynomial PolynomialDifferential Finset
open ReedSolomon ReedSolomon.HiddenDerivative WeightedPinnedTaylor
noncomputable section
variable {F : Type*} [Field F] {r k n A ν W u b : ℕ}

/- The following private order-zero presentation is adapted verbatim from
`RecursiveResultantList` (Proximity Prize Contributors, MIT/Apache-2.0).
Keeping the elementary root argument here avoids importing the full production
interpolation cone. It is not a new mathematical result. -/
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
private theorem order_zero_card (Q : DifferentialPolynomial F 0) (hQ : Q ≠ 0)
    (S : Finset (Polynomial F)) (hS : ∀ P ∈ S, differentialSpecialization Q P = 0) :
    S.card ≤ jetTotalDegree Q := by
  apply le_trans _ (jetDegree_le_total Q 0)
  rw [← rootForm_degree]
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (rootForm_ne_zero hQ) Function.injective_id.injOn
  intro P hP
  exact (rootForm_eval Q P).trans (hS P hP)


/-- Sum of all chart dimensions up to the original differential order. -/
def allPrice (R E : ℚ) : ℕ → ℚ
  | 0 => 1
  | d + 1 => StratifiedPolarIncidence.price R E (d + 1) + allPrice R E d

theorem allPrice_nonneg {R E : ℚ} (hR : 0 ≤ R) (hE : 0 ≤ E) (d : ℕ) :
    0 ≤ allPrice R E d := by
  induction d with
  | zero => simp [allPrice]
  | succ d ih => exact add_nonneg (StratifiedPolarIncidence.price_nonneg hR hE _) ih

/-- Expanded lower-order price used by the order-three weighted theorem. -/
theorem allPrice_two (R E : ℚ) :
    allPrice R E 2 = R^2 + (E+1)*R + E^2+E+1 := by
  simp [allPrice, StratifiedPolarIncidence.price]
  ring

/-- Removing the highest jet from the final derivative preserves its solution
identity and loses the actual top degree, rather than expanding a resultant. -/
theorem lower_tail (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hcast : JetDegreeCastsNeZero Q (Fin.last (r + 1))) :
    ∃ q : DifferentialPolynomial F r, q ≠ 0 ∧
      jetTotalDegree q ≤ jetTotalDegree Q - jetDegree Q (Fin.last (r + 1)) ∧
      ∀ P, differentialSpecialization q P =
        differentialSpecialization (derivativeDescent Q (Fin.last (r + 1))) P := by
  let D := derivativeDescent Q (Fin.last (r + 1))
  have hD : D ≠ 0 := derivativeDescent_ne_zero hQ _ hcast
  have htop : jetDegree D (Fin.last (r + 1)) = 0 := jetDegree_derivativeDescent_eq_zero Q _
  let q := (JetSeparantElimination.presentation r D).coeff 0
  have he : JetSeparantElimination.presentation r D = Polynomial.C q := by
    apply Polynomial.eq_C_of_natDegree_eq_zero
    rwa [JetSeparantElimination.presentation_degree]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro hz
    have hz' : JetSeparantElimination.presentation r D = 0 := by rw [he, hz]; simp
    exact hD ((JetSeparantElimination.presentation r).injective (by simpa using hz'))
  · have hh := JetSeparantElimination.coefficient_degree D 0
    exact (by simpa only [Nat.sub_zero] using hh : jetTotalDegree q ≤ jetTotalDegree D).trans
      (jetTotalDegree_jetDerivative_le_sub Q (Fin.last (r + 1)) _)
  · intro P
    have hh := JetSeparantElimination.presentation_eval D P
    rw [he, Polynomial.map_C, Polynomial.eval_C] at hh
    exact hh

/-- At every order, all derivative descents can keep the original degree cap.
This bound has no resultant and needs characteristic only above the degree
cap and the Taylor indices. The cap `ν ≥ 2` supplies the pinned cost guard. -/
theorem unweighted_degree_card {d : ℕ} (Q : DifferentialPolynomial F d) (hQ : Q ≠ 0)
    (hν : 2 ≤ ν) (hd : jetTotalDegree Q ≤ ν)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) ν < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) *
      allPrice (rate n A k (max 1 (2 * (ν - 1)))) (ν - 1 : ℕ) d := by
  classical
  let R := rate n A k (max 1 (2 * (ν - 1)))
  have hR : 1 ≤ R := rate_one_le hk hkA hAn (by omega)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction d generalizing S with
  | zero =>
    simpa only [allPrice, mul_one] using
      (show (S.card : ℚ) ≤ jetTotalDegree Q by
        exact_mod_cast order_zero_card Q hQ S
          (fun P hP => (hS P hP).1))
  | succ d ih =>
    let c := jetDegree Q (Fin.last (d + 1))
    let D := derivativeDescent Q (Fin.last (d + 1))
    have hcast := jetDegreeCastsNeZero_of_jetTotalDegree_charGuard hd
      (hchar.imp_right (fun h => (Nat.le_max_right _ _).trans_lt h)) (Fin.last (d + 1))
    obtain ⟨q, hq, hqd, hqs⟩ := lower_tail Q hQ hcast
    let regular := S.filter fun P => differentialSpecialization D P ≠ 0
    let tail := S.filter fun P => ¬differentialSpecialization D P ≠ 0
    have hb : ∀ i, d + 1 < i → i < k → (i.choose (d + 1) : F) ≠ 0 := by
      intro i hdi hik
      have hg := hchar.imp_right (fun h => (Nat.le_max_left _ _).trans_lt h)
      have hh := natCast_choose_ne_zero_of_ringChar (D := k - 1) (s := d + 1)
        hg (i - (d + 1)) (by omega)
      simpa only [Nat.sub_add_cancel hdi.le] using hh
    have high := StratifiedJetCount.nonterminal (u := 1) (b := 0) Q hd
      (le_refl (Q.weightedTotalDegree (indexWeight (d + 2)))) (by decide)
      (by simp only [loss, one_mul, zero_mul, add_zero]; omega)
      (by intro i; simp [weight])
      (by simpa [WeightedPinnedTaylor.multiplicity, weight, cost, loss, R] using hR)
      dom y hk hkA hAn hb c regular
      (fun P hP => (hS P (mem_filter.mp hP).1).2.1)
      (fun P hP => (hS P (mem_filter.mp hP).1).1)
      (fun P hP => (mem_filter.mp hP).2) (by
        intro P hP
        have hh := (hS P (mem_filter.mp hP).1).2.2
        have heq : {i | P.eval (dom i) = y i} =
            (↑(univ.filter fun i => P.eval (dom i) = y i) : Set (Fin n)) := by ext; simp
        rw [heq, Set.ncard_coe_finset]
        simpa [ReedSolomon.closePolynomialSet, ReedSolomon.polynomialAgreementSet] using hh)
    have hwgt : (WeightedPinnedTaylor.jetWeight 1 0 : JetVariable (d + 1) → ℕ) =
        jetDegreeWeight := by
      funext i
      simp [WeightedPinnedTaylor.jetWeight]
    have high' : (regular.card : ℚ) ≤ (jetTotalDegree Q : ℚ) *
        StratifiedPolarIncidence.price R (ν - 1 : ℕ) (d + 1) := by
      simpa [WeightedPinnedTaylor.multiplicity, weight, hwgt, cost, loss, jetTotalDegree, R] using high
    have low := ih q hq ((hqd.trans (Nat.sub_le _ _)).trans hd) tail (by
      intro P hP
      have hh := mem_filter.mp hP
      exact ⟨(hqs P).trans (not_ne_iff.mp hh.2), (hS P hh.1).2⟩)
    have low' : (tail.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * allPrice R (ν - 1 : ℕ) d :=
      low.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hqd.trans (Nat.sub_le _ _)))
        (allPrice_nonneg hR0 (Nat.cast_nonneg _) d))
    have hs : regular.card + tail.card = S.card := card_filter_add_card_filter_not
      (s := S) (p := fun P => differentialSpecialization D P ≠ 0)
    rw [← hs, Nat.cast_add, allPrice, mul_add]
    exact add_le_add high' low'

/-- The full finite solution list is counted from the equation alone.
All characteristic, binomial, lifting and degree guards are explicit; there is
no unproved geometric or list-count hypothesis. The lower-order bound is
`unweighted_degree_card`, which never expands the degree cap. -/
theorem card_le (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hν : 2 ≤ ν) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 2)) ≤ W)
    (hu : 0 < u) (hcost : u ≤ b + loss (r + 1) u b ν W)
    (hweights : ∀ i : Fin (r + 2), (weight u b i : F) ≠ 0)
    (hM : (WeightedPinnedTaylor.multiplicity (r + 1) u b : ℚ) ≤ rate n A k (cost (r + 1) u b ν W))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hlowchar : ringChar F = 0 ∨ max (k - 1) ν < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      StratifiedPolarIncidence.price (rate n A k (cost (r + 1) u b ν W))
        (loss (r + 1) u b ν W) (r + 1) / WeightedPinnedTaylor.multiplicity (r + 1) u b +
      ((ν - jetDegree Q (Fin.last (r + 1)) : ℕ) : ℚ) *
        allPrice (rate n A k (max 1 (2 * (ν - 1)))) (ν - 1 : ℕ) r := by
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
  obtain ⟨q, hq, hqdegree, hqspec⟩ := lower_tail Q hQ hcast
  have hqd : jetTotalDegree q ≤ ν - c := hqdegree.trans (Nat.sub_le_sub_right hd c)
  have hqs (P : Polynomial F) (hP : differentialSpecialization D P = 0) :
      differentialSpecialization q P = 0 := (hqspec P).trans hP
  let regular := S.filter fun P => differentialSpecialization D P ≠ 0
  let tail := S.filter fun P => ¬differentialSpecialization D P ≠ 0
  have high := StratifiedJetCount.nonterminal Q hd hw hu hcost hweights hM dom y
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
  have low := unweighted_degree_card q hq hν (hqd.trans (Nat.sub_le _ _))
    dom y hk hkA hAn hlowchar tail (by
      intro P hP
      have hh := mem_filter.mp hP
      exact ⟨hqs P (not_ne_iff.mp hh.2), (hS P hh.1).2⟩)
  have low' : (tail.card : ℚ) ≤ ((ν - c : ℕ) : ℚ) *
      allPrice (rate n A k (max 1 (2 * (ν - 1)))) (ν - 1 : ℕ) r := low.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqd)
      (allPrice_nonneg (zero_le_one.trans (rate_one_le hk hkA hAn (by omega)))
        (Nat.cast_nonneg _) r))
  have hsplit : regular.card + tail.card = S.card := card_filter_add_card_filter_not
    (s := S) (p := fun P => differentialSpecialization D P ≠ 0)
  rw [← hsplit, Nat.cast_add]
  exact add_le_add high low'

#print axioms rootForm_ne_zero
#print axioms rootForm_degree
#print axioms rootForm_eval
#print axioms order_zero_card
#print axioms allPrice_nonneg
#print axioms allPrice_two
#print axioms lower_tail
#print axioms unweighted_degree_card
#print axioms card_le
end
end ProximityGap.StratifiedListStep
