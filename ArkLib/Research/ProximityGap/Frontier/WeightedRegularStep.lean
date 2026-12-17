/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedResultantList

/-! # A weighted regular charge in resultant list counting

Adapted from `AllOrderResultantLists.step_with` and its irreducible-factor proof,
by the Proximity Prize Contributors. Regular factors pay their actual weighted
degree; singular factors retain the original jet-degree resultant charge.
The regular hypothesis receives divisibility into the original equation, allowing
additional support or derivative-index caps to be transported by the caller.
-/
set_option autoImplicit false
namespace ProximityGap.WeightedRegularStep
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open MvPolynomial Finset AllOrderResultantLists
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F] {r : ℕ}

/-- A weighted regular estimate only for divisors of the original equation.
Weights may vanish, and the weighted cap `J` need not be positive. -/
def DivisorRegularBound {n : ℕ} (Q : DifferentialPolynomial F (r + 1))
    (w : JetVariable (r + 1) → ℕ) (A k ν J : ℕ)
    (domain : Fin n ↪ F) (received : Fin n → F) (H : ℚ) : Prop :=
  ∀ g : DifferentialPolynomial F (r + 1), g ∣ Q → jetTotalDegree g ≤ ν →
    weightedTotalDegree w g ≤ J → 0 < jetDegree g (Fin.last (r + 1)) →
    ∀ T : Finset (Polynomial F),
      (∀ P ∈ T, differentialSpecialization (separant g (Fin.last (r + 1))) P ≠ 0) →
      (∀ P ∈ T, P ∈ directJetAgreementSolutions g domain received k A) →
        (T.card : ℚ) ≤ (↑(weightedTotalDegree w g) : ℚ) * H

/-- An irreducible equation pays one regular charge at its full order.
Its singular solutions keep the original, unweighted resultant charge. -/
private theorem irreducible_step_with {n A c ν J : ℕ}
    {original : DifferentialPolynomial F (r + 1)} (Q : DifferentialPolynomial F (r + 1))
    (hQ : Irreducible Q) (hgQ : Q ∣ original) (w : JetVariable (r + 1) → ℕ)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν)
    (hweight : weightedTotalDegree w Q ≤ J) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (k : ℕ) (domain : Fin n ↪ F) (received : Fin n → F)
    (hchar : ringChar F = 0 ∨ 2 * c * ν < ringChar F)
    {H : ℚ} (hH : 0 ≤ H) (high : DivisorRegularBound original w A k ν J domain received H)
    {L : ℚ} (hL : 0 ≤ L) (low : LowerBound r A k (2 * c * ν) domain received L)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (↑(weightedTotalDegree w Q) : ℚ) * H +
      (jetTotalDegree Q : ℚ) * (2 * c : ℕ) * L := by
  classical
  have hRν : ν ≤ 2 * c * ν := by nlinarith
  have hR : jetTotalDegree Q ≤ 2 * c * ν := hdegree.trans hRν
  by_cases ht : jetDegree Q (Fin.last (r + 1)) = 0
  · let q := (JetSeparantElimination.presentation r Q).coeff 0
    have he : JetSeparantElimination.presentation r Q = Polynomial.C q := by
      apply Polynomial.eq_C_of_natDegree_eq_zero
      rwa [JetSeparantElimination.presentation_degree]
    have hq : q ≠ 0 := by
      intro hz
      have hz' : JetSeparantElimination.presentation r Q = 0 := by rw [he,hz]; simp
      exact hQ.ne_zero ((JetSeparantElimination.presentation r).injective (by simpa using hz'))
    have hqd : jetTotalDegree q ≤ jetTotalDegree Q := by
      simpa only [Nat.sub_zero] using JetSeparantElimination.coefficient_degree Q 0
    have hqs (P : Polynomial F) (hP : differentialSpecialization Q P = 0) :
        differentialSpecialization q P = 0 := by
      have hh := JetSeparantElimination.presentation_eval Q P
      rw [he, Polynomial.map_C, Polynomial.eval_C, hP] at hh
      exact hh
    have hb := low q hq (hqd.trans hR) S (fun P hP => ⟨hqs P (hS P hP).1, (hS P hP).2⟩)
    apply hb.trans
    have hqd' : (jetTotalDegree q : ℚ) ≤ jetTotalDegree Q := by exact_mod_cast hqd
    have hmul : (1 : ℚ) ≤ (2 * c : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * c)
    apply (mul_le_mul_of_nonneg_right hqd' hL).trans
    calc
      (jetTotalDegree Q : ℚ) * L ≤
          (jetTotalDegree Q : ℚ) * ((2 * c : ℕ) * L) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL hmul) (Nat.cast_nonneg _)
      _ ≤ (↑(weightedTotalDegree w Q) : ℚ) * H +
          (jetTotalDegree Q : ℚ) * (2 * c : ℕ) * L := by
        rw [mul_assoc]
        exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hH)
  · have hpos : 0 < jetDegree Q (Fin.last (r + 1)) := Nat.pos_of_ne_zero ht
    have hcast : (jetDegree Q (Fin.last (r + 1)) : F) ≠ 0 :=
      (jetDegreeCastsNeZero_of_jetTotalDegree_charGuard hR hchar) _ _ hpos le_rfl
    let regular := S.filter fun P =>
      differentialSpecialization (separant Q (Fin.last (r + 1))) P ≠ 0
    let singular := S.filter fun P =>
      ¬differentialSpecialization (separant Q (Fin.last (r + 1))) P ≠ 0
    have hreg' := high Q hgQ hdegree hweight hpos regular
      (fun P hP => (Finset.mem_filter.mp hP).2)
      (fun P hP => hS P (Finset.mem_filter.mp hP).1)
    have hrdeg := JetSeparantElimination.lower_degree_coarse Q htop le_rfl
    have hrbound : jetTotalDegree (JetSeparantElimination.lower Q) ≤ 2 * c * ν :=
      hrdeg.trans (Nat.mul_le_mul_left _ hdegree)
    have hsing := low (JetSeparantElimination.lower Q)
      (JetSeparantElimination.lower_ne_zero_of_degree hQ hcast) hrbound singular (by
        intro P hP
        have hm := Finset.mem_filter.mp hP
        exact ⟨JetSeparantElimination.singular_solution Q hpos P (hS P hm.1).1
          (not_ne_iff.mp hm.2), (hS P hm.1).2⟩)
    have hsing' : (singular.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * ((2 * c : ℕ) * L) := by
      apply hsing.trans
      have hrdeg' : (jetTotalDegree (JetSeparantElimination.lower Q) : ℚ) ≤
          (2 * c : ℕ) * (jetTotalDegree Q : ℚ) := by exact_mod_cast hrdeg
      calc
        _ ≤ ((2 * c : ℕ) * (jetTotalDegree Q : ℚ)) * _ := mul_le_mul_of_nonneg_right hrdeg' hL
        _ = _ := by ring
    have hsplit : regular.card + singular.card = S.card := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun P => differentialSpecialization (separant Q (Fin.last (r + 1))) P ≠ 0)
    rw [← hsplit, Nat.cast_add, mul_assoc]
    exact add_le_add hreg' hsing'

/-- Every vanishing specialization vanishes on an irreducible factor.
The argument is the arbitrary-order version of `HalfListKernelFloors`. -/
private theorem factor_solution {Q : DifferentialPolynomial F (r + 1)} (hQ : Q ≠ 0)
    {P : Polynomial F} (hP : differentialSpecialization Q P = 0) :
    ∃ g ∈ UniqueFactorizationMonoid.factors Q, differentialSpecialization g P = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ
  have h1 : differentialSpecializationHom P ((UniqueFactorizationMonoid.factors Q).prod *
      (u : DifferentialPolynomial F (r + 1))) = 0 := by
    rw [hu]
    exact hP
  rw [map_mul, map_multiset_prod] at h1
  have hu' : differentialSpecializationHom P (u : DifferentialPolynomial F (r + 1)) ≠ 0 :=
    (u.isUnit.map (differentialSpecializationHom P)).ne_zero
  have h2 := (mul_eq_zero.mp h1).resolve_right hu'
  rw [Multiset.prod_eq_zero_iff] at h2
  obtain ⟨g,hg,hg0⟩ := Multiset.mem_map.mp h2
  exact ⟨g,hg,hg0⟩

/-- Weighted regular counting with the original singular and lower-order prices.
The two factor sums are controlled separately, so zero weights are allowed and
no weighted-degree estimate is imposed on the lower-order resultant. -/
theorem step_with {n A c ν J : ℕ} (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (w : JetVariable (r + 1) → ℕ)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν)
    (hweight : weightedTotalDegree w Q ≤ J) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (k : ℕ) (domain : Fin n ↪ F) (received : Fin n → F)
    (hchar : ringChar F = 0 ∨ 2 * c * ν < ringChar F)
    {H : ℚ} (hH : 0 ≤ H) (high : DivisorRegularBound Q w A k ν J domain received H)
    {L : ℚ} (hL : 0 ≤ L) (low : LowerBound r A k (2 * c * ν) domain received L)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (↑(weightedTotalDegree w Q) : ℚ) * H +
      (jetTotalDegree Q : ℚ) * (2 * c : ℕ) * L := by
  classical
  let fs := UniqueFactorizationMonoid.factors Q
  let T := fs.toFinset
  let grp : DifferentialPolynomial F (r + 1) → Finset (Polynomial F) := fun g =>
    S.filter fun P => differentialSpecialization g P = 0
  have hcover : S ⊆ T.biUnion grp := by
    intro P hP
    obtain ⟨g,hg,hg0⟩ := factor_solution hQ (hS P hP).1
    exact Finset.mem_biUnion.mpr ⟨g,Multiset.mem_toFinset.mpr hg,
      Finset.mem_filter.mpr ⟨hP,hg0⟩⟩
  have hprod : (∏ g ∈ T, g) ∣ Q :=
    fs.toFinset_prod_dvd_prod.trans (UniqueFactorizationMonoid.factors_prod hQ).dvd
  have hweighted : (∑ g ∈ T, weightedTotalDegree w g) ≤ weightedTotalDegree w Q :=
    sum_weightedTotalDegree_le_of_prod_dvd w T id hQ hprod
  have htotal : (∑ g ∈ T, jetTotalDegree g) ≤ jetTotalDegree Q :=
    sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight T id hQ hprod
  have hgroup : ∀ g ∈ T,
      ((grp g).card : ℚ) ≤ (↑(weightedTotalDegree w g) : ℚ) * H +
        (jetTotalDegree g : ℚ) * (2 * c : ℕ) * L := by
    intro g hg
    have hmem : g ∈ fs := Multiset.mem_toFinset.mp hg
    have hgQ : g ∣ Q := UniqueFactorizationMonoid.dvd_of_mem_factors hmem
    have hd : jetTotalDegree g ≤ ν :=
      (weightedTotalDegree_le_of_dvd jetDegreeWeight hgQ hQ).trans hdegree
    have hw : weightedTotalDegree w g ≤ J :=
      (weightedTotalDegree_le_of_dvd w hgQ hQ).trans hweight
    have hc' : jetDegree g (Fin.last (r + 1)) ≤ c := by
      apply le_trans ?_ htop
      have h := weightedTotalDegree_le_of_dvd (Pi.single (some (Fin.last (r + 1))) 1) hgQ hQ
      simpa only [weightedTotalDegree_piSingle, jetDegree] using h
    apply irreducible_step_with g (UniqueFactorizationMonoid.irreducible_of_factor g hmem)
      hgQ w hc hd hw hc' k domain received hchar hH high hL low (grp g)
    intro P hP
    have hm := Finset.mem_filter.mp hP
    exact ⟨hm.2,(hS P hm.1).2⟩
  calc
    (S.card : ℚ) ≤ ((T.biUnion grp).card : ℕ) := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ g ∈ T, ((grp g).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ g ∈ T, ((↑(weightedTotalDegree w g) : ℚ) * H +
        (jetTotalDegree g : ℚ) * (2 * c : ℕ) * L) := sum_le_sum hgroup
    _ = (∑ g ∈ T, (↑(weightedTotalDegree w g) : ℚ)) * H +
        (∑ g ∈ T, (jetTotalDegree g : ℚ)) * (2 * c : ℕ) * L := by
      rw [sum_add_distrib, sum_mul, sum_mul, sum_mul]
    _ ≤ (↑(weightedTotalDegree w Q) : ℚ) * H +
        (jetTotalDegree Q : ℚ) * (2 * c : ℕ) * L := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ hH
        exact_mod_cast hweighted
      · apply mul_le_mul_of_nonneg_right _ hL
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast htotal

/- Internal regression checks: the old regular hypothesis recovers the old step,
and identically zero weights with cap zero leave precisely the singular charge. -/
private theorem unweighted_step_check {n A c ν : ℕ}
    (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (k : ℕ) (domain : Fin n ↪ F) (received : Fin n → F)
    (hchar : ringChar F = 0 ∨ 2 * c * ν < ringChar F)
    {H : ℚ} (hH : 0 ≤ H) (high : RegularBound (r + 1) A k ν domain received H)
    {L : ℚ} (hL : 0 ≤ L) (low : LowerBound r A k (2 * c * ν) domain received L)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * (H + (2 * c : ℕ) * L) := by
  have high' : DivisorRegularBound Q jetDegreeWeight A k ν ν domain received H := by
    intro g _ hd _ hp T hs hT
    exact high g hd hp T hs hT
  simpa only [jetTotalDegree, mul_add, mul_assoc] using
    step_with Q hQ jetDegreeWeight hc hdegree hdegree htop k domain received hchar
      hH high' hL low S hS

private theorem zero_weight_step_check {n A c ν : ℕ}
    (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν)
    (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (k : ℕ) (domain : Fin n ↪ F) (received : Fin n → F)
    (hchar : ringChar F = 0 ∨ 2 * c * ν < ringChar F)
    {H : ℚ} (hH : 0 ≤ H) (high : DivisorRegularBound Q (fun _ => 0) A k ν 0 domain received H)
    {L : ℚ} (hL : 0 ≤ L) (low : LowerBound r A k (2 * c * ν) domain received L)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * (2 * c : ℕ) * L := by
  have hw : weightedTotalDegree (fun _ : JetVariable (r + 1) => 0) Q = (0 : ℕ) := by
    simp [weightedTotalDegree, Finsupp.weight_apply]
  simpa only [hw, Nat.cast_zero, zero_mul, zero_add] using
    step_with Q hQ (fun _ => 0) hc hdegree (le_of_eq hw) htop k domain received hchar
      hH high hL low S hS

set_option format.width 1000
#print axioms ProximityGap.WeightedRegularStep.step_with
#print axioms unweighted_step_check
#print axioms zero_weight_step_check
end
end ProximityGap.WeightedRegularStep
