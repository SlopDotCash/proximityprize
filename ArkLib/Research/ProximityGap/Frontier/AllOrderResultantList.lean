/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ResultantListCounting

/-! # Resultant list counting at arbitrary derivative order

Generalizes the third-order factorization argument of `ResultantListCounting`.
Includes fourth derivatives and every higher order, with explicit characteristic guards.
An inactive highest jet is removed by taking its constant coefficient.
-/
set_option autoImplicit false
namespace ProximityGap.AllOrderResultantLists
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open MvPolynomial Finset ResultantListCounting
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F] {r : ℕ}

private theorem binomial_guard {K d R : ℕ}
    (hc : ringChar F = 0 ∨ max (K - 1) R < ringChar F) :
    ∀ r, r ≤ d → ∀ i, r < i → i < K → (i.choose r : F) ≠ 0 := by
  intro r _ i hri hi
  have hg : ringChar F = 0 ∨ K - 1 < ringChar F :=
    hc.imp_right (fun h => (Nat.le_max_left _ _).trans_lt h)
  have h := natCast_choose_ne_zero_of_ringChar (D := K - 1) (s := r) hg (i - r) (by omega)
  simpa only [Nat.sub_add_cancel (Nat.le_of_lt hri)] using h

/-- A common price per unit of original jet degree. -/
def unitCharge (r n A k K c ν : ℕ) : ℚ :=
  dimensionSensitiveIncidenceProduct n A k 1 (r + 1) * (1 + 2 * K * (ν - 1) : ℕ) ^ (r + 1) +
  (2 * c : ℕ) * (dimensionSensitiveIncidenceProduct n A k 1 r * (2 * c * ν : ℕ) *
    (1 + 2 * K * (2 * c * ν - 1) : ℕ) ^ r)

private theorem highest_last {Q : DifferentialPolynomial F (r + 1)}
    (h : 0 < jetDegree Q (Fin.last (r + 1))) :
    highestActiveJet Q = some (Fin.last (r + 1)) := by
  have hm : Fin.last (r + 1) ∈ activeJets Q := mem_activeJets.mpr h
  have hn : (activeJets Q).Nonempty := ⟨_,hm⟩
  rw [highestActiveJet_eq_some_max Q hn]
  congr 1
  exact le_antisymm (Fin.le_last _) (Finset.le_max' _ _ hm)


/-- Per-degree price of a step whose lower-order equations cost `L` per jet degree. -/
def stepPrice (r n A k K c ν : ℕ) (L : ℚ) : ℚ :=
  dimensionSensitiveIncidenceProduct n A k 1 (r + 1) *
    (1 + 2 * K * (ν - 1) : ℕ) ^ (r + 1) + (2 * c : ℕ) * L

/-- The smaller equation can have arbitrary factors and may have an inactive top jet. -/
def LowerBound {n : ℕ} (r A k R : ℕ) (domain : Fin n ↪ F) (received : Fin n → F)
    (L : ℚ) : Prop :=
  ∀ q : DifferentialPolynomial F r, q ≠ 0 → jetTotalDegree q ≤ R →
    ∀ T : Finset (Polynomial F),
      (∀ P ∈ T, P ∈ directJetAgreementSolutions q domain received k A) →
        (T.card : ℚ) ≤ (jetTotalDegree q : ℚ) * L

/-- An irreducible equation pays one regular charge at its full order.
Its singular solutions are counted one order lower via the nonzero resultant. -/
private theorem irreducible_step {n A c ν : ℕ} (Q : DifferentialPolynomial F (r + 1))
    (hQ : Irreducible Q)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (K k : ℕ) (hK : r + 1 < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A)
    (hchar : ringChar F = 0 ∨ max (K - 1) (2 * c * ν) < ringChar F)
    {L : ℚ} (hL : 0 ≤ L) (low : LowerBound r A k (2 * c * ν) domain received L)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * stepPrice r n A k K c ν L := by
  classical
  have hRν : ν ≤ 2 * c * ν := by nlinarith
  have hR : jetTotalDegree Q ≤ 2 * c * ν := hdegree.trans hRν
  have hbin := binomial_guard (d := r + 1) hchar
  have hp3 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 (r + 1)
  have hunit0 : 0 ≤ dimensionSensitiveIncidenceProduct n A k 1 (r + 1) *
      (1 + 2 * K * (ν - 1) : ℕ) ^ (r + 1) := by positivity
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
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold stepPrice
    exact (le_mul_of_one_le_left hL hmul).trans (le_add_of_nonneg_left hunit0)
  · have hpos : 0 < jetDegree Q (Fin.last (r + 1)) := Nat.pos_of_ne_zero ht
    have hcast : (jetDegree Q (Fin.last (r + 1)) : F) ≠ 0 :=
      (jetDegreeCastsNeZero_of_jetTotalDegree_charGuard hR
        (hchar.imp_right (fun h => (Nat.le_max_right _ _).trans_lt h))) _ _ hpos le_rfl
    let regular := S.filter fun P =>
      differentialSpecialization (separant Q (Fin.last (r + 1))) P ≠ 0
    let singular := S.filter fun P =>
      ¬differentialSpecialization (separant Q (Fin.last (r + 1))) P ≠ 0
    have hreg := finite_actualStage_regularSolutions_card_le_dimensionSensitive Q (Fin.last (r + 1))
      (highest_last hpos) K k hK hkK domain received hkA hbin regular
      (fun P hP => (Finset.mem_filter.mp hP).2)
      (fun P hP => hS P (Finset.mem_filter.mp hP).1)
    have hreg' : (regular.card : ℚ) ≤ (jetTotalDegree Q : ℚ) *
        (dimensionSensitiveIncidenceProduct n A k 1 (r + 1) *
          (1 + 2 * K * (ν - 1) : ℕ) ^ (r + 1)) := by
      apply hreg.trans
      unfold directJetStageCharge
      simp only [Fin.val_last]
      rw [mul_assoc, mul_left_comm]
      gcongr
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
    rw [← hsplit, Nat.cast_add, stepPrice, mul_add]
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

/-- Lift any lower-order bound to the next order, factoring the equation internally.
The multiplier is the actual jet degree, even for a loose input cap. -/
theorem step {n A c ν : ℕ} (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (K k : ℕ) (hK : r + 1 < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A)
    (hchar : ringChar F = 0 ∨ max (K - 1) (2 * c * ν) < ringChar F)
    {L : ℚ} (hL : 0 ≤ L) (low : LowerBound r A k (2 * c * ν) domain received L)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * stepPrice r n A k K c ν L := by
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
  have htotal : (∑ g ∈ T, jetTotalDegree g) ≤ jetTotalDegree Q :=
    sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight T id hQ hprod
  have hunit : 0 ≤ stepPrice r n A k K c ν L := by
    have hp3 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 (r + 1)
    unfold stepPrice
    positivity
  have hgroup : ∀ g ∈ T,
      ((grp g).card : ℚ) ≤ (jetTotalDegree g : ℚ) * stepPrice r n A k K c ν L := by
    intro g hg
    have hmem : g ∈ fs := Multiset.mem_toFinset.mp hg
    have hgQ : g ∣ Q := UniqueFactorizationMonoid.dvd_of_mem_factors hmem
    have hd : jetTotalDegree g ≤ ν :=
      (weightedTotalDegree_le_of_dvd jetDegreeWeight hgQ hQ).trans hdegree
    have hc' : jetDegree g (Fin.last (r + 1)) ≤ c := by
      apply le_trans ?_ htop
      have h := weightedTotalDegree_le_of_dvd (Pi.single (some (Fin.last (r + 1))) 1) hgQ hQ
      simpa only [weightedTotalDegree_piSingle, jetDegree] using h
    apply irreducible_step g (UniqueFactorizationMonoid.irreducible_of_factor g hmem)
      hc hd hc' K k hK hkK domain received hkA hchar hL low (grp g)
    intro P hP
    have hm := Finset.mem_filter.mp hP
    exact ⟨hm.2,(hS P hm.1).2⟩
  calc
    (S.card : ℚ) ≤ ((T.biUnion grp).card : ℕ) := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ g ∈ T, ((grp g).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ g ∈ T, (jetTotalDegree g : ℚ) * stepPrice r n A k K c ν L := sum_le_sum hgroup
    _ = (∑ g ∈ T, (jetTotalDegree g : ℚ)) * stepPrice r n A k K c ν L := by rw [sum_mul]
    _ ≤ (jetTotalDegree Q : ℚ) * stepPrice r n A k K c ν L := by
      apply mul_le_mul_of_nonneg_right _ hunit
      exact_mod_cast htotal

/-- An irreducible equation pays one regular charge at its full order.
Its singular solutions are counted one order lower via the nonzero resultant. -/
theorem irreducible_card {n A c ν : ℕ} (Q : DifferentialPolynomial F (r + 1)) (hQ : Irreducible Q)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (K k : ℕ) (hK : r + 1 < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (K - 1) (2 * c * ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * unitCharge r n A k K c ν := by
  have hp := dimensionSensitiveIncidenceProduct_nonneg n A k 1 r
  let L := dimensionSensitiveIncidenceProduct n A k 1 r * (2 * c * ν : ℕ) *
    (1 + 2 * K * (2 * c * ν - 1) : ℕ) ^ r
  have hL : 0 ≤ L := by unfold L; positivity
  have low : LowerBound r A k (2 * c * ν) domain received L := by
    intro q hq hqd T hT
    exact finite_common q hq K k (2 * c * ν) (by omega) hkK domain received hkA hAn
      hqd hchar T hT
  exact irreducible_step Q hQ hc hdegree htop K k hK hkK domain received hkA hchar hL low S hS

/-- Unconditional counting bound at every positive derivative order.
Factorization is internal; no irreducibility assumption remains. -/
theorem card_le {n A c ν : ℕ} (Q : DifferentialPolynomial F (r + 1)) (hQ : Q ≠ 0)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (K k : ℕ) (hK : r + 1 < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (K - 1) (2 * c * ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (ν : ℚ) * unitCharge r n A k K c ν := by
  have hp := dimensionSensitiveIncidenceProduct_nonneg n A k 1 r
  have hl := dimensionSensitiveIncidenceProduct_nonneg n A k 1 (r + 1)
  let L := dimensionSensitiveIncidenceProduct n A k 1 r * (2 * c * ν : ℕ) *
    (1 + 2 * K * (2 * c * ν - 1) : ℕ) ^ r
  have hL : 0 ≤ L := by unfold L; positivity
  have low : LowerBound r A k (2 * c * ν) domain received L := by
    intro q hq hqd T hT
    exact finite_common q hq K k (2 * c * ν) (by omega) hkK domain received hkA hAn
      hqd hchar T hT
  apply (step Q hQ hc hdegree htop K k hK hkK domain received hkA hchar hL low S hS).trans
  apply mul_le_mul_of_nonneg_right (show (jetTotalDegree Q : ℚ) ≤ ν by exact_mod_cast hdegree)
  unfold stepPrice
  positivity

open Classical in
/-- A supported received-curve certificate now yields the resultant list charge. -/
theorem close_list_le {F : Type} [Field F] {n k A ν c H : ℕ}
    (domain : Fin n ↪ F) (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν (r + 1) H domain
      (fun i => Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last (r + 1))) ≤ c)
    (hc : 0 < c) (hk : r + 2 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (2 * c * ν) < ringChar F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ (ν : ℚ) * unitCharge r n A k k c ν := by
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
      (S.card : ℚ) ≤ (ν : ℚ) * unitCharge r n A k k c ν := by
    apply card_le Q hQ hc hdegree htop' k k (by omega) le_rfl domain received hkA hAn hchar S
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

#print axioms step
#print axioms close_list_le
#print axioms card_le
#print axioms irreducible_card
end
end ProximityGap.AllOrderResultantLists
