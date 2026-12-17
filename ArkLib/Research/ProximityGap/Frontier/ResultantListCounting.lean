/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.JetResultantDegree
import ArkLib.Research.ProximityGap.Frontier.StaircaseCharge
import ArkLib.Data.MvPolynomial.WeightedDegree.Products

/-! # Counting singular solutions by eliminating the highest jet -/
set_option autoImplicit false
namespace ProximityGap.ResultantListCounting
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open MvPolynomial Finset
open scoped Polynomial
noncomputable section

/-- A common-order chain has at most `B` positive weights; bound their prices at `R`. -/
theorem common_le_linear (n A k K B R d : ℕ) (hBR : B ≤ R) :
    directJetCommonOrderSum n A k K B d ≤
      (B : ℚ) * (dimensionSensitiveIncidenceProduct n A k 1 d * R *
        (1 + 2 * K * (R - 1) : ℕ) ^ d) := by
  unfold directJetCommonOrderSum
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  calc
    _ ≤ ∑ _j ∈ range B, dimensionSensitiveIncidenceProduct n A k 1 d * R *
        (1 + 2 * K * (R - 1) : ℕ) ^ d := by
      apply sum_le_sum
      intro j hj
      have hj' : j + 1 ≤ R := (Nat.succ_le_of_lt (mem_range.mp hj)).trans hBR
      have hp := dimensionSensitiveIncidenceProduct_nonneg n A k 1 d
      gcongr
    _ = _ := by simp [nsmul_eq_mul]

variable {F : Type*} [Field F]

private theorem binomial_guard {K d R : ℕ}
    (hc : ringChar F = 0 ∨ max (K - 1) R < ringChar F) :
    ∀ r, r ≤ d → ∀ i, r < i → i < K → (i.choose r : F) ≠ 0 := by
  intro r _ i hri hi
  have hg : ringChar F = 0 ∨ K - 1 < ringChar F :=
    hc.imp_right (fun h => (Nat.le_max_left _ _).trans_lt h)
  have h := natCast_choose_ne_zero_of_ringChar (D := K - 1) (s := r) hg (i - r) (by omega)
  simpa only [Nat.sub_add_cancel (Nat.le_of_lt hri)] using h

/-- The common-order bound on an arbitrary finite family of actual solutions. -/
theorem finite_common {d n A : ℕ} (Q : DifferentialPolynomial F d) (hQ : Q ≠ 0)
    (K k R : ℕ) (hK : d < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hdegree : jetTotalDegree Q ≤ R)
    (hchar : ringChar F = 0 ∨ max (K - 1) R < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ)*
      (dimensionSensitiveIncidenceProduct n A k 1 d * R * (1 + 2 * K * (R - 1) : ℕ) ^ d) := by
  have hc : ringChar F = 0 ∨ max (K - 1) (jetTotalDegree Q) < ringChar F :=
    hchar.imp_right (fun h => (max_le_max_left _ hdegree).trans_lt h)
  obtain ⟨stages, terminal, hchain, _, _⟩ :=
    exists_chain_directJetAgreementSolutions_finite_and_ncard_le Q hQ K k hK hkK
      domain received hkA hc
  exact (finset_card_le_directJetStageCharge_sum hchain K k hK hkK domain received hkA
    (binomial_guard hchar) S hS).trans
      ((directJetStageCharge_sum_le_commonOrderSum hchain n A k K _ hAn le_rfl).trans
        (common_le_linear n A k K _ R d hdegree))

/-- A common price per unit of original jet degree. -/
def unitCharge (n A k K c ν : ℕ) : ℚ :=
  dimensionSensitiveIncidenceProduct n A k 1 3 * (1 + 2 * K * (ν - 1) : ℕ) ^ 3 +
  (2 * c : ℕ)* (dimensionSensitiveIncidenceProduct n A k 1 2 * (2 * c * ν : ℕ) *
    (1 + 2 * K * (2 * c * ν - 1) : ℕ) ^ 2)

private theorem highest_last {Q : DifferentialPolynomial F 3} (h : 0 < jetDegree Q (Fin.last 3)) :
    highestActiveJet Q = some (Fin.last 3) := by
  have hm : Fin.last 3 ∈ activeJets Q := mem_activeJets.mpr h
  have hn : (activeJets Q).Nonempty := ⟨_,hm⟩
  rw [highestActiveJet_eq_some_max Q hn]
  congr 1
  exact le_antisymm (Fin.le_last _) (Finset.le_max' _ _ hm)

/-- An irreducible third-order equation pays only one cubic regular charge.
Its singular solutions are charged at order two via the nonzero resultant. -/
theorem irreducible_card {n A c ν : ℕ} (Q : DifferentialPolynomial F 3) (hQ : Irreducible Q)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last 3) ≤ c)
    (K k : ℕ) (hK : 3 < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (K - 1) (2 * c * ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * unitCharge n A k K c ν := by
  classical
  have hRν : ν ≤ 2 * c * ν := by nlinarith
  have hR : jetTotalDegree Q ≤ 2 * c * ν := hdegree.trans hRν
  have hqchar : ringChar F = 0 ∨ max (K - 1) (jetTotalDegree Q) < ringChar F :=
    hchar.imp_right (fun h => (max_le_max_left _ hR).trans_lt h)
  have hbin := binomial_guard (d := 3) hchar
  have hp2 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 2
  have hp3 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 3
  have hunit0 : 0 ≤ dimensionSensitiveIncidenceProduct n A k 1 3 *
      (1 + 2 * K * (ν - 1) : ℕ) ^ 3 := by positivity
  have hlow0 : 0 ≤ dimensionSensitiveIncidenceProduct n A k 1 2 * (2 * c * ν : ℕ) *
      (1 + 2 * K * (2 * c * ν - 1) : ℕ) ^ 2 := by positivity
  by_cases ht : jetDegree Q (Fin.last 3) = 0
  · obtain ⟨stages, terminal, hchain, _, _⟩ :=
      exists_chain_directJetAgreementSolutions_finite_and_ncard_le Q hQ.ne_zero K k hK hkK
        domain received hkA hqchar
    have hbase := finset_card_le_directJetStageCharge_sum hchain K k hK hkK
      domain received hkA hbin S hS
    have hcost := StaircaseLists.chain_sum_le_cost hchain k K hAn
      (fun _ => jetTotalDegree Q) (jetTotalDegree Q) 0 0 le_rfl ht.le (by
        intro u hu i _
        simpa only [Nat.add_zero] using (jetTotalDegree_le_iff Q _).mp le_rfl u hu)
    simp only [StaircaseLists.cost, Finset.sum_range_zero, zero_add] at hcost
    have hb := hbase.trans (hcost.trans (common_le_linear n A k K _ (2 * c * ν) 2 hR))
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold unitCharge
    have hmul : (1 : ℚ) ≤ (2 * c : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * c)
    nlinarith
  · have hpos : 0 < jetDegree Q (Fin.last 3) := Nat.pos_of_ne_zero ht
    have hcast : (jetDegree Q (Fin.last 3) : F) ≠ 0 :=
      (jetDegreeCastsNeZero_of_jetTotalDegree_charGuard hR
        (hchar.imp_right (fun h => (Nat.le_max_right _ _).trans_lt h))) _ _ hpos le_rfl
    let regular := S.filter fun P => differentialSpecialization (separant Q (Fin.last 3)) P ≠ 0
    let singular := S.filter fun P => ¬differentialSpecialization (separant Q (Fin.last 3)) P ≠ 0
    have hreg := finite_actualStage_regularSolutions_card_le_dimensionSensitive Q (Fin.last 3)
      (highest_last hpos) K k hK hkK domain received hkA hbin regular
      (fun P hP => (Finset.mem_filter.mp hP).2)
      (fun P hP => hS P (Finset.mem_filter.mp hP).1)
    have hreg' : (regular.card : ℚ) ≤ (jetTotalDegree Q : ℚ)*
        (dimensionSensitiveIncidenceProduct n A k 1 3 * (1 + 2 * K * (ν - 1) : ℕ) ^ 3) := by
      apply hreg.trans
      unfold directJetStageCharge
      simp only [Fin.val_last]
      rw [mul_assoc, mul_left_comm]
      gcongr
    have hrdeg := JetSeparantElimination.lower_degree_coarse Q htop le_rfl
    have hrbound : jetTotalDegree (JetSeparantElimination.lower Q) ≤ 2 * c * ν :=
      hrdeg.trans (Nat.mul_le_mul_left _ hdegree)
    have hsing := finite_common (JetSeparantElimination.lower Q)
      (JetSeparantElimination.lower_ne_zero_of_degree hQ hcast) K k (2 * c * ν) (by omega)
      hkK domain received hkA hAn hrbound hchar singular (by
        intro P hP
        have hm := Finset.mem_filter.mp hP
        exact ⟨JetSeparantElimination.singular_solution Q hpos P (hS P hm.1).1
          (not_ne_iff.mp hm.2), (hS P hm.1).2⟩)
    have hsing' : (singular.card : ℚ) ≤ (jetTotalDegree Q : ℚ) * ((2 * c : ℕ)*
        (dimensionSensitiveIncidenceProduct n A k 1 2 * (2 * c * ν : ℕ) *
          (1 + 2 * K * (2 * c * ν - 1) : ℕ) ^ 2)) := by
      apply hsing.trans
      have hrdeg' : (jetTotalDegree (JetSeparantElimination.lower Q) : ℚ) ≤
          (2 * c : ℕ) * (jetTotalDegree Q : ℚ) := by exact_mod_cast hrdeg
      calc
        _ ≤ ((2 * c : ℕ) * (jetTotalDegree Q : ℚ)) * _ := mul_le_mul_of_nonneg_right hrdeg' hlow0
        _ = _ := by ring
    have hsplit : regular.card + singular.card = S.card := Finset.card_filter_add_card_filter_not
      (s := S) (p := fun P => differentialSpecialization (separant Q (Fin.last 3)) P ≠ 0)
    rw [← hsplit, Nat.cast_add, unitCharge, mul_add]
    exact add_le_add hreg' hsing'

/-- Every vanishing specialization vanishes on an irreducible factor.
The argument is the arbitrary-order version of `HalfListKernelFloors`. -/
private theorem factor_solution {Q : DifferentialPolynomial F 3} (hQ : Q ≠ 0)
    {P : Polynomial F} (hP : differentialSpecialization Q P = 0) :
    ∃ g ∈ UniqueFactorizationMonoid.factors Q, differentialSpecialization g P = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ
  have h1 : differentialSpecializationHom P ((UniqueFactorizationMonoid.factors Q).prod *
      (u : DifferentialPolynomial F 3)) = 0 := by
    rw [hu]
    exact hP
  rw [map_mul, map_multiset_prod] at h1
  have hu' : differentialSpecializationHom P (u : DifferentialPolynomial F 3) ≠ 0 :=
    (u.isUnit.map (differentialSpecializationHom P)).ne_zero
  have h2 := (mul_eq_zero.mp h1).resolve_right hu'
  rw [Multiset.prod_eq_zero_iff] at h2
  obtain ⟨g,hg,hg0⟩ := Multiset.mem_map.mp h2
  exact ⟨g,hg,hg0⟩

/-- Unconditional counting bound for every nonzero third-order equation.
Factorization is internal; no irreducibility assumption remains. -/
theorem card_le {n A c ν : ℕ} (Q : DifferentialPolynomial F 3) (hQ : Q ≠ 0)
    (hc : 0 < c) (hdegree : jetTotalDegree Q ≤ ν) (htop : jetDegree Q (Fin.last 3) ≤ c)
    (K k : ℕ) (hK : 3 < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (K - 1) (2 * c * ν) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A) :
    (S.card : ℚ) ≤ (ν : ℚ) * unitCharge n A k K c ν := by
  classical
  let fs := UniqueFactorizationMonoid.factors Q
  let T := fs.toFinset
  let grp : DifferentialPolynomial F 3 → Finset (Polynomial F) := fun g =>
    S.filter fun P => differentialSpecialization g P = 0
  have hcover : S ⊆ T.biUnion grp := by
    intro P hP
    obtain ⟨g,hg,hg0⟩ := factor_solution hQ (hS P hP).1
    exact Finset.mem_biUnion.mpr ⟨g,Multiset.mem_toFinset.mpr hg,
      Finset.mem_filter.mpr ⟨hP,hg0⟩⟩
  have hprod : (∏ g ∈ T, g) ∣ Q :=
    fs.toFinset_prod_dvd_prod.trans (UniqueFactorizationMonoid.factors_prod hQ).dvd
  have htotal : (∑ g ∈ T, jetTotalDegree g) ≤ ν :=
    (sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight T id hQ hprod).trans hdegree
  have hunit : 0 ≤ unitCharge n A k K c ν := by
    have hp2 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 2
    have hp3 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 3
    unfold unitCharge
    positivity
  have hgroup : ∀ g ∈ T, ((grp g).card : ℚ) ≤ (jetTotalDegree g : ℚ) * unitCharge n A k K c ν := by
    intro g hg
    have hmem : g ∈ fs := Multiset.mem_toFinset.mp hg
    have hgQ : g ∣ Q := UniqueFactorizationMonoid.dvd_of_mem_factors hmem
    have hd : jetTotalDegree g ≤ ν :=
      (weightedTotalDegree_le_of_dvd jetDegreeWeight hgQ hQ).trans hdegree
    have hc' : jetDegree g (Fin.last 3) ≤ c := by
      apply le_trans ?_ htop
      have h := weightedTotalDegree_le_of_dvd (Pi.single (some (Fin.last 3)) 1) hgQ hQ
      simpa only [weightedTotalDegree_piSingle, jetDegree] using h
    apply irreducible_card g (UniqueFactorizationMonoid.irreducible_of_factor g hmem)
      hc hd hc' K k hK hkK domain received hkA hAn hchar (grp g)
    intro P hP
    have hm := Finset.mem_filter.mp hP
    exact ⟨hm.2,(hS P hm.1).2⟩
  calc
    (S.card : ℚ) ≤ ((T.biUnion grp).card : ℕ) := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ g ∈ T, ((grp g).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ g ∈ T, (jetTotalDegree g : ℚ) * unitCharge n A k K c ν := sum_le_sum hgroup
    _ = (∑ g ∈ T, (jetTotalDegree g : ℚ)) * unitCharge n A k K c ν := by rw [sum_mul]
    _ ≤ (ν : ℚ) * unitCharge n A k K c ν := by
      apply mul_le_mul_of_nonneg_right _ hunit
      exact_mod_cast htotal

open Classical in
/-- A supported received-curve certificate now yields the resultant list charge. -/
theorem close_list_le {F : Type} [Field F] {n k A ν c H : ℕ}
    (domain : Fin n ↪ F) (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν 3 H domain
      (fun i => Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last 3)) ≤ c)
    (hc : 0 < c) (hk : 4 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (2 * c * ν) < ringChar F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ (ν : ℚ) * unitCharge n A k k c ν := by
  classical
  let Q : DifferentialPolynomial F 3 :=
    MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id F) 0) cert.Q
  obtain ⟨hQ,hdegree,hsound⟩ := cert.specialization_sound (RingHom.id F) (0:F)
  have htop' : jetDegree Q (Fin.last 3) ≤ c := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro u hu
    exact htop u (MvPolynomial.support_map_subset _ _ hu)
  have hbound (S : Finset (Polynomial F)) (hS : (S : Set (Polynomial F)) ⊆
      closePolynomialSet domain received k A) :
      (S.card : ℚ) ≤ (ν : ℚ) * unitCharge n A k k c ν := by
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

#print axioms close_list_le
#print axioms card_le
#print axioms common_le_linear
#print axioms finite_common
#print axioms irreducible_card
end
end ProximityGap.ResultantListCounting
