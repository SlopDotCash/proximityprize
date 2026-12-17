/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaStage
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionCount

/-! # Pinned exceptional sets for second-order line stages in the region embedding

`regular_exceptional_region` is lane 27's `S16L27PinnedMca.regular_exceptional` for a
second-order stage whose index `b₁ + 2 b₂` is at most `W`, charged with `regionStage`
(`fixed_center_region`) instead of the bidegree price. No threshold is claimed.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open ProximityGap.S16L27PinnedMca
open scoped Polynomial

noncomputable section

variable {F E : Type*} [Field F] [Field E] [IsAlgClosed E] {n : ℕ}

open Classical in
/-- Every finite family of regular bad line challenges of a second-order stage obeys the region
bound. -/
theorem finite_bad_card_le_region (domain : Fin n ↪ F) (values : Fin 2 → Fin n → F)
    (iota : F →+* E) (Q : DifferentialPolynomial (Polynomial E) 2) {k A v h W : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hidx : Q.weightedTotalDegree (indexWeight 3) ≤ W)
    (hreg : 2 * max 1 (W - 1) ≤ PinnedJetCuts.unitCost v)
    (hcase : 2 * max 1 (W - 1) < PinnedJetCuts.unitCost v ∨ v ≤ 2 * ((W + 1) / 2))
    (hbin : ∀ i, 2 < i → i < k → (i.choose 2 : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k)
    (S : Finset E) (hS : ↑S ⊆ regularPowerBatchedBadChallenges domain values iota Q k A) :
    (S.card : ℚ) ≤ regionStage n k A v h W := by
  classical
  let D := domain.trans ⟨iota, iota.injective⟩
  have hD : ∀ i, D i = iota (domain i) := fun i => rfl
  let u₀ : Fin n → E := fun i => iota (values 0 i)
  let u₁ : Fin n → E := fun i => iota (values 1 i)
  have hword : ∀ z i, powerBatchedWord (fun t i => iota (values t i)) z i = u₀ i + z * u₁ i :=
    fun z i => powerBatchedWord_two _ z i
  let W' : E → Polynomial E := fun z => if hz : z ∈ S then Classical.choose (hS hz) else 0
  have hw (z : E) (hz : z ∈ S) := Classical.choose_spec (hS hz)
  have hWz : ∀ z (hz : z ∈ S), W' z = Classical.choose (hS hz) := fun z hz => dif_pos hz
  have hdeg : ∀ z ∈ S, (W' z).degree < k := fun z hz => by rw [hWz z hz]; exact (hw z hz).1
  have hagree : ∀ z ∈ S, A ≤ (polynomialAgreementSet D
      (powerBatchedWord (fun t i => iota (values t i)) z) (W' z)).card :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.1
  have hsol : ∀ z ∈ S, differentialSpecialization (challengeSpecialization Q z) (W' z) = 0 :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.2.1
  have hsep : ∀ z ∈ S, differentialSpecialization
      (separant (challengeSpecialization Q z) (Fin.last 2)) (W' z) ≠ 0 :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.2.2.1
  have hbad : ∀ z ∈ S, ¬ HasExactPowerAgreement domain values iota k z (W' z) :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.2.2.2
  let U := S.image fun z => differentialSpecialization
    (separant (challengeSpecialization Q z) (Fin.last 2)) (W' z)
  let V := univ.image fun i => Polynomial.X - Polynomial.C (D i)
  have hn : ∀ q ∈ U ∪ V, q ≠ 0 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      exact hsep z hz
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact Polynomial.X_sub_C_ne_zero _
  obtain ⟨ξ, hξ⟩ := Polynomial.exists_forall_eval_ne_zero (U ∪ V) id hn
  have hoff : ∀ i, D i ≠ ξ := by
    intro i hi
    have he := hξ _ (mem_union_right U (mem_image_of_mem _ (mem_univ i)))
    simp [hi] at he
  have hsepξ : ∀ z ∈ S, jetEvaluation (separant (challengeSpecialization Q z) (Fin.last 2)) ξ
      (polynomialJet ξ (W' z)) ≠ 0 := by
    intro z hz
    rw [← eval_differentialSpecialization]
    exact hξ _ (mem_union_left V (mem_image_of_mem _ hz))
  have hA : ∀ z ∈ S, A ≤ {i | (W' z).eval (D i) = u₀ i + z * u₁ i}.ncard := by
    intro z hz
    have he : {i | (W' z).eval (D i) = u₀ i + z * u₁ i} =
        ↑(polynomialAgreementSet D (powerBatchedWord (fun t i => iota (values t i)) z)
          (W' z)) := by
      ext i
      simp [polynomialAgreementSet, hword]
    rw [he, Set.ncard_coe_finset]
    exact hagree z hz
  refine fixed_center_region D u₀ u₁ Q hk hkA hAn hjet hheight hidx hreg hcase hbin hesc ξ hoff
    S W' hdeg hsol hsepξ hA ?_
  intro Us hUs
  obtain ⟨P, hPdeg, hPs, hgraph⟩ := exists_polynomialGraph_of_sample domain values Us hUs
  refine ⟨(P 0).map iota, (P 1).map iota, fun z q hq hqs => ?_, fun z hz hWeq => ?_⟩
  · rw [← powerBatch_two (fun t => (P t).map iota) z]
    refine hgraph iota z q hq fun i hi => ?_
    rw [← hD, hqs i hi]
    simp [Fin.sum_univ_two, u₀, u₁]
  · by_contra hno
    push_neg at hno
    apply hbad z hz
    refine ⟨P, hPdeg, by rw [hWeq, powerBatch_two], ?_⟩
    ext i
    have hev : ∀ t, ((P t).map iota).eval (D i) = iota ((P t).eval (domain i)) := fun t => by
      rw [hD, Polynomial.eval_map_apply]
    simp only [polynomialAgreementSet, commonCurveAgreementSet, mem_filter, mem_univ, true_and,
      hword]
    constructor
    · intro hhit t
      obtain ⟨h0, h1⟩ := hno i hhit
      rw [hev 0] at h0
      rw [hev 1] at h1
      fin_cases t
      · exact iota.injective h0
      · exact iota.injective h1
    · intro hall
      have h0 := hall 0
      have h1 := hall 1
      rw [hWeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hev 0, hev 1, h0, h1]

open Classical in
/-- One region-priced exceptional set for a regular second-order line stage. The order is
generic so that callers may pass a stage whose order is only propositionally `2`. -/
theorem regular_exceptional_region (domain : Fin n ↪ F) (values : Fin 2 → Fin n → F)
    (iota : F →+* E) {r : ℕ} (hr : r = 2) (Q : DifferentialPolynomial (Polynomial E) r)
    {k A v h W : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hidx : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W)
    (hreg : 2 * max 1 (W - 1) ≤ PinnedJetCuts.unitCost v)
    (hcase : 2 * max 1 (W - 1) < PinnedJetCuts.unitCost v ∨ v ≤ 2 * ((W + 1) / 2))
    (hbin : ∀ i, r < i → i < k → (i.choose r : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k) :
    ∃ exceptional : Finset E, (exceptional.card : ℚ) ≤ regionStage n k A v h W ∧
      ∀ z ∉ exceptional, ∀ P : Polynomial E, P.degree < k →
        A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
          (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
        differentialSpecialization (challengeSpecialization Q z) P = 0 →
        differentialSpecialization (separant (challengeSpecialization Q z) (Fin.last r)) P ≠ 0 →
        HasExactPowerAgreement domain values iota k z P := by
  subst hr
  have hfinite : (regularPowerBatchedBadChallenges domain values iota Q k A).Finite :=
    Set.finite_of_forall_finset_card_le (R := ℚ) fun S hS ↦
      finite_bad_card_le_region domain values iota Q hk hkA hAn hjet hheight hidx hreg hcase
        hbin hesc S hS
  refine ⟨hfinite.toFinset, finite_bad_card_le_region domain values iota Q hk hkA hAn hjet
    hheight hidx hreg hcase hbin hesc _ (fun z hz ↦ hfinite.mem_toFinset.mp hz), ?_⟩
  intro z hz P hdegree hagree hsol hsep
  by_contra hbad
  exact hz (hfinite.mem_toFinset.mpr ⟨P, hdegree, hagree, hsol, hsep, hbad⟩)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.regular_exceptional_region
