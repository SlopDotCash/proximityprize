/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaCount
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerBatchedCertificate
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerToLine
import ArkLib.Data.Polynomial.Differential.WitnessCount

/-! # Pinned exceptional sets for line MCA

* `regular_exceptional`: one exceptional set for a regular stage of a line (`ℓ = 1`), of size at
  most `stageBound r n k A v h`. It applies `fixed_center` at a centre off the grid that keeps
  every separant of a finite bad family nonzero; the affine message pairs come from interpolation
  on `k` base-field sites (`exists_polynomialGraph_of_sample`).
* `certificate_exceptional`: summing over the separant chain of a degree-one symbolic
  certificate, with the certificate height added.
* `line_of_stage_budget`: the base-field line statement for a supplied cap on that sum, in the
  shape of `SecondOrderSharpProduction.sharp_line_of_stage_budget`.

Every statement keeps the hypothesis `(n-k)/max 1 (2h) + 2 ≤ k n / A`.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedMca

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open scoped Polynomial

noncomputable section

section Regular

variable {F E : Type*} [Field F] [Field E] [IsAlgClosed E] {n r : ℕ}

theorem powerBatch_two (f : Fin 2 → Polynomial E) (z : E) :
    Polynomial.powerBatch f z = f 0 + Polynomial.C z * f 1 := by
  simp [Polynomial.powerBatch, Polynomial.generatorBatch, Fin.sum_univ_two,
    Polynomial.smul_eq_C_mul]

theorem powerBatchedWord_two (w : Fin 2 → Fin n → E) (z : E) (i : Fin n) :
    powerBatchedWord w z i = w 0 i + z * w 1 i := by
  simp [powerBatchedWord, Fin.sum_univ_two]

open Classical in
/-- Every finite family of regular bad line challenges obeys the pinned bound. -/
theorem finite_bad_card_le (domain : Fin n ↪ F) (values : Fin 2 → Fin n → F) (iota : F →+* E)
    (Q : DifferentialPolynomial (Polynomial E) r) {k A v h : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hbin : ∀ i, r < i → i < k → (i.choose r : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k)
    (S : Finset E) (hS : ↑S ⊆ regularPowerBatchedBadChallenges domain values iota Q k A) :
    (S.card : ℚ) ≤ stageBound r n k A v h := by
  classical
  let D := domain.trans ⟨iota, iota.injective⟩
  have hD : ∀ i, D i = iota (domain i) := fun i => rfl
  let u₀ : Fin n → E := fun i => iota (values 0 i)
  let u₁ : Fin n → E := fun i => iota (values 1 i)
  have hword : ∀ z i, powerBatchedWord (fun t i => iota (values t i)) z i = u₀ i + z * u₁ i :=
    fun z i => powerBatchedWord_two _ z i
  let W : E → Polynomial E := fun z => if hz : z ∈ S then Classical.choose (hS hz) else 0
  have hw (z : E) (hz : z ∈ S) := Classical.choose_spec (hS hz)
  have hWz : ∀ z (hz : z ∈ S), W z = Classical.choose (hS hz) := fun z hz => dif_pos hz
  have hdeg : ∀ z ∈ S, (W z).degree < k := fun z hz => by rw [hWz z hz]; exact (hw z hz).1
  have hagree : ∀ z ∈ S, A ≤ (polynomialAgreementSet D
      (powerBatchedWord (fun t i => iota (values t i)) z) (W z)).card :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.1
  have hsol : ∀ z ∈ S, differentialSpecialization (challengeSpecialization Q z) (W z) = 0 :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.2.1
  have hsep : ∀ z ∈ S, differentialSpecialization
      (separant (challengeSpecialization Q z) (Fin.last r)) (W z) ≠ 0 :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.2.2.1
  have hbad : ∀ z ∈ S, ¬ HasExactPowerAgreement domain values iota k z (W z) :=
    fun z hz => by rw [hWz z hz]; exact (hw z hz).2.2.2.2
  -- A centre off the grid keeping every separant nonzero.
  let U := S.image fun z => differentialSpecialization
    (separant (challengeSpecialization Q z) (Fin.last r)) (W z)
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
  have hsepξ : ∀ z ∈ S, jetEvaluation (separant (challengeSpecialization Q z) (Fin.last r)) ξ
      (polynomialJet ξ (W z)) ≠ 0 := by
    intro z hz
    rw [← eval_differentialSpecialization]
    exact hξ _ (mem_union_left V (mem_image_of_mem _ hz))
  have hA : ∀ z ∈ S, A ≤ {i | (W z).eval (D i) = u₀ i + z * u₁ i}.ncard := by
    intro z hz
    have he : {i | (W z).eval (D i) = u₀ i + z * u₁ i} =
        ↑(polynomialAgreementSet D (powerBatchedWord (fun t i => iota (values t i)) z) (W z)) := by
      ext i
      simp [polynomialAgreementSet, hword]
    rw [he, Set.ncard_coe_finset]
    exact hagree z hz
  refine fixed_center D u₀ u₁ Q hk hkA hAn hjet hheight hbin hesc ξ hoff S W hdeg hsol hsepξ hA ?_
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
/-- One pinned exceptional set for a regular line stage. -/
theorem regular_exceptional (domain : Fin n ↪ F) (values : Fin 2 → Fin n → F) (iota : F →+* E)
    (Q : DifferentialPolynomial (Polynomial E) r) {k A v h : ℕ}
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hjet : jetTotalDegree Q ≤ v) (hheight : CoeffNatDegreeLE Q h)
    (hbin : ∀ i, r < i → i < k → (i.choose r : E) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k) :
    ∃ exceptional : Finset E, (exceptional.card : ℚ) ≤ stageBound r n k A v h ∧
      ∀ z ∉ exceptional, ∀ P : Polynomial E, P.degree < k →
        A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
          (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
        differentialSpecialization (challengeSpecialization Q z) P = 0 →
        differentialSpecialization (separant (challengeSpecialization Q z) (Fin.last r)) P ≠ 0 →
        HasExactPowerAgreement domain values iota k z P := by
  have hfinite : (regularPowerBatchedBadChallenges domain values iota Q k A).Finite :=
    Set.finite_of_forall_finset_card_le (R := ℚ) fun S hS ↦
      finite_bad_card_le domain values iota Q hk hkA hAn hjet hheight hbin hesc S hS
  refine ⟨hfinite.toFinset, finite_bad_card_le domain values iota Q hk hkA hAn hjet hheight hbin
    hesc _ (fun z hz ↦ hfinite.mem_toFinset.mp hz), ?_⟩
  intro z hz P hdegree hagree hsol hsep
  by_contra hbad
  exact hz (hfinite.mem_toFinset.mpr ⟨P, hdegree, hagree, hsol, hsep, hbad⟩)

end Regular

section Certificate

universe u

variable {F E : Type u} [Field F] [Field E] {n A k ν d h : ℕ} {domain : Fin n ↪ F}

open Classical in
/-- A degree-one symbolic certificate gives one pinned exceptional set: the certificate height
plus the pinned bound of every stage of its separant chain. -/
theorem certificate_exceptional [IsAlgClosed E] {values : Fin 2 → Fin n → F}
    (cert : SymbolicReceivedCurve.Certificate.{0, u} A k 1 ν d h domain
      (fun i : Fin n ↦ powerBatchedCoordinate (fun t : Fin 2 ↦ values t i)))
    (iota : F →+* E) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ ν < ringChar F)
    (hbin : ∀ r ≤ d, ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k) :
    ∃ stages terminal, SeparantChain cert.Q stages terminal ∧
      ∃ exceptional : Finset E,
        (exceptional.card : ℚ) ≤ (h : ℚ) +
          ∑ stage ∈ stages.toFinset, stageBound stage.2.val n k A (jetTotalDegree stage.1) h ∧
        ∀ z ∉ exceptional, ∀ P : (Polynomial E), P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          HasExactPowerAgreement domain values iota k z P := by
  classical
  obtain ⟨stages, terminal, hc⟩ := cert.exists_separantChain hchar
  have hstage : ∀ stage : SeparantStage (Polynomial F) d, ∃ exceptional : Finset E,
      stage ∈ stages →
        (exceptional.card : ℚ) ≤ stageBound stage.2.val n k A (jetTotalDegree stage.1) h ∧
        ∀ z ∉ exceptional, ∀ P : (Polynomial E), P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          differentialSpecialization (MvPolynomial.map (Polynomial.eval₂RingHom iota z) stage.1)
            P = 0 →
          differentialSpecialization
            (separant (MvPolynomial.map (Polynomial.eval₂RingHom iota z) stage.1) stage.2) P ≠ 0 →
          HasExactPowerAgreement domain values iota k z P := by
    intro stage
    by_cases hs : stage ∈ stages
    · obtain ⟨pres, _, hpresweight, _⟩ := hc.exists_jetPrefixPresentation_of_mem hs
      let Qe : DifferentialPolynomial (Polynomial E) stage.2.val :=
        MvPolynomial.map (Polynomial.mapRingHom iota) pres.equation
      have hρinj : Function.Injective (Polynomial.mapRingHom iota) :=
        Polynomial.map_injective iota iota.injective
      have hdegree : CoeffNatDegreeLE pres.equation h := by
        intro u
        exact pres.natDegree_coeff_equation_le
          (hc.natDegree_coeff_le_of_mem cert.challengeDegree_le hs) u
      have hheight : CoeffNatDegreeLE Qe h := by
        dsimp [Qe]
        exact MvPolynomial.CoeffNatDegreeLE.map_coefficients iota pres.equation hdegree
      have hjet : jetTotalDegree Qe ≤ jetTotalDegree stage.1 := by
        dsimp [Qe]
        rw [jetTotalDegree_map_eq hρinj, hpresweight]
      have hrle : stage.2.val ≤ d := by omega
      have hbins : ∀ i, stage.2.val < i → i < k → (i.choose stage.2.val : E) ≠ 0 := by
        intro i hi hik hzero
        apply hbin stage.2.val hrle i hi hik
        apply iota.injective
        simpa only [map_natCast, map_zero] using hzero
      obtain ⟨ex, hb, he⟩ := regular_exceptional domain values iota Qe hk hkA hAn hjet hheight
        hbins hesc
      refine ⟨ex, fun _ ↦ ⟨hb, ?_⟩⟩
      intro z hz P hp ha hsol hsep
      let ρ : (Polynomial F) →+* E := Polynomial.eval₂RingHom iota z
      have hspecialize (Q : DifferentialPolynomial (Polynomial F) stage.2.val) :
          MvPolynomial.map ρ Q =
            challengeSpecialization (MvPolynomial.map (Polynomial.mapRingHom iota) Q) z := by
        unfold challengeSpecialization
        have hcomp : (Polynomial.aeval z).toRingHom.comp (Polynomial.mapRingHom iota) = ρ := by
          apply Polynomial.ringHom_ext
          · intro a
            simp [ρ]
          · simp [ρ]
        rw [MvPolynomial.map_map, hcomp]
      have hsol' : differentialSpecialization (challengeSpecialization Qe z) P = 0 := by
        rw [← hspecialize pres.equation]
        exact (pres.map ρ).differentialSpecialization_equation P ▸ hsol
      have hsep' : differentialSpecialization
          (separant (challengeSpecialization Qe z) (Fin.last stage.2.val)) P ≠ 0 := by
        rw [← hspecialize pres.equation]
        exact (pres.map ρ).differentialSpecialization_separant_equation P ▸ hsep
      exact he z hz P hp ha hsol' hsep'
    · exact ⟨∅, fun hmem ↦ (hs hmem).elim⟩
  refine ⟨stages, terminal, hc, ?_⟩
  obtain ⟨base, hbase, hcover⟩ := cert.exists_exceptional_stage_coverage hc iota
  choose ex hex using hstage
  refine ⟨base ∪ stages.toFinset.biUnion ex, ?_, ?_⟩
  · calc
      ((base ∪ stages.toFinset.biUnion ex).card : ℚ) ≤
          (base.card : ℚ) + ((stages.toFinset.biUnion ex).card : ℚ) := by
        exact_mod_cast Finset.card_union_le base (stages.toFinset.biUnion ex)
      _ ≤ (h : ℚ) + ∑ stage ∈ stages.toFinset, ((ex stage).card : ℚ) := by
        apply add_le_add
        · exact_mod_cast hbase
        · exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro stage hs
        exact (hex stage (List.mem_toFinset.mp hs)).1
  · intro z hz P hp ha
    have hzbase : z ∉ base := fun hm ↦ hz (Finset.mem_union_left _ hm)
    obtain ⟨stage, hs, hsol, hsep⟩ := hcover z hzbase
      (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
        (powerBatchedWord (fun t i ↦ iota (values t i)) z) P) P hp ha (by
          intro i hi
          simpa [eval₂_powerBatchedCoordinate_eq_powerBatchedWord] using hi)
    apply (hex stage hs).2 z (fun hm ↦ hz (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨stage, List.mem_toFinset.mpr hs, hm⟩))) P hp ha hsol hsep

end Certificate

open Classical in
/-- The pinned base-field line statement for a supplied cap on the pinned chain sum. -/
theorem line_of_stage_budget {F : Type} [Field F] {n k A d v h cap : ℕ}
    (dom : Fin n ↪ F) (f w : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 1 v d h dom
      (fun i => powerBatchedCoordinate (ℓ := 1) fun j => (![f, w] : Fin 2 → Fin n → F) j i))
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) v < ringChar F)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k)
    (hbudget : ∀ stages terminal, SeparantChain cert.Q stages terminal →
      (h : ℚ) + ∑ stage ∈ stages.toFinset,
        stageBound stage.2.val n k A (jetTotalDegree stage.1) h ≤ cap) :
    ∃ E : Finset F, E.card ≤ cap ∧ ∀ z ∉ E, ∀ P : (Polynomial F), P.degree < k →
      A ≤ (polynomialAgreementSet dom (fun i => f i + z * w i) P).card →
      HasExactCorrelatedPair dom f w (RingHom.id F) k z P := by
  classical
  let values : Fin 2 → Fin n → F := ![f, w]
  let ι := algebraMap F (AlgebraicClosure F)
  have hjet := hchar.imp_right (fun hh => (Nat.le_max_right _ _).trans_lt hh)
  have hK := hchar.imp_right (fun hh => (Nat.le_max_left _ _).trans_lt hh)
  obtain ⟨stages, terminal, hc, E, hcard, hgood⟩ :=
    certificate_exceptional cert ι hk hkA hAn hjet
      (by intro r _ i hri hi
          have hn := natCast_choose_ne_zero_of_ringChar (F := F) (D := k - 1) (s := r) hK (i - r)
            (by omega)
          simpa only [Nat.sub_add_cancel hri.le] using hn) hesc
  obtain ⟨E', hE', good⟩ := uniformExactPowerAgreement_of_extension dom values ι k A E hgood
  have bound := hbudget stages terminal hc
  refine ⟨E', hE'.trans (by exact_mod_cast hcard.trans bound), ?_⟩
  intro z hz P hP hA
  have hw : powerBatchedWord (ℓ := 1) values z = fun i => f i + z * w i := by
    funext i
    simp [values, powerBatchedWord, Fin.sum_univ_two]
  exact exactCorrelatedPair_of_powerAgreement_one dom ![f, w] (RingHom.id F) z P
    (good z hz P hP (by rwa [hw]))

end

end ProximityGap.S16L27PinnedMca

#print axioms ProximityGap.S16L27PinnedMca.finite_bad_card_le
#print axioms ProximityGap.S16L27PinnedMca.certificate_exceptional
#print axioms ProximityGap.S16L27PinnedMca.line_of_stage_budget
