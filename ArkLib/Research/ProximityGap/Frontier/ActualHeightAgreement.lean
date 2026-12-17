/-
Copyright (c) 2026 ArkLib Contributors and Proximity Prize Contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Derived from Quang Dao's PowerBatchedCertificate proof.
-/
import ArkLib.Research.ProximityGap.Frontier.ShiftedJetHeight
/-! # Exact agreement charged at each stage's actual scalar height
The upstream exceptional-set union and regular-stage theorem are unchanged.
Only the scalar coefficient bound passed to the regular-stage theorem is sharpened.
-/
set_option autoImplicit false
namespace ProximityGap.ActualHeightAgreement
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open MvPolynomial (CoeffNatDegreeLE map)
open ReedSolomon.HiddenDerivative.SymbolicReceivedCurve
open private Certificate.exists_exceptional_powerBatchedAgreement_of_stage_bounds from
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerBatchedCertificate
noncomputable section
universe u
variable {F E : Type u} [Field F] [Field E]
  {n A k ℓ ν d h : ℕ} {domain : Fin n ↪ F}
open Classical in
/-- A symbolic curve certificate gives a sharp exceptional-set bound for exact power-batched
agreement, with each regular stage charged at its actual jet degree. -/
theorem exceptional_actual_height
    [IsAlgClosed E]
    {values : Fin (ℓ + 1) → Fin n → F}
    (cert : Certificate.{0, u} A k ℓ ν d h domain
      (fun i : Fin n ↦
        powerBatchedCoordinate (fun t : Fin (ℓ + 1) ↦ values t i)))
    (iota : F →+* E) (K L τ : ℕ)
    (hτ : ∀ r ≤ d, TaylorExponentSufficient r K τ) (hτpos : 0 < τ)
    (hK : d < K) (hkK : k ≤ K) (hkL : k ≤ L)
    (hLA : L ≤ A)
    (hchar : ringChar F = 0 ∨ ν < ringChar F)
    (hbin : ∀ r ≤ d, ∀ i, r < i → i < K → (i.choose r : F) ≠ 0) :
    ∃ stages terminal, SeparantChain cert.Q stages terminal ∧
      ∃ exceptional : Finset E,
        (exceptional.card : ℚ) ≤ (h : ℚ) +
          ∑ stage ∈ stages.toFinset,
            regularPowerBatchedAgreementSharpBound stage.2.val n ℓ K k L A
              (jetTotalDegree stage.1) (ShiftedJetHeight.height stage.1) (τ := τ) ∧
        ∀ z ∉ exceptional, ∀ P : E[X], P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          HasExactPowerAgreement domain values iota k z P := by
  classical
  obtain ⟨stages, terminal, hc⟩ := cert.exists_separantChain hchar
  have hstage : ∀ stage : SeparantStage F[X] d, ∃ exceptional : Finset E,
      stage ∈ stages →
        (exceptional.card : ℚ) ≤
          regularPowerBatchedAgreementSharpBound stage.2.val n ℓ K k L A
            (jetTotalDegree stage.1) (ShiftedJetHeight.height stage.1) (τ := τ) ∧
        ∀ z ∉ exceptional, ∀ P : E[X], P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          differentialSpecialization (map (Polynomial.eval₂RingHom iota z) stage.1) P = 0 →
          differentialSpecialization
            (separant (map (Polynomial.eval₂RingHom iota z) stage.1) stage.2) P ≠ 0 →
          HasExactPowerAgreement domain values iota k z P := by
    intro stage
    by_cases hs : stage ∈ stages
    · obtain ⟨pres, _, hpresweight, _⟩ :=
        hc.exists_jetPrefixPresentation_of_mem hs
      let Qe : DifferentialPolynomial E[X] stage.2.val :=
        MvPolynomial.map (Polynomial.mapRingHom iota) pres.equation
      have hρinj : Function.Injective (Polynomial.mapRingHom iota) :=
        Polynomial.map_injective iota iota.injective
      have hdegree : CoeffNatDegreeLE pres.equation (ShiftedJetHeight.height stage.1) := by
        intro u
        exact pres.natDegree_coeff_equation_le
          (ShiftedJetHeight.coeff_le stage.1) u
      have hheight : CoeffNatDegreeLE Qe (ShiftedJetHeight.height stage.1) := by
        dsimp [Qe]
        exact MvPolynomial.CoeffNatDegreeLE.map_coefficients iota pres.equation hdegree
      have hjet : jetTotalDegree Qe ≤ jetTotalDegree stage.1 := by
        dsimp [Qe]
        rw [jetTotalDegree_map_eq hρinj, hpresweight]
      have hrle : stage.2.val ≤ d := by omega
      have hKstage : stage.2.val < K := hrle.trans_lt hK
      have hbins : ∀ i, stage.2.val < i → i < K →
          (i.choose stage.2.val : E) ≠ 0 := by
        intro i hi hiK hzero
        apply hbin stage.2.val hrle i hi hiK
        apply iota.injective
        simpa only [map_natCast, map_zero] using hzero
      obtain ⟨ex, hb, he⟩ := exists_exceptional_regularPowerBatchedAgreement_sharp_of_exponent
        domain values iota Qe K k L A (jetTotalDegree stage.1) (ShiftedJetHeight.height stage.1) τ
        (hτ stage.2.val hrle) hτpos hKstage hkK hkL hLA hjet hheight
        hbins
      refine ⟨ex, fun _ ↦ ⟨hb, ?_⟩⟩
      intro z hz P hp ha hsol hsep
      let ρ : F[X] →+* E := Polynomial.eval₂RingHom iota z
      have hspecialize (Q : DifferentialPolynomial F[X] stage.2.val) :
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
  exact Certificate.exists_exceptional_powerBatchedAgreement_of_stage_bounds cert iota hc
    (fun stage ↦ regularPowerBatchedAgreementSharpBound stage.2.val n ℓ K k L A
      (jetTotalDegree stage.1) (ShiftedJetHeight.height stage.1) (τ := τ)) hstage

open Classical in
/-- An upper bound on the actual separant-chain sum descends to a base-field
exceptional set, with the same integer cap. -/
theorem line_of_stage_budget {F : Type} [Field F] {n k A d v h L cap : ℕ}
    (dom : Fin n ↪ F) (f w : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 1 v d h dom
      (fun i => powerBatchedCoordinate (ℓ := 1) fun j => (![f, w] : Fin 2 → Fin n → F) j i))
    (hd : d < k) (hkL : k ≤ L) (hLA : L ≤ A)
    (hchar : ringChar F = 0 ∨ max (k - 1) v < ringChar F)
    (hbudget : ∀ stages terminal, SeparantChain cert.Q stages terminal →
      (h : ℚ) + ∑ stage ∈ stages.toFinset,
          regularPowerBatchedAgreementSharpBound stage.2.val n 1 k k L A
        (jetTotalDegree stage.1) (ShiftedJetHeight.height stage.1) ≤ cap) :
    ∃ E : Finset F, E.card ≤ cap ∧ ∀ z ∉ E, ∀ P : F[X], P.degree < k →
      A ≤ (polynomialAgreementSet dom (fun i => f i + z * w i) P).card →
      HasExactCorrelatedPair dom f w (RingHom.id F) k z P := by
  classical
  let values : Fin 2 → Fin n → F := ![f, w]
  let ι := algebraMap F (AlgebraicClosure F)
  have hk : 0 < k := by omega
  have hjet := hchar.imp_right (fun hh => (Nat.le_max_right _ _).trans_lt hh)
  have hK := hchar.imp_right (fun hh => (Nat.le_max_left _ _).trans_lt hh)
  obtain ⟨stages,terminal,hc,E,hcard,hgood⟩ :=
    exceptional_actual_height cert ι k L (2 * k)
      (fun r _ => taylorExponentSufficient_two_mul r k) (by omega) hd le_rfl hkL hLA hjet
      (by intro r _ i hri hi
          have hn := natCast_choose_ne_zero_of_ringChar (F := F) (D := k - 1)
            (s := r) hK (i - r) (by omega)
          simpa only [Nat.sub_add_cancel hri.le] using hn)
  obtain ⟨E',hE',good⟩ := uniformExactPowerAgreement_of_extension dom values ι k A E hgood
  have bound := hbudget stages terminal hc
  refine ⟨E',hE'.trans (by exact_mod_cast hcard.trans bound),?_⟩
  intro z hz P hP hA
  have hw : powerBatchedWord (ℓ := 1) values z = fun i => f i + z * w i := by
    funext i
    simp [values,powerBatchedWord,Fin.sum_univ_two]
  exact exactCorrelatedPair_of_powerAgreement_one dom ![f, w] (RingHom.id F) z P
    (good z hz P hP (by rwa [hw]))


#print axioms exceptional_actual_height
#print axioms line_of_stage_budget
end
end ProximityGap.ActualHeightAgreement
