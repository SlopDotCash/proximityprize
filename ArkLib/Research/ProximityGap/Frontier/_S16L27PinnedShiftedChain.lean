/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaChain
import ArkLib.Research.ProximityGap.Frontier.ShiftedJetHeight

/-! # Pinned stage charges at each stage's actual scalar height

`certificate_exceptional_shifted` and `line_of_stage_budget_shifted` charge every stage at
`max (height stage) h₀` instead of the certificate height; the floor `h₀` keeps the escape
condition. `chain_bound_shifted` threads `ShiftedJetHeight.Stays` through the separant chain, so
a top-jet stage at counter `z` is charged at height `H - z`, following `ShiftedHeightChain`.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedMca

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open scoped Polynomial

noncomputable section

section Certificate

universe u

variable {F E : Type u} [Field F] [Field E] {n A k ν d h : ℕ} {domain : Fin n ↪ F}

open Classical in
/-- A degree-one symbolic certificate gives one pinned exceptional set: the certificate height
plus the pinned bound of every stage of its separant chain. -/
theorem certificate_exceptional_shifted [IsAlgClosed E] {values : Fin 2 → Fin n → F}
    (cert : SymbolicReceivedCurve.Certificate.{0, u} A k 1 ν d h domain
      (fun i : Fin n ↦ powerBatchedCoordinate (fun t : Fin 2 ↦ values t i)))
    (iota : F →+* E) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ ν < ringChar F)
    (hbin : ∀ r ≤ d, ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (h₀ : ℕ) (hesc : (((n - k) / max 1 (2 * h₀) + 2 : ℕ) : ℚ) ≤ price n A k) :
    ∃ stages terminal, SeparantChain cert.Q stages terminal ∧
      ∃ exceptional : Finset E,
        (exceptional.card : ℚ) ≤ (h : ℚ) +
          ∑ stage ∈ stages.toFinset, stageBound stage.2.val n k A (jetTotalDegree stage.1)
            (max (ShiftedJetHeight.height stage.1) h₀) ∧
        ∀ z ∉ exceptional, ∀ P : (Polynomial E), P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          HasExactPowerAgreement domain values iota k z P := by
  classical
  obtain ⟨stages, terminal, hc⟩ := cert.exists_separantChain hchar
  have hstage : ∀ stage : SeparantStage (Polynomial F) d, ∃ exceptional : Finset E,
      stage ∈ stages →
        (exceptional.card : ℚ) ≤ stageBound stage.2.val n k A (jetTotalDegree stage.1)
          (max (ShiftedJetHeight.height stage.1) h₀) ∧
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
      have hdegree : CoeffNatDegreeLE pres.equation
          (max (ShiftedJetHeight.height stage.1) h₀) := by
        intro u
        exact (pres.natDegree_coeff_equation_le (ShiftedJetHeight.coeff_le stage.1) u).trans
          (le_max_left _ _)
      have hheight : CoeffNatDegreeLE Qe (max (ShiftedJetHeight.height stage.1) h₀) := by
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
      have hesc' : (((n - k) / max 1 (2 * max (ShiftedJetHeight.height stage.1) h₀) + 2 : ℕ) : ℚ)
          ≤ price n A k := by
        refine le_trans ?_ hesc
        have : (n - k) / max 1 (2 * max (ShiftedJetHeight.height stage.1) h₀) ≤
            (n - k) / max 1 (2 * h₀) :=
          Nat.div_le_div_left (max_le_max le_rfl (by omega)) (by omega)
        exact_mod_cast Nat.add_le_add_right this 2
      obtain ⟨ex, hb, he⟩ := regular_exceptional domain values iota Qe hk hkA hAn hjet hheight
        hbins hesc'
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
theorem line_of_stage_budget_shifted {F : Type} [Field F] {n k A d v h cap : ℕ}
    (dom : Fin n ↪ F) (f w : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 1 v d h dom
      (fun i => powerBatchedCoordinate (ℓ := 1) fun j => (![f, w] : Fin 2 → Fin n → F) j i))
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) v < ringChar F)
    (h₀ : ℕ) (hesc : (((n - k) / max 1 (2 * h₀) + 2 : ℕ) : ℚ) ≤ price n A k)
    (hbudget : ∀ stages terminal, SeparantChain cert.Q stages terminal →
      (h : ℚ) + ∑ stage ∈ stages.toFinset,
        stageBound stage.2.val n k A (jetTotalDegree stage.1)
          (max (ShiftedJetHeight.height stage.1) h₀) ≤ cap) :
    ∃ E : Finset F, E.card ≤ cap ∧ ∀ z ∉ E, ∀ P : (Polynomial F), P.degree < k →
      A ≤ (polynomialAgreementSet dom (fun i => f i + z * w i) P).card →
      HasExactCorrelatedPair dom f w (RingHom.id F) k z P := by
  classical
  let values : Fin 2 → Fin n → F := ![f, w]
  let ι := algebraMap F (AlgebraicClosure F)
  have hjet := hchar.imp_right (fun hh => (Nat.le_max_right _ _).trans_lt hh)
  have hK := hchar.imp_right (fun hh => (Nat.le_max_left _ _).trans_lt hh)
  obtain ⟨stages, terminal, hc, E, hcard, hgood⟩ :=
    certificate_exceptional_shifted cert ι hk hkA hAn hjet
      (by intro r _ i hri hi
          have hn := natCast_choose_ne_zero_of_ringChar (F := F) (D := k - 1) (s := r) hK (i - r)
            (by omega)
          simpa only [Nat.sub_add_cancel hri.le] using hn) h₀ hesc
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

theorem embeddedDegree_mono_height (r t : ℕ) {h h' : ℕ} (hh : h ≤ h') :
    embeddedDegree r t h ≤ embeddedDegree r t h' := by
  unfold embeddedDegree
  gcongr

theorem stageBound_le_height (r n k A : ℕ) {t t' h h' Rc : ℕ} (ht : t ≤ t') (hh : h ≤ h')
    (hR : price n A k ≤ Rc) :
    stageBound r n k A t h ≤ ((embeddedDegree r t' h' * Rc ^ (r + 1) : ℕ) : ℚ) := by
  refine (stageBound_le r n k A ht hR).trans ?_
  exact_mod_cast Nat.mul_le_mul_right _ (embeddedDegree_mono_height r t' hh)

/-- The integer pinned charge with shifted top heights. -/
def pcostShifted (Rc H v e z : ℕ) (C : ℕ → ℕ) : ℕ :=
  (∑ i ∈ range e, embeddedDegree 2 (C (i + z) - (i + z)) (H - (i + z)) * Rc ^ 3) +
    ∑ t ∈ range (v + 1), (embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)

open Classical in
/-- The pinned chain charge with the scalar height retained through differentiation. -/
theorem chain_bound_shifted {R : Type*} [CommRing R]
    {Q term : DifferentialPolynomial (Polynomial R) 2} {stages : List (SeparantStage (Polynomial R) 2)}
    (hc : SeparantChain Q stages term) {n k A H h₀ Rc E : ℕ} (hR : price n A k ≤ Rc)
    (hh₀ : h₀ + E ≤ H) :
    ∀ (C : ℕ → ℕ) (v e z : ℕ), jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      ClassCapMixedChain.Stays Q C z → ShiftedJetHeight.Stays Q H z → e + z ≤ E →
      ∑ s ∈ stages.toFinset, stageBound s.2.val n k A (jetTotalDegree s.1)
        (max (ShiftedJetHeight.height s.1) h₀) ≤ (pcostShifted Rc H v e z C : ℚ) := by
  induction hc with
  | terminal =>
    intro C v e z _ _ _ _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro C v e z hv he hs hh hz
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hmax : max (ShiftedJetHeight.height Q) h₀ ≤ H - z :=
      max_le hh.height_le (by omega)
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w + 1 := ⟨e - 1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih C v e (z + 1) (by omega) hsep (hs.step _ _ (by simp))
        (hh.step _ (by omega)) (by omega)
      have hv' : jetTotalDegree Q ≤ C z - z := (jetTotalDegree_le_iff Q _).mpr
        fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega))
      have top := stageBound_le_height (Fin.last 2).val n k A hv' hmax hR
      have hstep : embeddedDegree 2 (C z - z) (H - z) * Rc ^ 3 + pcostShifted Rc H v e (z + 1) C ≤
          pcostShifted Rc H (v + 1) (e + 1) z C := by
        unfold pcostShifted
        rw [sum_range_succ' (fun i => embeddedDegree 2 (C (i + z) - (i + z)) (H - (i + z)) * Rc ^ 3),
          sum_range_succ (fun t : ℕ => embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)
            (v + 1)]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
        omega
      exact (add_le_add top tail_le).trans (by exact_mod_cast hstep)
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih C v e z (by omega)
        ((jetDegree_separant_le Q j (Fin.last 2)).trans he)
        (hs.step _ _ (by rw [ite_eq_right hj'])) (hh.step _ (by omega)) hz
      have low : stageBound j.val n k A (jetTotalDegree Q) (max (ShiftedJetHeight.height Q) h₀) ≤
          ((embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 : ℕ) : ℚ) := by
        refine (stageBound_le_height j.val n k A hv (hmax.trans (Nat.sub_le H z)) hR).trans ?_
        apply Nat.cast_le.mpr
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
        · rw [h0]
          simp
        · rw [h1]
          exact Nat.le_add_left _ _
      have hstep : embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 +
          pcostShifted Rc H v e z C = pcostShifted Rc H (v + 1) e z C := by
        simp only [pcostShifted, sum_range_succ
          (fun t : ℕ => embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2) (v + 1)]
        omega
      exact (add_le_add low tail_le).trans (by exact_mod_cast hstep.le)

end ProximityGap.S16L27PinnedMca

#print axioms ProximityGap.S16L27PinnedMca.certificate_exceptional_shifted
#print axioms ProximityGap.S16L27PinnedMca.line_of_stage_budget_shifted
#print axioms ProximityGap.S16L27PinnedMca.chain_bound_shifted
