/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedShiftedChain
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionStage
import ArkLib.Research.ProximityGap.Frontier.CubicParentSlots

/-! # Region prices along lane 27's shifted pinned chain

* `IndexStays`: after `z` top derivatives every surviving monomial has index `b₁ + 2 b₂` at most
  `W - 2z`; `IndexStays.step` threads it through separants.
* `certificate_with_index`: `CubicParentSlots.certificate_with_height` with the index bound
  `W` of its source columns exposed.
* `stageCharge`: a second-order stage pays `topDegree v h W * (k n / A)^3`, the least of the
  bidegree degree and the region degree (`stageDegree`) over all admissible upper bounds of its
  jet degree, height and index; lower orders keep lane 27's `stageBound`.
* `certificate_exceptional_region`, `line_of_stage_budget_region`, `chain_bound_region`: lane 27's
  shifted statements with this charge; `pcostRegion` is the integer charge the kernel decides.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open ProximityGap.S16L27PinnedMca
open scoped Polynomial

noncomputable section

/-! ### The index invariant -/

/-- The index `∑ j b_j` of a differential polynomial. -/
abbrev index {R : Type*} [CommSemiring R] {d : ℕ} (Q : DifferentialPolynomial R d) : ℕ :=
  Q.weightedTotalDegree (indexWeight (d + 1))

/-- After `z` top derivatives, surviving monomials have index at most `W - 2z`. -/
def IndexStays {R : Type*} [CommSemiring R] (Q : DifferentialPolynomial R 2) (W z : ℕ) : Prop :=
  ∀ u ∈ Q.support, Finsupp.weight (indexWeight 3) u + 2 * z ≤ W

theorem IndexStays.step {R : Type*} [CommRing R] {Q : DifferentialPolynomial R 2} {W z : ℕ}
    (hs : IndexStays Q W z) (j : Fin 3) (z' : ℕ)
    (hz : z' = if j = Fin.last 2 then z + 1 else z) : IndexStays (separant Q j) W z' := by
  classical
  intro u hu
  have hu' : u + Finsupp.single (some j) 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at hu ⊢
    rw [separant, MvPolynomial.coeff_pderiv] at hu
    exact left_ne_zero_of_mul hu
  have hw : Finsupp.weight (indexWeight 3) (u + Finsupp.single (some j) 1) =
      Finsupp.weight (indexWeight 3) u + j.val := by
    rw [map_add, Finsupp.weight_single, one_smul]
    rfl
  have hh := hs _ hu'
  rw [hw] at hh
  by_cases hj : j = Fin.last 2
  · rw [if_pos hj] at hz
    subst hj
    simp only [Fin.val_last] at hh
    omega
  · rw [if_neg hj] at hz
    omega

theorem IndexStays.index_le {R : Type*} [CommSemiring R] {Q : DifferentialPolynomial R 2}
    {W z : ℕ} (hs : IndexStays Q W z) : index Q ≤ W - 2 * z := by
  unfold index MvPolynomial.weightedTotalDegree
  exact Finset.sup_le fun u hu => Nat.le_sub_of_add_le (hs u hu)

theorem index_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {d : ℕ}
    (Q : DifferentialPolynomial R d) : index (MvPolynomial.map f Q) ≤ index Q := by
  unfold index MvPolynomial.weightedTotalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset f Q)

theorem index_presentation {R : Type*} [CommSemiring R] {d : ℕ}
    {Q : DifferentialPolynomial R d} {s : Fin (d + 1)} (pres : JetPrefixPresentation Q s) :
    index pres.equation = index Q := by
  unfold index
  have h := weightedTotalDegree_rename_of_injective (w := indexWeight (d + 1))
    (P := pres.equation) (jetPrefixEmbedding s).injective
  rw [pres.rename_equation] at h
  rw [h]
  congr 1
  funext v
  cases v <;> rfl

theorem jetDerivativeWeight_eq : (jetDerivativeWeight : JetVariable 2 → ℕ) = indexWeight 3 := by
  funext v
  cases v <;> rfl

/-! ### The certificate with its index -/

open PositiveJetSlots
open private column column_injective total weight exponent from
  ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots

/-- `CubicParentSlots.certificate_with_height`, also recording that every monomial of the
certificate has index at most `W`. -/
theorem certificate_with_index {F : Type} [Field F] {D W e m n A k ν H : ℕ} (f C : ℕ → ℕ)
    (cut : ℕ → ℕ → ℕ × ℕ) (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hshape : ∀ b ≤ e, f b + 2 * b ≤ W) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ e, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → Polynomial F) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * CubicParentCertificate.rowSlots m W e f ν H cut parent <
      budget D (m * A) e H f C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ e ∧ ClassCapMixedChain.Stays cert.Q C 0 ∧
      (∀ u ∈ cert.Q.support, (cert.Q.coeff u).natDegree + totalJetDegree u ≤ H) ∧
      IndexStays cert.Q W 0 := by
  classical
  let J : Slots D (m * A) e f C ↪
      ↥(PositiveJetRank.exponents D W ((m * A + W : ℕ) : ℝ) (positiveSet e f) (by omega)) :=
    ⟨column (by omega) hshape, column_injective (by omega) hshape⟩
  have ht (s : Slots D (m * A) e f C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup, hheight⟩ := CubicParentCertificate.certificate_with_height (H := H)
    e f cut parent (by omega) hkD dom w hw
    J ht (fun s => weight hD s) hbudget (by
      change n * CubicParentCertificate.rowSlots m W e f ν H cut parent <
        ∑ s : Slots D (m * A) e f C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_, hheight, ?_⟩
  · rw [jetDegree, MvPolynomial.degreeOf_le_iff]
    intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    change s.1.val ≤ e
    omega
  · intro u hu i hi
    obtain ⟨s, rfl⟩ := hsup u hu
    change i ≤ s.1.val + 0 at hi
    rw [show totalJetDegree (J s).val = s.2.1.val from total s, Nat.add_zero]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans (hmono (by omega))
  · intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    have hmem := (PositiveJetRank.mem_exponents.mp (J s).property).1.1
    rw [Nat.mul_zero, Nat.add_zero, ← jetDerivativeWeight_eq]
    exact hmem

/-! ### The stage charge -/

/-- The region applies at jet degree `v` and index `W`. -/
def RegionOK (v W : ℕ) : Prop :=
  2 * max 1 (W - 1) ≤ PinnedJetCuts.unitCost v ∧
    (2 * max 1 (W - 1) < PinnedJetCuts.unitCost v ∨ v ≤ 2 * ((W + 1) / 2))

instance (v W : ℕ) : Decidable (RegionOK v W) := by
  unfold RegionOK
  infer_instance

/-- The degrees a second-order stage of jet degree `v`, height `h` and index `W` may pay. -/
def topDegrees (v h W : ℕ) : Set ℕ :=
  {x | ∃ v' h' W', v ≤ v' ∧ h ≤ h' ∧ W ≤ W' ∧
    (x = embeddedDegree 2 v' h' ∨ (RegionOK v' W' ∧ x = stageDegree v' h' W'))}

/-- The least admissible degree of a second-order stage. -/
def topDegree (v h W : ℕ) : ℕ := sInf (topDegrees v h W)

theorem topDegree_mem (v h W : ℕ) : topDegree v h W ∈ topDegrees v h W :=
  Nat.sInf_mem ⟨_, v, h, W, le_rfl, le_rfl, le_rfl, Or.inl rfl⟩

theorem topDegree_le_box {v h W v' h' W' : ℕ} (hv : v ≤ v') (hh : h ≤ h') (hW : W ≤ W') :
    topDegree v h W ≤ embeddedDegree 2 v' h' :=
  Nat.sInf_le ⟨v', h', W', hv, hh, hW, Or.inl rfl⟩

theorem topDegree_le_region {v h W v' h' W' : ℕ} (hv : v ≤ v') (hh : h ≤ h') (hW : W ≤ W')
    (hok : RegionOK v' W') : topDegree v h W ≤ stageDegree v' h' W' :=
  Nat.sInf_le ⟨v', h', W', hv, hh, hW, Or.inr ⟨hok, rfl⟩⟩

/-- The pinned charge of a stage of order `r`. -/
def stageCharge (r n k A v h W : ℕ) : ℚ :=
  if r = 2 then (topDegree v h W : ℚ) * price n A k ^ 3 else stageBound r n k A v h

/-! ### Certificates -/

section Certificate

universe u

variable {F E : Type u} [Field F] [Field E] {n A k ν d h : ℕ} {domain : Fin n ↪ F}

theorem escape_mono {n A k h₀ h' : ℕ} (hh : h₀ ≤ h')
    (hesc : (((n - k) / max 1 (2 * h₀) + 2 : ℕ) : ℚ) ≤ price n A k) :
    (((n - k) / max 1 (2 * h') + 2 : ℕ) : ℚ) ≤ price n A k := by
  refine le_trans ?_ hesc
  have : (n - k) / max 1 (2 * h') ≤ (n - k) / max 1 (2 * h₀) :=
    Nat.div_le_div_left (max_le_max le_rfl (by omega)) (by omega)
  exact_mod_cast Nat.add_le_add_right this 2

open Classical in
/-- A degree-one symbolic certificate gives one exceptional set: the certificate height plus the
region-aware charge of every stage of its separant chain. -/
theorem certificate_exceptional_region [IsAlgClosed E] {values : Fin 2 → Fin n → F}
    (cert : SymbolicReceivedCurve.Certificate.{0, u} A k 1 ν d h domain
      (fun i : Fin n ↦ powerBatchedCoordinate (fun t : Fin 2 ↦ values t i)))
    (iota : F →+* E) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ ν < ringChar F)
    (hbin : ∀ r ≤ d, ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (h₀ : ℕ) (hesc : (((n - k) / max 1 (2 * h₀) + 2 : ℕ) : ℚ) ≤ price n A k) :
    ∃ stages terminal, SeparantChain cert.Q stages terminal ∧
      ∃ exceptional : Finset E,
        (exceptional.card : ℚ) ≤ (h : ℚ) +
          ∑ stage ∈ stages.toFinset, stageCharge stage.2.val n k A (jetTotalDegree stage.1)
            (max (ShiftedJetHeight.height stage.1) h₀) (index stage.1) ∧
        ∀ z ∉ exceptional, ∀ P : (Polynomial E), P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          HasExactPowerAgreement domain values iota k z P := by
  classical
  obtain ⟨stages, terminal, hc⟩ := cert.exists_separantChain hchar
  have hstage : ∀ stage : SeparantStage (Polynomial F) d, ∃ exceptional : Finset E,
      stage ∈ stages →
        (exceptional.card : ℚ) ≤ stageCharge stage.2.val n k A (jetTotalDegree stage.1)
          (max (ShiftedJetHeight.height stage.1) h₀) (index stage.1) ∧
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
      have hidx : index Qe ≤ index stage.1 :=
        (index_map_le _ _).trans (index_presentation pres).le
      have hrle : stage.2.val ≤ d := by omega
      have hbins : ∀ i, stage.2.val < i → i < k → (i.choose stage.2.val : E) ≠ 0 := by
        intro i hi hik hzero
        apply hbin stage.2.val hrle i hi hik
        apply iota.injective
        simpa only [map_natCast, map_zero] using hzero
      have hesc' := escape_mono (le_max_right (ShiftedJetHeight.height stage.1) h₀) hesc
      obtain ⟨ex, hb, he⟩ : ∃ ex : Finset E,
          (ex.card : ℚ) ≤ stageCharge stage.2.val n k A (jetTotalDegree stage.1)
            (max (ShiftedJetHeight.height stage.1) h₀) (index stage.1) ∧
          ∀ z ∉ ex, ∀ P : Polynomial E, P.degree < k →
            A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
              (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
            differentialSpecialization (challengeSpecialization Qe z) P = 0 →
            differentialSpecialization
              (separant (challengeSpecialization Qe z) (Fin.last stage.2.val)) P ≠ 0 →
            HasExactPowerAgreement domain values iota k z P := by
        by_cases h2 : stage.2.val = 2
        · obtain ⟨v', h', W', hv, hh, hW, hx⟩ := topDegree_mem (jetTotalDegree stage.1)
            (max (ShiftedJetHeight.height stage.1) h₀) (index stage.1)
          have hheight' : CoeffNatDegreeLE Qe h' := fun u => (hheight u).trans hh
          have hesc'' := escape_mono ((le_max_right _ _).trans hh) hesc
          rcases hx with hx | ⟨hok, hx⟩
          · obtain ⟨ex, hb, he⟩ := regular_exceptional domain values iota Qe hk hkA hAn
              (hjet.trans hv) hheight' hbins hesc''
            refine ⟨ex, ?_, he⟩
            rw [stageCharge, if_pos h2, hx]
            simpa only [stageBound, h2] using hb
          · obtain ⟨ex, hb, he⟩ := regular_exceptional_region domain values iota h2 Qe hk hkA
              hAn (hjet.trans hv) hheight' (hidx.trans hW) hok.1 hok.2 hbins hesc''
            refine ⟨ex, ?_, he⟩
            rw [stageCharge, if_pos h2, hx]
            exact hb
        · obtain ⟨ex, hb, he⟩ := regular_exceptional domain values iota Qe hk hkA hAn hjet
            hheight hbins hesc'
          refine ⟨ex, ?_, he⟩
          rw [stageCharge, if_neg h2]
          exact hb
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
/-- The base-field line statement for a supplied cap on the region-aware chain sum. -/
theorem line_of_stage_budget_region {F : Type} [Field F] {n k A d v h cap : ℕ}
    (dom : Fin n ↪ F) (f w : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 1 v d h dom
      (fun i => powerBatchedCoordinate (ℓ := 1) fun j => (![f, w] : Fin 2 → Fin n → F) j i))
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) v < ringChar F)
    (h₀ : ℕ) (hesc : (((n - k) / max 1 (2 * h₀) + 2 : ℕ) : ℚ) ≤ price n A k)
    (hbudget : ∀ stages terminal, SeparantChain cert.Q stages terminal →
      (h : ℚ) + ∑ stage ∈ stages.toFinset,
        stageCharge stage.2.val n k A (jetTotalDegree stage.1)
          (max (ShiftedJetHeight.height stage.1) h₀) (index stage.1) ≤ cap) :
    ∃ E : Finset F, E.card ≤ cap ∧ ∀ z ∉ E, ∀ P : (Polynomial F), P.degree < k →
      A ≤ (polynomialAgreementSet dom (fun i => f i + z * w i) P).card →
      HasExactCorrelatedPair dom f w (RingHom.id F) k z P := by
  classical
  let values : Fin 2 → Fin n → F := ![f, w]
  let ι := algebraMap F (AlgebraicClosure F)
  have hjet := hchar.imp_right (fun hh => (Nat.le_max_right _ _).trans_lt hh)
  have hK := hchar.imp_right (fun hh => (Nat.le_max_left _ _).trans_lt hh)
  obtain ⟨stages, terminal, hc, E, hcard, hgood⟩ :=
    certificate_exceptional_region cert ι hk hkA hAn hjet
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

/-! ### The chain charge -/

/-- The integer charge of a top stage with jet degree `t`, height `h` and index `w`. -/
def chargeNat (t h w : ℕ) : ℕ :=
  if RegionOK t w then min (embeddedDegree 2 t h) (stageDegree t h w) else embeddedDegree 2 t h

/-- The integer region-aware pinned charge with shifted top heights and indices. -/
def pcostRegion (Rc H W v e z : ℕ) (C : ℕ → ℕ) : ℕ :=
  (∑ i ∈ range e, chargeNat (C (i + z) - (i + z)) (H - (i + z)) (W - 2 * (i + z)) * Rc ^ 3) +
    ∑ t ∈ range (v + 1), (embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)

theorem topDegree_le_chargeNat {v h W t h' w : ℕ} (hv : v ≤ t) (hh : h ≤ h') (hW : W ≤ w) :
    topDegree v h W ≤ chargeNat t h' w := by
  unfold chargeNat
  split_ifs with hok
  · exact le_min (topDegree_le_box hv hh hW) (topDegree_le_region hv hh hW hok)
  · exact topDegree_le_box hv hh hW

open Classical in
/-- The region-aware chain charge with the scalar height and the index retained through
differentiation. -/
theorem chain_bound_region {R : Type*} [CommRing R]
    {Q term : DifferentialPolynomial (Polynomial R) 2}
    {stages : List (SeparantStage (Polynomial R) 2)}
    (hc : SeparantChain Q stages term) {n k A H W h₀ Rc E : ℕ} (hR : price n A k ≤ Rc)
    (hh₀ : h₀ + E ≤ H) :
    ∀ (C : ℕ → ℕ) (v e z : ℕ), jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      ClassCapMixedChain.Stays Q C z → ShiftedJetHeight.Stays Q H z → IndexStays Q W z →
      e + z ≤ E →
      ∑ s ∈ stages.toFinset, stageCharge s.2.val n k A (jetTotalDegree s.1)
        (max (ShiftedJetHeight.height s.1) h₀) (index s.1) ≤
          (pcostRegion Rc H W v e z C : ℚ) := by
  induction hc with
  | terminal =>
    intro C v e z _ _ _ _ _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro C v e z hv he hs hh hi hz
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hmax : max (ShiftedJetHeight.height Q) h₀ ≤ H - z :=
      max_le hh.height_le (by omega)
    have hRc : (0 : ℚ) ≤ price n A k := by unfold price; positivity
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w + 1 := ⟨e - 1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih C v e (z + 1) (by omega) hsep (hs.step _ _ (by simp))
        (hh.step _ (by omega)) (hi.step _ _ (by simp)) (by omega)
      have hv' : jetTotalDegree Q ≤ C z - z := (jetTotalDegree_le_iff Q _).mpr
        fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega))
      have top : stageCharge (Fin.last 2).val n k A (jetTotalDegree Q)
          (max (ShiftedJetHeight.height Q) h₀) (index Q) ≤
          ((chargeNat (C z - z) (H - z) (W - 2 * z) * Rc ^ 3 : ℕ) : ℚ) := by
        rw [stageCharge, if_pos (by simp), Nat.cast_mul, Nat.cast_pow]
        apply mul_le_mul (by exact_mod_cast topDegree_le_chargeNat hv' hmax hi.index_le)
          (pow_le_pow_left₀ hRc hR 3) (pow_nonneg hRc 3) (Nat.cast_nonneg _)
      have hstep : chargeNat (C z - z) (H - z) (W - 2 * z) * Rc ^ 3 +
          pcostRegion Rc H W v e (z + 1) C ≤ pcostRegion Rc H W (v + 1) (e + 1) z C := by
        unfold pcostRegion
        rw [sum_range_succ' (fun i => chargeNat (C (i + z) - (i + z)) (H - (i + z))
            (W - 2 * (i + z)) * Rc ^ 3),
          sum_range_succ (fun t : ℕ => embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)
            (v + 1)]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
        omega
      exact (add_le_add top tail_le).trans (by exact_mod_cast hstep)
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih C v e z (by omega)
        ((jetDegree_separant_le Q j (Fin.last 2)).trans he)
        (hs.step _ _ (by rw [ite_eq_right hj'])) (hh.step _ (by omega))
        (hi.step _ _ (by rw [if_neg hj'])) hz
      have low : stageCharge j.val n k A (jetTotalDegree Q)
          (max (ShiftedJetHeight.height Q) h₀) (index Q) ≤
          ((embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 : ℕ) : ℚ) := by
        rw [stageCharge, if_neg (by omega)]
        refine (stageBound_le_height j.val n k A hv (hmax.trans (Nat.sub_le H z)) hR).trans ?_
        apply Nat.cast_le.mpr
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
        · rw [h0]
          simp
        · rw [h1]
          exact Nat.le_add_left _ _
      have hstep : embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 +
          pcostRegion Rc H W v e z C = pcostRegion Rc H W (v + 1) e z C := by
        simp only [pcostRegion, sum_range_succ
          (fun t : ℕ => embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2) (v + 1)]
        omega
      exact (add_le_add low tail_le).trans (by exact_mod_cast hstep.le)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.certificate_with_index
#print axioms ProximityGap.S16L30Region.certificate_exceptional_region
#print axioms ProximityGap.S16L30Region.line_of_stage_budget_region
#print axioms ProximityGap.S16L30Region.chain_bound_region
