/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicTop
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionChain

/-! # One cubic charge along the separant chain (step 1d)

The top stages of a separant chain form a prefix: the chain's jets never increase, so once it
leaves the top jet it never returns. They are the iterated top separants `topSep Q i`. The witness
reached by `SeparantChain.exists_regular_stage` at a top stage solves every earlier top stage, so
`top_card_le` applies to all top stages together at one centre.

* `exists_regular_stage_prefix`: the regular stage of a witness, with the prefix of top stages it
  solves.
* `certificate_exceptional_onecubic`: one exceptional set of size
  `h + D R³ + (e - 1) D R² + Σ_{lower stages} stageBound`.
* `chain_bound_low`, `pcostOne`, `line_onecubic`: the integer charge and the base-field line
  statement the constants files decide.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open ProximityGap.S16L27PinnedMca
open scoped Polynomial

noncomputable section

/-! ### Iterated top separants -/

section TopSep

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- The `i`-th iterated separant in the top jet. -/
def topSep (Q : DifferentialPolynomial R d) (i : ℕ) : DifferentialPolynomial R d :=
  (fun q => separant q (Fin.last d))^[i] Q

theorem topSep_zero (Q : DifferentialPolynomial R d) : topSep Q 0 = Q := rfl

theorem topSep_succ (Q : DifferentialPolynomial R d) (i : ℕ) :
    topSep Q (i + 1) = separant (topSep Q i) (Fin.last d) :=
  Function.iterate_succ_apply' _ _ _

theorem topSep_separant (Q : DifferentialPolynomial R d) (i : ℕ) :
    topSep (separant Q (Fin.last d)) i = topSep Q (i + 1) :=
  (Function.iterate_succ_apply _ _ _).symm

theorem jetDegree_topSep_le (Q : DifferentialPolynomial R d) (i : ℕ) :
    jetDegree (topSep Q i) (Fin.last d) ≤ jetDegree Q (Fin.last d) - i := by
  induction i with
  | zero => simp [topSep_zero]
  | succ i ih =>
    rw [topSep_succ]
    exact (jetDegree_separant_le_sub_one _ _).trans (by omega)

theorem jetTotalDegree_topSep_le (Q : DifferentialPolynomial R d) (i : ℕ) :
    jetTotalDegree (topSep Q i) ≤ jetTotalDegree Q := by
  induction i with
  | zero => simp [topSep_zero]
  | succ i ih =>
    rw [topSep_succ]
    exact (separant_total_le _ _).trans ((Nat.sub_le _ _).trans ih)

theorem natDegree_coeff_topSep_le {Q : DifferentialPolynomial (Polynomial R) d} {h : ℕ}
    (hQ : ∀ u, (Q.coeff u).natDegree ≤ h) (i : ℕ) (u : JetVariable d →₀ ℕ) :
    ((topSep Q i).coeff u).natDegree ≤ h := by
  induction i generalizing u with
  | zero => exact hQ u
  | succ i ih =>
    rw [topSep_succ]
    exact natDegree_coeff_separant_le _ ih u

theorem IndexStays.topSep {R : Type*} [CommRing R] {Q : DifferentialPolynomial R 2} {W : ℕ}
    (hs : IndexStays Q W 0) (i : ℕ) : IndexStays (S16L30Region.topSep Q i) W i := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [S16L30Region.topSep_succ]
    exact ih.step _ _ (by simp)

/-- The regular stage reached by a witness. If it is a top stage, it is `topSep Q i` and the
witness solves `topSep Q j` for every `j ≤ i`. -/
theorem exists_regular_stage_prefix {E : Type*} [CommSemiring E] (φ : R →+* E)
    {Q terminal : DifferentialPolynomial R d} {stages : List (SeparantStage R d)}
    (hc : SeparantChain Q stages terminal) {P : Polynomial E}
    (hroot : differentialSpecialization (MvPolynomial.map φ Q) P = 0)
    (hterminal : differentialSpecialization (MvPolynomial.map φ terminal) P ≠ 0) :
    ∃ stage ∈ stages,
      differentialSpecialization (MvPolynomial.map φ stage.1) P = 0 ∧
      differentialSpecialization (separant (MvPolynomial.map φ stage.1) stage.2) P ≠ 0 ∧
      (stage.2 = Fin.last d → ∃ i, stage.1 = topSep Q i ∧
        ∀ j ≤ i, differentialSpecialization (MvPolynomial.map φ (topSep Q j)) P = 0) := by
  induction hc with
  | terminal => exact (hterminal hroot).elim
  | @active Q tail terminal j hne hhighest next ih =>
      have hpw := (SeparantChain.active j hne hhighest next).pairwise_stages
      by_cases hnext : differentialSpecialization (MvPolynomial.map φ (separant Q j)) P = 0
      · obtain ⟨stage, hstage, hs, hsep, htop⟩ := ih hnext hterminal
        refine ⟨stage, List.mem_cons_of_mem _ hstage, hs, hsep, fun hl => ?_⟩
        obtain ⟨i, hi, hall⟩ := htop hl
        have hj : j = Fin.last d := by
          have h2 := ((List.pairwise_cons.mp hpw).1 stage hstage).2
          rw [hl] at h2
          exact le_antisymm (Fin.le_last j) h2
        subst hj
        refine ⟨i + 1, by rw [hi, topSep_separant], fun l hl' => ?_⟩
        rcases l with _ | l
        · exact hroot
        · rw [← topSep_separant]
          exact hall l (by omega)
      · refine ⟨(Q, j), List.mem_cons_self, hroot, by rwa [← map_separant],
          fun _ => ⟨0, rfl, fun l hl => ?_⟩⟩
        rw [Nat.le_zero.mp hl]
        exact hroot

/-- A top stage of a chain is `topSep Q i` with `i` below the top jet degree of `Q`. -/
theorem lt_of_topSep_mem {Q terminal : DifferentialPolynomial R d}
    {stages : List (SeparantStage R d)} (hc : SeparantChain Q stages terminal) {i : ℕ}
    (hmem : (topSep Q i, Fin.last d) ∈ stages) : i < jetDegree Q (Fin.last d) := by
  have hpos : 0 < jetDegree (topSep Q i) (Fin.last d) :=
    (isHighestActiveJet_of_highestActiveJet_eq_some (hc.highestActiveJet_eq_of_mem hmem)).1
  have hle := jetDegree_topSep_le Q i
  omega

end TopSep

/-! ### The exceptional set -/

/-- The charge of a lower stage; top stages are paid by `top_card_le`. -/
def lowCharge {R : Type*} [CommSemiring R] (stage : SeparantStage R 2) (n k A h : ℕ) : ℚ :=
  if stage.2.val = 2 then 0 else stageBound stage.2.val n k A (jetTotalDegree stage.1) h

/-- The top-stage charge: the region degree once at the cubic price, and once per later top stage
at the square of the price. -/
def topCharge (n k A v h W e : ℕ) : ℚ :=
  (stageDegree v h W : ℚ) * price n A k ^ 3 +
    ((e - 1 : ℕ) : ℚ) * (stageDegree v h W : ℚ) * price n A k ^ 2

section Certificate

universe u

variable {F E : Type u} [Field F] [Field E] {n A k ν h : ℕ} {domain : Fin n ↪ F}

open Classical in
/-- A degree-one symbolic certificate of index `W` with top jet degree at most `e` gives one
exceptional set: the certificate height, the joint top-stage charge, and lane 27's charge of every
lower stage. -/
theorem certificate_exceptional_onecubic [IsAlgClosed E] {values : Fin 2 → Fin n → F}
    (cert : SymbolicReceivedCurve.Certificate.{0, u} A k 1 ν 2 h domain
      (fun i : Fin n ↦ powerBatchedCoordinate (fun t : Fin 2 ↦ values t i)))
    (iota : F →+* E) (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ ν < ringChar F)
    (hbin : ∀ r ≤ 2, ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    {e W : ℕ} (he : jetDegree cert.Q (Fin.last 2) ≤ e) (hidx : IndexStays cert.Q W 0)
    (hreg : RegionOK ν W)
    (hesc : (((n - k) / max 1 (2 * h) + 2 : ℕ) : ℚ) ≤ price n A k) :
    ∃ stages terminal, SeparantChain cert.Q stages terminal ∧
      ∃ exceptional : Finset E,
        (exceptional.card : ℚ) ≤ (h : ℚ) + topCharge n k A ν h W e +
          ∑ stage ∈ stages.toFinset, lowCharge stage n k A h ∧
        ∀ z ∉ exceptional, ∀ P : (Polynomial E), P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          HasExactPowerAgreement domain values iota k z P := by
  classical
  obtain ⟨stages, terminal, hc⟩ := cert.exists_separantChain hchar
  have hρinj : Function.Injective (Polynomial.mapRingHom iota) :=
    Polynomial.map_injective iota iota.injective
  have hspecialize (z : E) {r : ℕ} (Q : DifferentialPolynomial (Polynomial F) r) :
      MvPolynomial.map (Polynomial.eval₂RingHom iota z) Q =
        challengeSpecialization (MvPolynomial.map (Polynomial.mapRingHom iota) Q) z := by
    unfold challengeSpecialization
    have hcomp : (Polynomial.aeval z).toRingHom.comp (Polynomial.mapRingHom iota) =
        Polynomial.eval₂RingHom iota z := by
      apply Polynomial.ringHom_ext
      · intro a
        simp
      · simp
    rw [MvPolynomial.map_map, hcomp]
  have hbinE : ∀ r ≤ 2, ∀ i, r < i → i < k → (i.choose r : E) ≠ 0 := by
    intro r hr i hi hik hzero
    apply hbin r hr i hi hik
    apply iota.injective
    simpa only [map_natCast, map_zero] using hzero
  -- Lower stages.
  have hstage : ∀ stage : SeparantStage (Polynomial F) 2, ∃ exceptional : Finset E,
      stage ∈ stages →
        (exceptional.card : ℚ) ≤ lowCharge stage n k A h ∧
        (stage.2.val ≠ 2 → ∀ z ∉ exceptional, ∀ P : (Polynomial E), P.degree < k →
          A ≤ (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
            (powerBatchedWord (fun t i ↦ iota (values t i)) z) P).card →
          differentialSpecialization (MvPolynomial.map (Polynomial.eval₂RingHom iota z) stage.1)
            P = 0 →
          differentialSpecialization
            (separant (MvPolynomial.map (Polynomial.eval₂RingHom iota z) stage.1) stage.2) P ≠ 0 →
          HasExactPowerAgreement domain values iota k z P) := by
    intro stage
    by_cases hs : stage ∈ stages
    · by_cases h2 : stage.2.val = 2
      · exact ⟨∅, fun _ => ⟨by simp [lowCharge, h2], fun h2' => (h2' h2).elim⟩⟩
      obtain ⟨pres, _, hpresweight, _⟩ := hc.exists_jetPrefixPresentation_of_mem hs
      let Qe : DifferentialPolynomial (Polynomial E) stage.2.val :=
        MvPolynomial.map (Polynomial.mapRingHom iota) pres.equation
      have hheight : CoeffNatDegreeLE Qe h :=
        MvPolynomial.CoeffNatDegreeLE.map_coefficients iota pres.equation
          (pres.natDegree_coeff_equation_le
            (hc.natDegree_coeff_le_of_mem cert.challengeDegree_le hs))
      have hjet : jetTotalDegree Qe ≤ jetTotalDegree stage.1 := by
        dsimp [Qe]
        rw [jetTotalDegree_map_eq hρinj, hpresweight]
      obtain ⟨ex, hb, hex⟩ := regular_exceptional domain values iota Qe hk hkA hAn hjet
        hheight (hbinE stage.2.val (by omega)) hesc
      refine ⟨ex, fun _ => ⟨by rw [lowCharge, if_neg h2]; exact hb, fun _ => ?_⟩⟩
      intro z hz P hp ha hsol hsep
      have hsol' : differentialSpecialization (challengeSpecialization Qe z) P = 0 := by
        rw [← hspecialize z pres.equation]
        exact (pres.map (Polynomial.eval₂RingHom iota z)).differentialSpecialization_equation P ▸
          hsol
      have hsep' : differentialSpecialization
          (separant (challengeSpecialization Qe z) (Fin.last stage.2.val)) P ≠ 0 := by
        rw [← hspecialize z pres.equation]
        exact (pres.map
          (Polynomial.eval₂RingHom iota z)).differentialSpecialization_separant_equation P ▸ hsep
      exact hex z hz P hp ha hsol' hsep'
    · exact ⟨∅, fun hmem ↦ (hs hmem).elim⟩
  choose lowEx hlowEx using hstage
  -- Top stages.
  let G : ℕ → DifferentialPolynomial (Polynomial E) 2 := fun j =>
    MvPolynomial.map (Polynomial.mapRingHom iota) (topSep cert.Q j)
  have hG : ∀ j, G (j + 1) = separant (G j) (Fin.last 2) := fun j => by
    simp only [G, topSep_succ, map_separant]
  have hGjet : ∀ j, jetTotalDegree (G j) ≤ ν := fun j => by
    simp only [G]
    rw [jetTotalDegree_map_eq hρinj]
    exact (jetTotalDegree_topSep_le _ j).trans cert.jetTotalDegree_le
  have hGheight : ∀ j, CoeffNatDegreeLE (G j) h := fun j =>
    MvPolynomial.CoeffNatDegreeLE.map_coefficients iota _
      (natDegree_coeff_topSep_le cert.challengeDegree_le j)
  have hGidx : ∀ j, (G j).weightedTotalDegree (indexWeight 3) ≤ W := fun j =>
    (index_map_le _ _).trans ((hidx.topSep j).index_le.trans (Nat.sub_le _ _))
  have hfin : ∀ i, (topBad domain values iota G k A i).Finite := by
    intro i
    obtain ⟨ex, _, hex⟩ := regular_exceptional domain values iota (G i) hk hkA hAn (hGjet i)
      (hGheight i) (hbinE 2 le_rfl) hesc
    refine ex.finite_toSet.subset ?_
    intro z hz
    by_contra hzex
    obtain ⟨P, hp, ha, hall, hsep, hnot⟩ := hz
    exact hnot (hex z hzex P hp ha (hall i le_rfl) hsep)
  let S : ℕ → Finset E := fun i => (hfin i).toFinset
  have hS : ∀ i < e, ↑(S i) ⊆ topBad domain values iota G k A i := fun i _ => by
    simp [S]
  have htop := top_card_le domain values iota G hG hk hkA hAn (fun j _ => hGjet j)
    (fun j _ => hGheight j) (fun j _ => hGidx j) hreg.1 hreg.2 (hbinE 2 le_rfl) hesc S hS
  -- The terminal obstruction.
  obtain ⟨obstruction, hobne, hobdeg, hobcover⟩ :=
    hc.exists_terminal_obstruction cert.challengeDegree_le
  have hmapne : obstruction.map iota ≠ 0 := (Polynomial.map_ne_zero_iff iota.injective).mpr hobne
  let base : Finset E := (obstruction.map iota).roots.toFinset
  have hbase : base.card ≤ h :=
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
      (Polynomial.natDegree_map_le.trans hobdeg)
  let topEx : Finset E := (range e).biUnion S
  refine ⟨stages, terminal, hc, base ∪ topEx ∪ stages.toFinset.biUnion lowEx, ?_, ?_⟩
  · calc ((base ∪ topEx ∪ stages.toFinset.biUnion lowEx).card : ℚ)
        ≤ (base.card : ℚ) + (topEx.card : ℚ) + ((stages.toFinset.biUnion lowEx).card : ℚ) := by
          have h1 := card_union_le (base ∪ topEx) (stages.toFinset.biUnion lowEx)
          have h2 := card_union_le base topEx
          exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
      _ ≤ (h : ℚ) + topCharge n k A ν h W e +
          ∑ stage ∈ stages.toFinset, lowCharge stage n k A h := by
          refine add_le_add (add_le_add (by exact_mod_cast hbase) ?_) ?_
          · refine le_trans ?_ htop
            exact_mod_cast (card_biUnion_le (s := range e) (t := S)).trans
              (by rw [← Nat.cast_le (α := ℚ), Nat.cast_sum])
          · refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
            rw [Nat.cast_sum]
            exact sum_le_sum fun stage hs => (hlowEx stage (List.mem_toFinset.mp hs)).1
  · intro z hz P hp ha
    by_contra hnot
    have hzbase : z ∉ base := fun hm ↦ hz (mem_union_left _ (mem_union_left _ hm))
    have hobs : obstruction.eval₂ iota z ≠ 0 := fun heval ↦ hzbase <| Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hmapne).mpr (by rwa [Polynomial.IsRoot, Polynomial.eval_map])
    have hroot := (cert.specialization_sound (E := E) iota z).2.2
      (polynomialAgreementSet (domain.trans ⟨iota, iota.injective⟩)
        (powerBatchedWord (fun t i ↦ iota (values t i)) z) P) P hp ha (by
          intro i hi
          simpa [eval₂_powerBatchedCoordinate_eq_powerBatchedWord] using hi)
    obtain ⟨stage, hs, hsol, hsep, htopc⟩ :=
      exists_regular_stage_prefix _ hc hroot (hobcover iota z hobs P)
    by_cases h2 : stage.2 = Fin.last 2
    · obtain ⟨i, hi, hall⟩ := htopc h2
      have hmem : (topSep cert.Q i, Fin.last 2) ∈ stages := by
        rw [← hi, ← h2]
        exact hs
      have hie : i < e := (lt_of_topSep_mem hc hmem).trans_le he
      have hbad : z ∈ topBad domain values iota G k A i := by
        refine ⟨P, hp, ha, fun j hj => ?_, ?_, hnot⟩
        · rw [← hspecialize z]
          exact hall j hj
        · rw [← hspecialize z, ← hi, ← h2]
          exact hsep
      apply hz
      refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hie, ?_⟩))
      simpa [S] using hbad
    · have h2' : stage.2.val ≠ 2 := fun hv => h2 (Fin.ext (by simpa using hv))
      exact hnot ((hlowEx stage hs).2 h2' z (fun hm => hz (mem_union_right _
        (mem_biUnion.mpr ⟨stage, List.mem_toFinset.mpr hs, hm⟩))) P hp ha hsol hsep)

end Certificate

/-! ### The integer charge -/

/-- The integer charge with one cubic top charge. -/
def pcostOne (Rc H W v e : ℕ) : ℕ :=
  H + stageDegree v H W * Rc ^ 3 + (e - 1) * stageDegree v H W * Rc ^ 2 +
    ∑ t ∈ range (v + 1), (embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)

open Classical in
/-- Lower stages pay at most one lane-27 charge per total jet degree. -/
theorem chain_bound_low {R : Type*} [CommRing R]
    {Q term : DifferentialPolynomial (Polynomial R) 2}
    {stages : List (SeparantStage (Polynomial R) 2)}
    (hc : SeparantChain Q stages term) {n k A H Rc : ℕ} (hR : price n A k ≤ Rc) :
    ∀ v, jetTotalDegree Q ≤ v →
      ∑ s ∈ stages.toFinset, lowCharge s n k A H ≤
        ((∑ t ∈ range (v + 1), (embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2) : ℕ) :
          ℚ) := by
  induction hc with
  | terminal =>
    intro v _
    simp only [List.toFinset_nil, sum_empty]
    exact Nat.cast_nonneg _
  | @active Q tail term j _ hj next ih =>
    intro v hv
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have tail_le := ih v (by omega)
    have head : lowCharge (Q, j) n k A H ≤
        ((embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 : ℕ) : ℚ) := by
      unfold lowCharge
      split_ifs with h2
      · exact Nat.cast_nonneg _
      · have h2' : j.val ≠ 2 := h2
        refine (stageBound_le_height j.val n k A hv le_rfl hR).trans ?_
        apply Nat.cast_le.mpr
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
        · rw [h0]
          simp
        · rw [h1]
          exact Nat.le_add_left _ _
    rw [sum_range_succ _ (v + 1), Nat.cast_add, add_comm (((∑ t ∈ range (v + 1), _ : ℕ)) : ℚ)]
    exact add_le_add head tail_le

open Classical in
/-- The base-field line statement at the integer charge `pcostOne`. -/
theorem line_onecubic {F : Type} [Field F] {n k A v H W e Rc : ℕ}
    (dom : Fin n ↪ F) (f w : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 1 v 2 H dom
      (fun i => powerBatchedCoordinate (ℓ := 1) fun j => (![f, w] : Fin 2 → Fin n → F) j i))
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) v < ringChar F)
    (he : jetDegree cert.Q (Fin.last 2) ≤ e) (hidx : IndexStays cert.Q W 0)
    (hreg : RegionOK v W)
    (hesc : (((n - k) / max 1 (2 * H) + 2 : ℕ) : ℚ) ≤ price n A k) (hR : price n A k ≤ Rc) :
    ∃ E : Finset F, E.card ≤ pcostOne Rc H W v e ∧ ∀ z ∉ E, ∀ P : (Polynomial F), P.degree < k →
      A ≤ (polynomialAgreementSet dom (fun i => f i + z * w i) P).card →
      HasExactCorrelatedPair dom f w (RingHom.id F) k z P := by
  classical
  let values : Fin 2 → Fin n → F := ![f, w]
  let ι := algebraMap F (AlgebraicClosure F)
  have hjet := hchar.imp_right (fun hh => (Nat.le_max_right _ _).trans_lt hh)
  have hK := hchar.imp_right (fun hh => (Nat.le_max_left _ _).trans_lt hh)
  obtain ⟨stages, terminal, hc, E, hcard, hgood⟩ :=
    certificate_exceptional_onecubic cert ι hk hkA hAn hjet
      (by intro r _ i hri hi
          have hn := natCast_choose_ne_zero_of_ringChar (F := F) (D := k - 1) (s := r) hK (i - r)
            (by omega)
          simpa only [Nat.sub_add_cancel hri.le] using hn) he hidx hreg hesc
  obtain ⟨E', hE', good⟩ := uniformExactPowerAgreement_of_extension dom values ι k A E hgood
  have hR0 : (0 : ℚ) ≤ price n A k := (zero_le_one.trans (price_one_le hk hkA hAn))
  have hlow := chain_bound_low (H := H) hc hR v cert.jetTotalDegree_le
  have htop : topCharge n k A v H W e ≤
      ((stageDegree v H W * Rc ^ 3 + (e - 1) * stageDegree v H W * Rc ^ 2 : ℕ) : ℚ) := by
    unfold topCharge
    push_cast
    have h3 := pow_le_pow_left₀ hR0 hR 3
    have h2 := pow_le_pow_left₀ hR0 hR 2
    have hD : (0 : ℚ) ≤ stageDegree v H W := Nat.cast_nonneg _
    have he1 : (0 : ℚ) ≤ ((e - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left h3 hD
    · exact mul_le_mul_of_nonneg_left h2 (mul_nonneg he1 hD)
  have bound : (H : ℚ) + topCharge n k A v H W e + ∑ s ∈ stages.toFinset, lowCharge s n k A H ≤
      (pcostOne Rc H W v e : ℚ) := by
    unfold pcostOne
    push_cast at htop hlow ⊢
    linarith
  have hEc : E.card ≤ pcostOne Rc H W v e := by exact_mod_cast hcard.trans bound
  refine ⟨E', hE'.trans hEc, ?_⟩
  intro z hz P hP hA
  have hw : powerBatchedWord (ℓ := 1) values z = fun i => f i + z * w i := by
    funext i
    simp [values, powerBatchedWord, Fin.sum_univ_two]
  exact exactCorrelatedPair_of_powerAgreement_one dom ![f, w] (RingHom.id F) z P
    (good z hz P hP (by rwa [hw]))

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.exists_regular_stage_prefix
#print axioms ProximityGap.S16L30Region.certificate_exceptional_onecubic
#print axioms ProximityGap.S16L30Region.chain_bound_low
#print axioms ProximityGap.S16L30Region.line_onecubic
