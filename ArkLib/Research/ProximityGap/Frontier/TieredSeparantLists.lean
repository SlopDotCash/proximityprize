/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PartitionOriginCertificate
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CurveCertificate

/-! # Tiered separant charges for partition-support certificates

The actual-stage list bound charges a regular stage of order `r` and jet weight `j` by
`P_r j (1 + 2K(j-1))^r` (`directJetStageCharge`). The common-order estimate
`directJetCommonOrderSum` charges every weight `j ≤ ν` at the top order `d`. Two facts about the
separant chain make most of those charges unnecessary:

* the jet weights strictly decrease along the chain (`SeparantChain.pairwise_stages`), and
* each stage of top order `d` lowers the degree in `Y_d` by one (`jetDegree_separant_le_sub_one`)
  while no stage raises it, so at most `jetDegree Q d` stages have order `d`.

On the partition support (`b₁ + 2b₂ + … + d b_d ≤ W`) the degree in `Y_d` is at most `⌊W/d⌋`.
So at most `⌊W/d⌋` stages pay the order-`d` charge, at the top weights `ν, ν-1, …`, and every other
stage pays at most an order-`d-1` charge. This is `tieredSum`.

## Main statements

* `chain_sum_le_tiered`: along every separant chain, the actual-stage charges sum to at most
  `tieredSum n A k K ν e d` whenever `jetTotalDegree Q ≤ ν` and `jetDegree Q d ≤ e`.
* `jetDegree_last_le`: on the partition support, `jetDegree Q d ≤ W / d`.
* `supported_certificate_of_origin_rank`: `PartitionOriginCertificate.certificate_of_origin_rank`
  with the additional conclusion that the certificate equation is supported on the partition
  support.
* `close_list_le_tiered`: a supported constant-curve certificate bounds the whole close list by
  `tieredSum n A k K ν (W/d) d` with `K = max k (d+1)`.
-/

namespace ProximityGap.TieredSeparantLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset

noncomputable section

/-! ### Stage charges -/

/-- The charge of a regular stage of order `r` and jet weight `j`, as in
`ReedSolomon.HiddenDerivative.directJetStageCharge`. -/
def charge (n A k K r j : ℕ) : ℚ :=
  dimensionSensitiveIncidenceProduct n A k 1 r * (j : ℚ) * (1 + 2 * K * (j - 1) : ℕ) ^ r

theorem stageCharge_eq {F : Type*} [Field F] {d : ℕ} (n A k K : ℕ) (s : SeparantStage F d) :
    directJetStageCharge n A k K s = charge n A k K s.2.val (jetTotalDegree s.1) := rfl

theorem charge_nonneg (n A k K r j : ℕ) : 0 ≤ charge n A k K r j :=
  mul_nonneg (mul_nonneg (dimensionSensitiveIncidenceProduct_nonneg n A k 1 r)
    (Nat.cast_nonneg _)) (by positivity)

theorem charge_mono_weight (n A k K r : ℕ) {j j' : ℕ} (h : j ≤ j') :
    charge n A k K r j ≤ charge n A k K r j' := by
  unfold charge
  have hP := dimensionSensitiveIncidenceProduct_nonneg n A k 1 r
  have hj : (j : ℚ) ≤ j' := by exact_mod_cast h
  have hb : ((1 + 2 * K * (j - 1) : ℕ) : ℚ) ≤ ((1 + 2 * K * (j' - 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) 1
  calc dimensionSensitiveIncidenceProduct n A k 1 r * (j : ℚ) *
        ((1 + 2 * K * (j - 1) : ℕ) : ℚ) ^ r
      ≤ dimensionSensitiveIncidenceProduct n A k 1 r * (j' : ℚ) *
        ((1 + 2 * K * (j - 1) : ℕ) : ℚ) ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hP) (by positivity)
    _ ≤ dimensionSensitiveIncidenceProduct n A k 1 r * (j' : ℚ) *
        ((1 + 2 * K * (j' - 1) : ℕ) : ℚ) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb r)
          (mul_nonneg hP (by positivity))

theorem charge_mono_order {n A : ℕ} (k K : ℕ) (hAn : A ≤ n) (j : ℕ) {r r' : ℕ} (h : r ≤ r') :
    charge n A k K r j ≤ charge n A k K r' j := by
  unfold charge
  have hP := dimensionSensitiveIncidenceProduct_mono_dimension (n := n) (A := A) (k := k)
    (b := 1) hAn Nat.zero_lt_one h
  have hP0 := dimensionSensitiveIncidenceProduct_nonneg n A k 1 r'
  have hb : (1 : ℚ) ≤ ((1 + 2 * K * (j - 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.le_add_right 1 _
  calc dimensionSensitiveIncidenceProduct n A k 1 r * (j : ℚ) *
        ((1 + 2 * K * (j - 1) : ℕ) : ℚ) ^ r
      ≤ dimensionSensitiveIncidenceProduct n A k 1 r' * (j : ℚ) *
        ((1 + 2 * K * (j - 1) : ℕ) : ℚ) ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity))
          (by positivity)
    _ ≤ dimensionSensitiveIncidenceProduct n A k 1 r' * (j : ℚ) *
        ((1 + 2 * K * (j - 1) : ℕ) : ℚ) ^ r' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb h) (mul_nonneg hP0 (by positivity))

/-! ### The tiered sum -/

/-- `e` stages of top order `d` at the jet weights `ν, ν-1, …, ν-e+1`, and every other stage at
order `d-1`, charged over all weights `j ≤ ν`. -/
def tieredSum (n A k K ν e d : ℕ) : ℚ :=
  ∑ i ∈ range e, charge n A k K d (ν - i) + directJetCommonOrderSum n A k K ν (d - 1)

theorem common_eq (n A k K ν d : ℕ) :
    directJetCommonOrderSum n A k K ν d = ∑ j ∈ range (ν + 1), charge n A k K d j := rfl

theorem tieredSum_nonneg (n A k K ν e d : ℕ) : 0 ≤ tieredSum n A k K ν e d := by
  unfold tieredSum
  rw [common_eq]
  exact add_nonneg (sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _)
    (sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _)

/-- **Tiered chain bound.** Along a separant chain of `Q`, if `jetTotalDegree Q ≤ ν` and the degree
of `Q` in the top jet `Y_d` is at most `e`, the actual-stage charges sum to at most
`tieredSum n A k K ν e d`. -/
theorem chain_sum_le_tiered {F : Type*} [Field F] {d : ℕ}
    {Q terminal : DifferentialPolynomial F d} {stages : List (SeparantStage F d)}
    (hchain : SeparantChain Q stages terminal) {n A : ℕ} (k K : ℕ) (hAn : A ≤ n) :
    ∀ ν e : ℕ, jetTotalDegree Q ≤ ν → jetDegree Q (Fin.last d) ≤ e →
      (stages.map (directJetStageCharge n A k K)).sum ≤ tieredSum n A k K ν e d := by
  induction hchain with
  | terminal _ _ =>
    intro ν e _ _
    simpa using tieredSum_nonneg n A k K ν e d
  | @active Q tail terminal j hne hhighest next ih =>
    intro ν e hν he
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hhighest).1
    have hlt := jetTotalDegree_separant_lt (Q := Q) (s := j) hdep
    simp only [List.map_cons, List.sum_cons, stageCharge_eq]
    by_cases hj : j = Fin.last d
    · subst hj
      have he1 : 1 ≤ e := hdep.trans_le he
      have hsep : jetDegree (separant Q (Fin.last d)) (Fin.last d) ≤ e - 1 :=
        (jetDegree_separant_le_sub_one Q (Fin.last d)).trans (Nat.sub_le_sub_right he 1)
      have ih' := ih (ν - 1) (e - 1) (by omega) hsep
      have hc : charge n A k K (Fin.last d).val (jetTotalDegree Q) ≤ charge n A k K d ν := by
        rw [Fin.val_last]
        exact charge_mono_weight n A k K d hν
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have htop : ∑ i ∈ range (e' + 1), charge n A k K d (ν - i) =
          ∑ i ∈ range e', charge n A k K d (ν - 1 - i) + charge n A k K d ν := by
        rw [sum_range_succ']
        congr 1
        apply sum_congr rfl
        intro i _
        congr 1
        omega
      have hcom : directJetCommonOrderSum n A k K (ν - 1) (d - 1) ≤
          directJetCommonOrderSum n A k K ν (d - 1) := by
        rw [common_eq, common_eq]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => charge_nonneg _ _ _ _ _ _)
      simp only [Nat.add_sub_cancel] at ih'
      unfold tieredSum at ih' ⊢
      rw [htop]
      linarith
    · have hjv : j.val ≤ d - 1 := by
        have := Fin.val_lt_last hj
        omega
      have ih' := ih (ν - 1) e (by omega) ((jetDegree_separant_le Q j (Fin.last d)).trans he)
      have hc : charge n A k K j.val (jetTotalDegree Q) ≤ charge n A k K (d - 1) ν :=
        (charge_mono_order k K hAn _ hjv).trans (charge_mono_weight n A k K (d - 1) hν)
      have htop : ∑ i ∈ range e, charge n A k K d (ν - 1 - i) ≤
          ∑ i ∈ range e, charge n A k K d (ν - i) :=
        sum_le_sum fun i _ => charge_mono_weight n A k K d (by omega)
      have hcom : directJetCommonOrderSum n A k K ν (d - 1) =
          directJetCommonOrderSum n A k K (ν - 1) (d - 1) + charge n A k K (d - 1) ν := by
        obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
        rw [common_eq, common_eq, sum_range_succ]
        simp
      unfold tieredSum at ih' ⊢
      linarith

/-! ### The top jet degree on the partition support -/

/-- An eligible exponent has `d · b_d ≤ W`. -/
theorem top_le_of_eligible {D d W : ℕ} {L : ℝ} {u : JetVariable d →₀ ℕ}
    (hu : PartitionSupportEligible D d W L u) : d * u (some (Fin.last d)) ≤ W := by
  have h := hu.1
  unfold fullDerivativeJetWeight at h
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  have hle := Finset.single_le_sum (f := fun x : JetVariable d => u x • jetDerivativeWeight x)
    (fun x _ => Nat.zero_le _) (Finset.mem_univ (some (Fin.last d)))
  have hval : u (some (Fin.last d)) • jetDerivativeWeight (some (Fin.last d)) =
      d * u (some (Fin.last d)) := by
    simp [jetDerivativeWeight, Nat.mul_comm]
  rw [hval] at hle
  exact hle.trans h

/-- On the partition support the degree in the top jet `Y_d` is at most `W / d`. -/
theorem jetDegree_last_le {F : Type*} [CommSemiring F] {D d W : ℕ} {L : ℝ} (hd : 0 < d)
    {Q : DifferentialPolynomial F d} (hQ : ∀ u ∈ Q.support, PartitionSupportEligible D d W L u) :
    jetDegree Q (Fin.last d) ≤ W / d := by
  unfold jetDegree
  rw [MvPolynomial.degreeOf_le_iff]
  intro u hu
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  exact top_le_of_eligible (hQ u hu)

/-! ### Certificates that remember their support -/

open SymbolicReceivedCurve in
/-- `SymbolicReceivedCurve.exists_certificate_of_monomial_rank_bound`, keeping the fact that the
certificate equation is a combination of the given source columns. The proof is the upstream
one. -/
theorem exists_supported_certificate {F : Type} {ι κ K : Type} [Field F] [Fintype ι]
    [Fintype κ] [Field K] {d D m A k ℓ ν r : ℕ}
    (hkD : k ≤ D + 1) (centers : ι ↪ F) (w : ι → F[X])
    (hw : ∀ i, (w i).natDegree ≤ ℓ) (columns : κ → SourceColumn d)
    (hcolumns : Function.Injective columns) (hy₀ : ∀ j, (columns j).y₀ ≤ ν)
    (hdegree : ∀ j, totalJetDegree (columns j).exponent ≤ ν)
    (hweight : ∀ j, Finsupp.weight (differentialWeight D) (columns j).exponent < m * A)
    (φ : F[X] →+* K) (hφ : Function.Injective φ)
    (hrank :
      ((supportedLocalConstraintMatrix m (fun i ↦ Polynomial.C (centers i)) w columns).map
        φ).rank ≤ r)
    (hrκ : r < Fintype.card κ) :
    ∃ cert : Certificate A k ℓ ν d (r * (ℓ * ν) / (Fintype.card κ - r)) centers w,
      ∀ u ∈ cert.Q.support, ∃ j, u = (columns j).exponent := by
  classical
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le r) hrκ)
  have hbudget : 0 < m * A := lt_of_le_of_lt (Nat.zero_le _) (hweight j)
  have hrankLocal :
      ((localConstraintMatrix m (fun i ↦ Polynomial.C (centers i)) w columns).map φ).rank ≤
        r := by
    rw [← rank_map_supportedLocalConstraintMatrix φ m
      (fun i ↦ Polynomial.C (centers i)) w columns]
    exact hrank
  obtain ⟨v, _, hvdegree, hspan, _, hconstraints⟩ :=
    exists_primitive_interpolant_of_rank_le.{0, 0, 0, 0, 0} m ℓ ν
      (fun i ↦ centers i) w hw columns
      hcolumns hy₀ φ hφ hrankLocal hrκ
  let Q : DifferentialPolynomial F[X] d := SourceColumn.interpolant columns v
  have hcoeffdegree := SourceColumn.coeff_interpolant_natDegree_le columns v hvdegree
  refine ⟨⟨Q, ?_, SourceColumn.interpolant_totalJetDegree_le columns hdegree v, ?_⟩, ?_⟩
  · intro u
    exact hcoeffdegree u
  · intro E _ ρ z
    let ψ := Polynomial.eval₂RingHom ρ z
    have hnonzero' : MvPolynomial.map ψ Q ≠ 0 := by
      simpa only [Q] using SourceColumn.map_interpolant_ne_zero hcolumns ψ
        (Ideal.comp_ne_zero_of_span_range_eq_top hspan ψ)
    refine ⟨hnonzero', ?_, ?_⟩
    · simpa only [Q] using SourceColumn.map_interpolant_jetTotalDegree_le ψ columns hdegree v
    · intro indices P hP hsize hagree
      have hPdegree : P.natDegree ≤ D := by
        by_cases hP0 : P = 0
        · simp [hP0]
        · have hdeg := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP
          omega
      have hQweight_map :
          differentialWeightedDegree D (MvPolynomial.map ψ Q) < m * A := by
        rw [differentialWeightedDegree, MvPolynomial.weightedTotalDegree,
          Finset.sup_lt_iff hbudget]
        intro u hu
        have hsource := MvPolynomial.support_map_subset ψ Q hu
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsource)
        have heq : u = (columns j).exponent := by
          simpa [Q] using MvPolynomial.support_monomial_subset hj
        exact heq ▸ hweight j
      have hlocal : ∀ i, SatisfiesLocalConstraints m (ρ (centers i))
          ((w i).eval₂ ρ z) (MvPolynomial.map ψ Q) := by
        intro i
        have hi := SatisfiesLocalConstraints.map ψ m (Polynomial.C (centers i))
          (w i) Q (hconstraints i)
        change SatisfiesLocalConstraints m
          (Polynomial.eval₂ ρ z (Polynomial.C (centers i))) ((w i).eval₂ ρ z)
          (MvPolynomial.map ψ Q) at hi
        simpa only [Polynomial.eval₂_C] using hi
      have hinj : Set.InjOn (fun i ↦ ρ (centers i)) (indices : Set ι) := by
        intro i _ j _ hij
        exact centers.injective (ρ.injective hij)
      exact differentialSpecialization_eq_zero_of_differentialWeightedDegree_lt
        (fun i ↦ ρ (centers i)) (fun i ↦ (w i).eval₂ ρ z) indices hQweight_map
        (fun i _ ↦ hlocal i) P hPdegree hinj hsize hagree
  · intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
    exact ⟨j, by simpa using MvPolynomial.support_monomial_subset hj⟩

open PartitionOriginCertificate in
/-- `PartitionOriginCertificate.certificate_of_origin_rank`, keeping both the scalar height
and the support of the equation. -/
theorem supported_certificate_with_height {F : Type} [Field F] {D d W m : ℕ} {L : ℝ}
    {n A k ℓ ν r : ℕ} (hD : 0 < D) (hL : L ≤ (m*A : ℕ))
    (hkD : k ≤ D+1) (dom : Fin n ↪ F) (received : Fin n → F[X])
    (hw : ∀ i, (received i).natDegree ≤ ℓ)
    (hν : ∀ u, PartitionSupportEligible D d W L u → totalJetDegree u ≤ ν)
    (hr : (pointMatrix (d := d) (W := W) (L := L) m hD (0 : F) 0).rank ≤ r)
    (hs : n*r < (partitionSupportExponents D d W L hD).card) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ ν d
      (n*r*(ℓ*ν) / ((partitionSupportExponents D d W L hD).card - n*r)) dom received,
      ∀ u ∈ cert.Q.support, PartitionSupportEligible D d W L u := by
  classical
  let S := partitionSupportExponents D d W L hD
  let cols (j : S) := SourceColumn.ofExponent j.val
  let φ := algebraMap F[X] (RatFunc F)
  have hi : Function.Injective cols := fun a b eq => Subtype.ext (by
    simpa [cols] using congrArg SourceColumn.exponent eq)
  have hdeg (j : S) : totalJetDegree (cols j).exponent ≤ ν := by
    simpa [cols] using hν j.val (mem_partitionSupportExponents.mp j.property)
  have hy (j : S) : (cols j).y₀ ≤ ν := (by
    rw [SourceColumn.totalJetDegree_exponent]
    omega : (cols j).y₀ ≤ totalJetDegree (cols j).exponent).trans (hdeg j)
  have hband (j : S) : WeightedSupportEligible D d W L (cols j).exponent := by
    simpa [cols] using (mem_partitionSupportExponents.mp j.property).toWeightedSupportEligible
  have hmap : (pointMatrix (d := d) (W := W) (L := L) m hD (0 : F) 0).map
      (algebraMap F (RatFunc F)) =
      pointMatrix (d := d) (W := W) (L := L) m hD (0 : RatFunc F) 0 := by
    ext row j
    simp only [Matrix.map_apply, pointMatrix, Matrix.of_apply, localConstraintCoordinatesAt,
      lowContactCoefficients, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.pi_apply,
      MvPolynomial.lcoeff_apply]
    rw [← MvPolynomial.coeff_map, map_unscaledLocalSubstitution]
    simp [SourceColumn.polynomial]
  have hr' : (pointMatrix (d := d) (W := W) (L := L) m hD (0 : RatFunc F) 0).rank ≤ r := by
    rw [← hmap]
    exact (Matrix.rank_map_le _ _).trans hr
  have hstack : ((supportedLocalConstraintMatrix m (fun i => Polynomial.C (dom i)) received
      cols).map φ).rank ≤ n*r := by
    rw [rank_map_supportedLocalConstraintMatrix, localConstraintMatrix_map]
    apply (Matrix.rank_prod_rows_le_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, r := by
        apply sum_le_sum
        intro i _
        exact (rank_le_origin (d := d) (W := W) (L := L) m hD (φ (Polynomial.C (dom i)))
          (φ (received i))).trans hr'
      _ = _ := by simp
  obtain ⟨cert, hsupp⟩ := exists_supported_certificate (K := RatFunc F) (A := A) hkD dom
    received hw cols hi hy hdeg
    (fun j ↦ weight_differentialWeight_lt_of_weightedSupportEligible hL (hband j)) φ
    (RatFunc.algebraMap_injective F) hstack (by simpa [S] using hs)
  change ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ ν d
      (n*r*(ℓ*ν) / (S.card - n*r)) dom received, _
  rw [← Fintype.card_coe]
  refine ⟨cert, fun u hu => ?_⟩
  obtain ⟨j, rfl⟩ := hsupp u hu
  simpa [cols] using mem_partitionSupportExponents.mp j.property

open PartitionOriginCertificate in
/-- `PartitionOriginCertificate.certificate_of_origin_rank`, keeping the support: the certificate
equation is supported on the partition support. -/
theorem supported_certificate_of_origin_rank {F : Type} [Field F] {D d W m : ℕ} {L : ℝ}
    {n A k ℓ ν r : ℕ} (hD : 0 < D) (hL : L ≤ (m*A : ℕ))
    (hkD : k ≤ D+1) (dom : Fin n ↪ F) (received : Fin n → F[X])
    (hw : ∀ i, (received i).natDegree ≤ ℓ)
    (hν : ∀ u, PartitionSupportEligible D d W L u → totalJetDegree u ≤ ν)
    (hr : (pointMatrix (d := d) (W := W) (L := L) m hD (0 : F) 0).rank ≤ r)
    (hs : n*r < (partitionSupportExponents D d W L hD).card) :
    ∃ H, ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ ν d H dom received,
      ∀ u ∈ cert.Q.support, PartitionSupportEligible D d W L u := by
  obtain ⟨cert, hsupp⟩ := supported_certificate_with_height hD hL hkD dom received hw hν hr hs
  exact ⟨_, cert, hsupp⟩

/-! ### The whole close list -/

open Classical in
/-- A constant-curve certificate supported on the partition support bounds the complete close
list by the tiered sum with `⌊W/d⌋` top-order stages. -/
theorem close_list_le_tiered {F : Type} [Field F] {n k A d ν H D W : ℕ} {L : ℝ} (hd : 0 < d)
    (domain : Fin n ↪ F) (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν d H domain
      (fun i ↦ Polynomial.C (received i)))
    (hsupp : ∀ u ∈ cert.Q.support, PartitionSupportEligible D d W L u)
    (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (max d ν) < ringChar F) :
    ∃ list : Finset F[X], (list : Set F[X]) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ tieredSum n A k (max k (d + 1)) ν (W / d) d := by
  obtain ⟨stages, terminal, list, hchain, hlist, _, hactual⟩ :=
    exists_closePolynomial_list_of_curve_certificate_actualStages domain received cert hkA hchar
  have hweight := (cert.specialization_sound (RingHom.id F) (0 : F)).2.1
  have htop : jetDegree (MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id F) 0) cert.Q)
      (Fin.last d) ≤ W / d :=
    jetDegree_last_le hd fun u hu => hsupp u (MvPolynomial.support_map_subset _ _ hu)
  exact ⟨list, hlist, hactual.trans
    (chain_sum_le_tiered hchain k (max k (d + 1)) hAn ν (W / d) hweight htop)⟩

end
end ProximityGap.TieredSeparantLists

#print axioms ProximityGap.TieredSeparantLists.chain_sum_le_tiered

#print axioms ProximityGap.TieredSeparantLists.jetDegree_last_le

#print axioms ProximityGap.TieredSeparantLists.supported_certificate_of_origin_rank

#print axioms ProximityGap.TieredSeparantLists.close_list_le_tiered
