/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ExactHalfSlots
import ArkLib.Research.ProximityGap.Frontier.SharpMixedChain
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Symbolic.ColumnHeight

/-! # Second-order line interpolation with column-dependent scalar degrees

At total jet degree `t`, a column with derivative exponents `(a,b)` consumes just
`t-a-b` degrees of scalar height. Summing these corrections by slices gives a
numerical certificate without enumerating the large set of columns.
-/

set_option autoImplicit false
namespace ProximityGap.ColumnBudgetMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts

private theorem below_zero (t : ℕ) : countBelow t 0 = 0 := by
  simp [countBelow, triangle, unrestricted]

private theorem card_zero (t W : ℕ) : Fintype.card (Slice t 0 (W+1)) = countBelow t (W+1) := by
  rw [card_slice, below_zero, Nat.sub_zero]

private theorem slice_cost (t W : ℕ) :
    (∑ q : Slice t 0 (W+1), (t - (q.val.1 + q.val.2))) =
      ∑ i ∈ range t, countBelow i (W+1) := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ← ih, ← card_zero]
    let e : Slice t 0 (W+1) → Slice (t+1) 0 (W+1) := fun q =>
      ⟨q.val, Nat.le_succ_of_le q.property.1, q.property.2⟩
    have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun q : Slice (t+1) 0 (W+1) => q.val) h)
    have hcard : Fintype.card (Slice t 0 (W+1)) = ∑ _q : Slice t 0 (W+1), 1 := by simp
    rw [hcard, ← sum_add_distrib]
    let f := fun q : Slice (t+1) 0 (W+1) => t+1 - (q.val.1 + q.val.2)
    have hs : ∑ q ∈ univ.image e, f q = ∑ q : Slice t 0 (W+1), (t - (q.val.1+q.val.2) + 1) := by
      rw [sum_image hi.injOn]
      exact sum_congr rfl fun q _ => by have := q.property.1; dsimp [f,e]; omega
    rw [← hs]
    symm
    apply sum_subset (subset_univ _)
    intro q _ hq
    have hn : ¬ q.val.1 + q.val.2 ≤ t := fun h =>
      hq (mem_image.mpr ⟨⟨q.val,h,q.property.2⟩, mem_univ _, Subtype.ext rfl⟩)
    dsimp [f]
    omega

/-- Number of independent scalar coefficients before the local equations. -/
def slots (D L W v H : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), (countBelow t (W+1) * (H+1) -
    ∑ i ∈ range t, countBelow i (W+1)) * (L-D*t)

private theorem slice_slots (t W H : ℕ) (ht : t ≤ H) :
    (∑ q : Slice t 0 (W+1), (H+1 - (t - (q.val.1+q.val.2)))) =
      countBelow t (W+1) * (H+1) - ∑ i ∈ range t, countBelow i (W+1) := by
  rw [← slice_cost, ← card_zero]
  apply Nat.eq_sub_of_add_eq
  rw [← sum_add_distrib]
  have hall : ∀ q : Slice t 0 (W+1),
    t - (q.val.1 + q.val.2) ≤ H+1 := fun q => by omega
  simp only [Nat.sub_add_cancel (hall _)]
  simp

open private SourceSlots
  makeColumn
  makeColumn_injective
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks

/-- The enumerated columns supply at least the computed number of scalar slots. -/
theorem enough_slots {D L W v H : ℕ} (hD : 0 < D) (hv : v ≤ H) :
    slots D L W v H ≤ ∑ j : ↥(partitionSupportExponents D 2 W (L:ℝ) hD),
      (H+1 - (SourceColumn.ofExponent j.val).y₀) := by
  classical
  let g := fun j : ↥(partitionSupportExponents D 2 W (L:ℝ) hD) =>
    H+1 - (SourceColumn.ofExponent j.val).y₀
  let e : SourceSlots D L W v → ↥(partitionSupportExponents D 2 W (L:ℝ) hD) := makeColumn hD
  have hi : Function.Injective e := makeColumn_injective hD
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show univ.image e ⊆ univ from
    subset_univ _) (f := g) (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hi.injOn]
  change _ ≤ ∑ s : SourceSlots D L W v, (H+1 - (s.1.val - s.2.1.val.1 - s.2.1.val.2))
  rw [Fintype.sum_sigma]
  unfold slots
  rw [← Fin.sum_univ_eq_sum_range (fun t => (countBelow t (W+1) * (H+1) -
    ∑ i ∈ range t, countBelow i (W+1)) * (L-D*t)) (v+1)]
  apply le_of_eq
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, ← slice_slots t.val W H (by omega), sum_mul]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.sub_sub]
  exact Nat.mul_comm _ _

open SymbolicReceivedCurve in
/-- Use column heights in the support-preserving interpolant construction of
`TieredSeparantLists.exists_supported_certificate`. -/
theorem supported_of_slots {F : Type} {ι κ K : Type} [Field F] [Fintype ι]
    [Fintype κ] [Field K] {d D m A k ℓ ν r H : ℕ}
    (hkD : k ≤ D + 1) (centers : ι ↪ F) (w : ι → Polynomial F)
    (hw : ∀ i, (w i).natDegree ≤ ℓ) (columns : κ → SourceColumn d)
    (hcolumns : Function.Injective columns)
    (hdegree : ∀ j, totalJetDegree (columns j).exponent ≤ ν)
    (hweight : ∀ j, Finsupp.weight (differentialWeight D) (columns j).exponent < m * A)
    (φ : Polynomial F →+* K) (hφ : Function.Injective φ)
    (hrank :
      ((supportedLocalConstraintMatrix m (fun i ↦ Polynomial.C (centers i)) w columns).map
        φ).rank ≤ r)
    (hbudget : 0 < m * A) (hs : r * (H+1) < ∑ j, (H+1 - ℓ * (columns j).y₀)) :
    ∃ cert : Certificate A k ℓ ν d H centers w,
      ∀ u ∈ cert.Q.support, ∃ j, u = (columns j).exponent := by
  classical
  have hrankLocal :
      ((localConstraintMatrix m (fun i ↦ Polynomial.C (centers i)) w columns).map φ).rank ≤
        r := by
    rw [← rank_map_supportedLocalConstraintMatrix φ m
      (fun i ↦ Polynomial.C (centers i)) w columns]
    exact hrank
  obtain ⟨v, _, hvdegree, hspan, _, hconstraints⟩ :=
    exists_primitive_interpolant_of_column_height.{0,0,0,0,0} m ℓ H
      (fun i ↦ centers i) w hw columns hcolumns φ hφ hrankLocal hs
  have hvheight : ∀ j, (v j).natDegree ≤ H := by
    intro j
    by_cases hz : v j = 0
    · simp [hz]
    · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
        (Polynomial.mem_degreeLT.mp (hvdegree j))
      omega
  let Q : DifferentialPolynomial (Polynomial F) d := SourceColumn.interpolant columns v
  have hcoeffdegree := SourceColumn.coeff_interpolant_natDegree_le columns v hvheight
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


/-- A single scalar slot inequality and an origin rank bound give a line certificate
with its support and coefficient heights. -/
theorem certificate {F : Type} [Field F] {D d W m : ℕ} {L : ℝ}
    {n A k ℓ ν r H : ℕ} (hD : 0 < D) (hL : L ≤ (m*A : ℕ))
    (hkD : k ≤ D+1) (dom : Fin n ↪ F) (received : Fin n → Polynomial F)
    (hw : ∀ i, (received i).natDegree ≤ ℓ)
    (hν : ∀ u, PartitionSupportEligible D d W L u → totalJetDegree u ≤ ν)
    (hr : (pointMatrix (d := d) (W := W) (L := L) m hD (0 : F) 0).rank ≤ r)
    (hbudget : 0 < m * A)
    (hs : n*r*(H+1) < ∑ j : ↥(partitionSupportExponents D d W L hD),
      (H+1 - ℓ * (SourceColumn.ofExponent j.val).y₀)) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k ℓ ν d H dom received,
      ∀ u ∈ cert.Q.support, PartitionSupportEligible D d W L u := by
  classical
  let S := partitionSupportExponents D d W L hD
  let cols (j : S) := SourceColumn.ofExponent j.val
  let φ := algebraMap (Polynomial F) (RatFunc F)
  have hi : Function.Injective cols := fun a b eq => Subtype.ext (by
    simpa [cols] using congrArg SourceColumn.exponent eq)
  have hdeg (j : S) : totalJetDegree (cols j).exponent ≤ ν := by
    simpa [cols] using hν j.val (mem_partitionSupportExponents.mp j.property)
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
  obtain ⟨cert, hsupp⟩ := supported_of_slots (K := RatFunc F) (A := A) hkD dom
    received hw cols hi hdeg
    (fun j ↦ weight_differentialWeight_lt_of_weightedSupportEligible hL (hband j)) φ
    (RatFunc.algebraMap_injective F) hstack hbudget hs
  refine ⟨cert, fun u hu => ?_⟩
  obtain ⟨j, rfl⟩ := hsupp u hu
  simpa [cols] using mem_partitionSupportExponents.mp j.property

#print axioms enough_slots
#print axioms certificate

open StratifiedSecondOrderProduction SharpMixedChain

private abbrev length30 := 1073741824

/-- Numerical parameters and integer upper bounds on the mixed coefficients. -/
structure Profile where
  A : ℕ
  k : ℕ
  m : ℕ
  W : ℕ
  v : ℕ
  H : ℕ
  L : ℕ
  r : ℕ
  N : ℕ
  C₃ : ℕ
  C₂ : ℕ
  B : ℕ

/-- The three lower rates share one lower cut on the prime field size. -/
def profile : Fin 3 → Profile
  | 0 => ⟨499188794,268435456,36,21,66,2460,279499288,53456,57838313214462,
    108320,178668078491561,26869217985910260759464⟩
  | 1 => ⟨336125354,134217728,37,27,92,2274,145745970,82776,89921397555745,
    240009,199444145765309,11170248233157204037305⟩
  | 2 => ⟨227437570,67108864,35,31,118,2947,76671174,90579,98404422944304,
    768283,320401091673460,6627146712790440768967⟩

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = SecondOrderPrimeFieldCuts.balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]


private theorem slots_eq {D L W v H : ℕ} (hv : v+1 ≤ 2^8) :
    slots D L W v H = SecondOrderPrimeFieldCuts.balanced (fun t =>
      (countBelow t (W+1)*(H+1) -
        SecondOrderPrimeFieldCuts.balanced (fun i => countBelow i (W+1)) 0 t 8) *
          (L-D*t)) 0 (v+1) 8 := by
  rw [slots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t ht => ?_
  rw [← balanced_cost _ t (le_trans (mem_range.mp ht).le hv)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the local rank, source size and weighted scalar coefficient count.
theorem counts (i : Fin 3) : let c := profile i
    blockBudget c.m c.W c.v = c.r ∧ sourceBudget (c.k-1) (c.m*c.A) c.W c.v = c.N ∧
      length30*c.r*(c.H+1) < slots (c.k-1) (c.m*c.A) c.W c.v c.H := by
  dsimp only
  rw [← SecondOrderPrimeFieldCuts.blockSum_eq
      (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    SecondOrderPrimeFieldCuts.sourceBudget_eq (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide)]
  fin_cases i <;> decide +kernel

private theorem units (i : Fin 3) : let c := profile i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profile,coeffThree,SharpMixedChain.factor,dimensionSensitiveIncidenceProduct,length30]
  · fin_cases i <;> norm_num [profile,coeffTwo,SharpMixedChain.factor,dimensionSensitiveIncidenceProduct,length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile,stageUnit,dimensionSensitiveIncidenceProduct,length30]

set_option maxRecDepth 10000 in
private theorem payment (i : Fin 3) : let c := profile i
    c.H + sharpCost c.k c.C₃ c.C₂ c.B c.v (c.W/2) ≤ BlsScalarSubgroup.P/2^128 := by
  dsimp only [sharpCost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

set_option maxHeartbeats 2000000 in
-- Specialization of the chain estimate unfolds all three sets of production constants.
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 3) (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile i).k - 1) (profile i).v < ringChar F) :
    let c := profile i
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P/2^128 ∧ ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x+z*w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := profile i
  have hd : 0 < c.k-1 := by fin_cases i <;> decide
  have hc : c.m*c.A ≤ (c.k-1)*(c.v+1) := by fin_cases i <;> decide
  have hv := jet_cap (W := c.W) hc
  have hr := origin_rank (F := F) (m := c.m) hd hv
  rw [(counts i).1] at hr
  have hs := (counts i).2.2.trans_le (enough_slots hd
    (show c.v ≤ c.H by fin_cases i <;> decide))
  obtain ⟨cert, hsupp⟩ := certificate (H := c.H)
    (m := c.m) (A := c.A) (ℓ := 1) (d := 2) (W := c.W) (ν := c.v) hd le_rfl
    (show c.k ≤ c.k-1+1 by omega) dom
    (fun x => powerBatchedCoordinate (ℓ := 1) fun j => (![u,w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hv hr (by fin_cases i <;> decide)
    (by simpa only [one_mul] using hs)
  have he := TieredSeparantLists.jetDegree_last_le (by decide) hsupp
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2^128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := SharpMixedChain.chain_bound chain (by fin_cases i <;> decide : 0 < c.k)
    (le_refl c.H)
    (units i).1 (units i).2.1 (units i).2.2
    c.v (c.W/2) cert.jetTotalDegree_le he
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast payment i

#print axioms counts
#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Closed safe error counts, in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![332964309,574553030,737616470,846304254]

theorem gain (j : Fin 4) :
    safe j = SponsorTieredMca.safe j + ![838,2398864,2077375,1607817] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety on all injective prime-field grids, without the smoothness assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  by_cases hj : j = 0
  · subst j
    exact ExactHalfSlots.safety hlo D
  · let c := profile (stratIndex j)
    have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have ha : c.A + safe j = 2 ^ 30 := by
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have hchar : ringChar (ZMod p) = 0 ∨ max (c.k-1) c.v < ringChar (ZMod p) := by
      right
      rw [ZMod.ringChar_zmod_n]
      exact lt_of_lt_of_le (by fin_cases j <;> decide) hlo
    have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
      (fun u w => recover (stratIndex j) D u w hchar)
    rw [epsMCA_eq_mcaError] at heps
    rw [hk]
    refine heps.trans ?_
    rw [ZMod.card, threshold_eq]
    exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
      (Nat.div_le_div_right hlo)

/-- Bounds on the scalar answer, which is invariant under positive interleaving. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ SponsorPaddedDeepMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have fail := SponsorPaddedDeepMca.production D (by rwa [ZMod.card]) j 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
  obtain ⟨e, he, hle⟩ :=
    mca_le_of_fail D (by rw [Fintype.card_fin]; fin_cases j <;> decide) fail
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hle⟩

#print axioms safety
#print axioms production

end ProximityGap.ColumnBudgetMca
