/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ColumnBudgetMca

/-! # Truncated scalar-column supports for production MCA

The origin rank may be bounded on a containing partition support while the
interpolant uses only columns of total jet degree at most `v`. This decouples
the rank cutoff from the separant degree. Scalar coefficients retain their
column-dependent height. No property of the received words is assumed.
-/
set_option autoImplicit false
namespace ProximityGap.TruncatedColumnMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts

open private SourceSlots makeColumn makeColumn_injective total_eq
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
open private slice_slots from ArkLib.Research.ProximityGap.Frontier.ColumnBudgetMca

/-- Exact scalar-slot sum on the truncated source, including the cost of `Y₀`. -/
theorem source_slots {D L W v H : ℕ} (hD : 0 < D) (hv : v ≤ H) :
    (∑ s : SourceSlots D L W v,
      (H+1 - (SourceColumn.ofExponent (makeColumn hD s).val).y₀)) =
      ColumnBudgetMca.slots D L W v H := by
  classical
  change (∑ s : SourceSlots D L W v,
    (H+1 - (s.1.val - s.2.1.val.1 - s.2.1.val.2))) = _
  rw [Fintype.sum_sigma]
  unfold ColumnBudgetMca.slots
  rw [← Fin.sum_univ_eq_sum_range (fun t =>
    (countBelow t (W+1)*(H+1) - ∑ i ∈ range t, countBelow i (W+1)) * (L-D*t)) (v+1)]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, ← slice_slots t.val W H (by omega), sum_mul]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.sub_sub]
  exact Nat.mul_comm _ _

/-- Column restriction preserves the full symbolic rank estimate, while the
certificate degree is the smaller, independently chosen truncation. -/
theorem certificate {F : Type} [Field F] {D W m n A k v r H : ℕ}
    (hD : 0 < D) (hkD : k ≤ D+1) (dom : Fin n ↪ F)
    (received : Fin n → Polynomial F) (hw : ∀ i, (received i).natDegree ≤ 1)
    (hr : (pointMatrix (d := 2) (W := W) (L := (m*A:ℕ)) m hD (0:F) 0).rank ≤ r)
    (hbudget : 0 < m*A) (hv : v ≤ H)
    (hs : n*r*(H+1) < ColumnBudgetMca.slots D (m*A) W v H) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 v 2 H dom received,
      ∀ u ∈ cert.Q.support, PartitionSupportEligible D 2 W (m*A:ℕ) u := by
  classical
  let S := SourceSlots D (m*A) W v
  let J : S → ↥(partitionSupportExponents D 2 W (m*A:ℕ) hD) := makeColumn hD
  let cols (j : S) := SourceColumn.ofExponent (J j).val
  let φ := algebraMap (Polynomial F) (RatFunc F)
  have hi : Function.Injective cols := by
    intro a b eq
    apply makeColumn_injective hD
    exact Subtype.ext (by simpa [cols] using congrArg SourceColumn.exponent eq)
  have hdeg (j : S) : totalJetDegree (cols j).exponent ≤ v := by
    rw [SourceColumn.exponent_ofExponent, total_eq]
    change j.1.val-j.2.1.val.1-j.2.1.val.2+j.2.1.val.1+j.2.1.val.2 ≤ v
    have := j.2.1.property.1
    have := j.1.isLt
    omega
  have hband (j : S) : WeightedSupportEligible D 2 W (m*A:ℕ) (cols j).exponent := by
    simpa [cols] using (mem_partitionSupportExponents.mp (J j).property).toWeightedSupportEligible
  have hmap : (pointMatrix (d := 2) (W := W) (L := (m*A:ℕ)) m hD (0:F) 0).map
      (algebraMap F (RatFunc F)) =
      pointMatrix (d := 2) (W := W) (L := (m*A:ℕ)) m hD (0:RatFunc F) 0 := by
    ext row j
    simp only [Matrix.map_apply, pointMatrix, Matrix.of_apply, localConstraintCoordinatesAt,
      lowContactCoefficients, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.pi_apply,
      MvPolynomial.lcoeff_apply]
    rw [← MvPolynomial.coeff_map, map_unscaledLocalSubstitution]
    simp [SourceColumn.polynomial]
  have hr' : (pointMatrix (d := 2) (W := W) (L := (m*A:ℕ)) m hD (0:RatFunc F) 0).rank ≤ r := by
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
        let M := pointMatrix (d := 2) (W := W) (L := (m*A:ℕ)) m hD
          (φ (Polynomial.C (dom i))) (φ (received i))
        exact (Matrix.rank_submatrix_le M id J).trans
          ((rank_le_origin m hD _ _).trans hr')
      _ = _ := by simp
  have hslots : n*r*(H+1) < ∑ j : S, (H+1 - 1*(cols j).y₀) := by
    simp only [one_mul]
    change n*r*(H+1) < ∑ j : SourceSlots D (m*A) W v,
      (H+1 - (SourceColumn.ofExponent (makeColumn hD j).val).y₀)
    rw [source_slots hD hv]
    exact hs
  obtain ⟨cert, hsupp⟩ := ColumnBudgetMca.supported_of_slots hkD dom received hw cols hi
    hdeg (fun j => weight_differentialWeight_lt_of_weightedSupportEligible le_rfl (hband j))
    φ (RatFunc.algebraMap_injective F) hstack hbudget hslots
  refine ⟨cert, fun u hu => ?_⟩
  obtain ⟨j, rfl⟩ := hsupp u hu
  simpa [cols] using mem_partitionSupportExponents.mp (J j).property

#print axioms source_slots
#print axioms certificate

open StratifiedSecondOrderProduction SharpMixedChain

private abbrev length30 := 1073741824

/-- Reuse the numerical profile interface of the full-support construction. -/
abbrev Profile := ColumnBudgetMca.Profile

/-- The three lower rates share one lower cut on the prime field size. -/
def profile : Fin 3 → Profile
  | 0 => ⟨499181849,268435456,35,21,64,2723,279157308,50089,54142895938560,
    119776,197394932782690,29707935815872680761514⟩
  | 1 => ⟨336094236,134217728,37,27,91,2357,145622773,82776,89883809772295,
    248759,206624993115595,11575165790521947494912⟩
  | 2 => ⟨227406852,67108864,36,31,119,2865,76762027,96425,104830701799248,
    747727,311916046142229,6448839972361979361816⟩

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = SecondOrderPrimeFieldCuts.balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]


private theorem slots_eq {D L W v H : ℕ} (hv : v+1 ≤ 2^8) :
    ColumnBudgetMca.slots D L W v H = SecondOrderPrimeFieldCuts.balanced (fun t =>
      (countBelow t (W+1)*(H+1) -
        SecondOrderPrimeFieldCuts.balanced (fun i => countBelow i (W+1)) 0 t 8) *
          (L-D*t)) 0 (v+1) 8 := by
  rw [ColumnBudgetMca.slots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t ht => ?_
  rw [← balanced_cost _ t (le_trans (mem_range.mp ht).le hv)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the local rank, source size and weighted scalar coefficient count.
theorem counts (i : Fin 3) : let c := profile i
    blockBudget c.m c.W (c.m*c.A/(c.k-1)) = c.r ∧ sourceBudget (c.k-1) (c.m*c.A) c.W c.v = c.N ∧
      length30*c.r*(c.H+1) < ColumnBudgetMca.slots (c.k-1) (c.m*c.A) c.W c.v c.H := by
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
  have hc : c.m*c.A ≤ (c.k-1)*(c.m*c.A/(c.k-1)+1) := by
    fin_cases i <;> decide
  have hv := jet_cap (W := c.W) hc
  have hr := origin_rank (F := F) (m := c.m) hd hv
  rw [(counts i).1] at hr
  obtain ⟨cert, hsupp⟩ := certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (v := c.v) hd
    (show c.k ≤ c.k-1+1 by omega) dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u,w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hr (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (counts i).2.2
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
def safe : Fin 4 → ℕ := ![332964309,574559975,737647588,846334972]

theorem gain (j : Fin 4) :
    safe j = ColumnBudgetMca.safe j + ![0,6945,31118,30718] j := by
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

/-- The improved closed safe counts hold at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D j

/-- Bounds on the operational scalar answer for every supplied smooth domain. -/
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
#print axioms all_width
#print axioms production

end ProximityGap.TruncatedColumnMca
