/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedColumnCertificate
/-! # Production MCA from graded row and column heights
Local jet rows of grade `t` impose only `H + 1 - t` equations after selecting
an origin - rank - bounded row basis in each grade. All scalar counts and
exception charges below are checked by the Lean kernel.
-/
set_option autoImplicit false
namespace ProximityGap.GradedColumnMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private SourceSlots makeColumn makeColumn_injective total_eq
  from ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks
/-- Number of scalar source slots, using total jet degree as column weight. -/
def slots (D L W v H : ℕ) : ℕ :=
  ∑ t ∈ range (v + 1), countBelow t (W + 1) * (L - D * t) * (H + 1 - t)
/-- Exact total-degree-weighted source count. -/
theorem source_slots {D L W v H : ℕ} (hD : 0 < D) :
    (∑ s : SourceSlots D L W v,
      (H + 1 - totalJetDegree (makeColumn hD s).val)) = slots D L W v H := by
  classical
  have ht (s : SourceSlots D L W v) : totalJetDegree (makeColumn hD s).val = s.1.val := by
    rw [total_eq]
    change s.1.val - s.2.1.val.1 - s.2.1.val.2 + s.2.1.val.1 + s.2.1.val.2 = s.1.val
    have := s.2.1.property.1
    omega
  simp only [ht]
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    card_slice, smul_eq_mul]
  have hz (t : ℕ) : countBelow t 0 = 0 := by simp [countBelow, triangle, unrestricted]
  simp only [hz, Nat.sub_zero]
  exact Fin.sum_univ_eq_sum_range
    (fun t => countBelow t (W + 1) * (L - D * t) * (H + 1 - t)) (v + 1)
/-- Graded interpolation on a truncated partition support. -/
theorem certificate {F : Type} [Field F] {D W m n A k v H : ℕ}
    (hD : 0 < D) (hkD : k ≤ D + 1) (dom : Fin n ↪ F)
    (received : Fin n → Polynomial F) (hw : ∀ i, (received i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * GradedColumnCertificate.rowSlots m W v H < slots D (m * A) W v H) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 v 2 H dom received,
      ∀ u ∈ cert.Q.support, PartitionSupportEligible D 2 W (m * A:ℕ) u := by
  classical
  let J : SourceSlots D (m * A) W v ↪ ↥(partitionSupportExponents D 2 W (m * A:ℕ) hD) :=
    ⟨makeColumn hD, makeColumn_injective hD⟩
  have ht (s : SourceSlots D (m * A) W v) : totalJetDegree (J s).val ≤ v := by
    rw [total_eq]
    change s.1.val - s.2.1.val.1 - s.2.1.val.2 + s.2.1.val.1 + s.2.1.val.2 ≤ v
    have := s.2.1.property.1
    have := s.1.isLt
    omega
  have hwgt (s : SourceSlots D (m * A) W v) :
      Finsupp.weight (differentialWeight D) (J s).val < m * A :=
    weight_differentialWeight_lt_of_weightedSupportEligible le_rfl
      (mem_partitionSupportExponents.mp (J s).property).toWeightedSupportEligible
  have hs' : n * GradedColumnCertificate.rowSlots m W v H <
      ∑ j, (H + 1 - totalJetDegree (J j).val) := by
    rw [show (∑ j, (H + 1 - totalJetDegree (J j).val)) = slots D (m * A) W v H from
      source_slots hD]
    exact hs
  obtain ⟨cert, hsupp⟩ := GradedColumnCertificate.certificate hD hkD dom received hw
    J ht hwgt hbudget hs'
  exact ⟨cert, fun u hu => by
    obtain ⟨j, rfl⟩ := hsupp u hu
    exact mem_partitionSupportExponents.mp (J j).property⟩
#print axioms source_slots
#print axioms certificate
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824
/-- Reuse the numerical profile interface of the full-support construction. -/
abbrev Profile := ColumnBudgetMca.Profile
/-- The three lower rates share one lower cut on the prime field size. -/
def profile : Fin 3 → Profile
  | 0 => ⟨497948575, 268435456, 41, 25, 75, 1375, 281679550, 93381, 100959395418245,
    61998, 102782581856516, 15304412843286685827491⟩
  | 1 => ⟨335372607, 134217728, 39, 29, 96, 1841, 146496712, 104094, 112790147586080,
    197164, 164205586082637, 9144408308293645306508⟩
  | 2 => ⟨227029414, 67108864, 38, 33, 126, 2233, 77525494, 120127, 130554447787998,
    589554, 246689156682861, 5074636315905964462149⟩
private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = SecondOrderPrimeFieldCuts.balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]
private theorem slots_eq {D L W v H : ℕ} (hv : v + 1 ≤ 2 ^ 8) :
    slots D L W v H = SecondOrderPrimeFieldCuts.balanced (fun t =>
      countBelow t (W + 1) * (L - D * t) * (H + 1 - t)) 0 (v + 1) 8 := by
  exact balanced_cost _ _ hv
private theorem rows_eq {m W v H : ℕ} (hv : v + 1 ≤ 2 ^ 8) (hz : W + m ≤ 2 ^ 8) :
    GradedColumnCertificate.rowSlots m W v H = SecondOrderPrimeFieldCuts.balanced
      (fun t => SecondOrderPrimeFieldCuts.balanced (fun z =>
        min (countBelow t (W + m - (z + t)) - countBelow t (W - (z + t)))
          (countBelow t (W + 1) - countBelow t (W - z))) 0 (W + m) 8 * (H + 1 - t))
      0 (v + 1) 8 := by
  rw [GradedColumnCertificate.rowSlots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t _ => ?_
  rw [GradedColumnRank.gradeBudget, balanced_cost _ _ hz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate both shifted scalar dimensions, using balanced interval sums.
theorem counts (i : Fin 3) : let c := profile i
    length30 * GradedColumnCertificate.rowSlots c.m c.W c.v c.H <
      slots (c.k - 1) (c.m * c.A) c.W c.v c.H := by
  dsimp only
  rw [rows_eq (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide)]
  fin_cases i <;> decide +kernel
private theorem units (i : Fin 3) : let c := profile i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profile, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · fin_cases i <;> norm_num [profile, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]
set_option maxRecDepth 10000 in
private theorem payment (i : Fin 3) : let c := profile i
    c.H + sharpCost c.k c.C₃ c.C₂ c.B c.v (c.W / 2) ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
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
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := profile i
  have hd : 0 < c.k - 1 := by fin_cases i <;> decide
  obtain ⟨cert, hsupp⟩ := certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (v := c.v) hd
    (show c.k ≤ c.k - 1 + 1 by omega) dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by fin_cases i <;> decide)
    (counts i)
  have he := TieredSeparantLists.jetDegree_last_le (by decide) hsupp
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := SharpMixedChain.chain_bound chain (by fin_cases i <;> decide : 0 < c.k)
    (le_refl c.H)
    (units i).1 (units i).2.1 (units i).2.2
    c.v (c.W / 2) cert.jetTotalDegree_le he
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast payment i
#print axioms counts
#print axioms recover
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal
/-- Closed safe error counts, in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![332964309, 575793249, 738369217, 846712410]
theorem gain (j : Fin 4) :
    safe j = TruncatedColumnMca.safe j + ![0, 1233274, 721629, 377438] j := by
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
    have hchar : ringChar (ZMod p) = 0 ∨ max (c.k - 1) c.v < ringChar (ZMod p) := by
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
end ProximityGap.GradedColumnMca
