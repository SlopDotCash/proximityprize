/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction
import ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
/-! # Production MCA from shaped positive-jet supports
Unconditional four-rate safety on every injective prime-field grid of length
`2 ^ 30`. The operational smooth-domain answer is bracketed in the BLS-to-256
regime. No claimed equality with the unknown optimal MCA threshold.
-/
set_option autoImplicit false
namespace ProximityGap.PositiveJetMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824

/-- Reuse the numerical profile interface of the full-support construction. -/
abbrev Profile := ColumnBudgetMca.Profile

/-- All four rates share one lower cut on the prime field size. -/
def profile : Fin 4 → Profile
  | 0 => ⟨739388604, 536870912, 45, 19, 61, 1082, 547048257, 73469, 79207952074946,
    20823, 68538965276496, 27196901148380629162709⟩
  | 1 => ⟨497436347, 268435456, 41, 26, 75, 1477, 281424558, 92484, 99938685530112,
    66997, 110950441229997, 16499919630251918441260⟩
  | 2 => ⟨334462783, 134217728, 40, 33, 98, 1938, 146250208, 111569, 120853639483199,
    210237, 174959276095513, 9705837177238233756622⟩
  | 3 => ⟨225833878, 67108864, 39, 39, 129, 2296, 77401883, 137144, 149010669239601,
    619875, 259123617204064, 5295324921033134498568⟩

/-- Total-degree ceilings indexed by the top-jet exponent. -/
def cap : Fin 4 → ℕ → ℕ
  | 0, _ => 61
  | 1, b => if b < 8 then 75 else 74
  | 2, b => if b < 9 then 98 else 97
  | 3, b => if b < 8 then 129 else if b < 11 then 128 else 127

/-- Independent ceilings on the top-jet exponent. -/
def top : Fin 4 → ℕ := ![8,11,12,14]

/-- Nonrectangular positive-jet supports: the first-jet exponent is at most this value. -/
def shape : Fin 4 → ℕ → ℕ
  | 0, b => [19,17,15,13,11,8,6,4,2].getD b 0
  | 1, b => [26,24,22,20,18,15,13,11,9,6,4,2].getD b 0
  | 2, b => [32,30,28,25,23,21,18,16,14,11,9,6,3].getD b 0
  | 3, b => [39,36,34,32,29,27,25,22,20,17,15,12,10,7,4].getD b 0
private theorem cap_antitone (i : Fin 4) : Antitone (cap i) := by
  intro a b hab
  fin_cases i <;> dsimp [cap] <;> (try split_ifs) <;> omega
private theorem cap_le (i : Fin 4) (b : ℕ) : cap i b ≤ (profile i).v :=
  (cap_antitone i (Nat.zero_le b)).trans (by fin_cases i <;> decide)
private theorem slots_eq {D L e H : ℕ} {f C : ℕ → ℕ}
    (hb : e + 1 ≤ 2 ^ 8) (ht : ∀ b < e + 1, C b + 1 ≤ 2 ^ 8) :
    PositiveJetSlots.budget D L e H f C = SecondOrderPrimeFieldCuts.balanced
      (fun b => SecondOrderPrimeFieldCuts.balanced (fun t =>
        let q := PositiveJetSlots.width f t b
        (q * (L - D * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (C b + 1) 8) 0 (e + 1) 8 := by
  rw [PositiveJetSlots.budget, ← balanced_cost _ _ hb]
  refine sum_congr rfl fun b h => balanced_cost _ _ (ht b (mem_range.mp h))
private def cell (b f t lo hi : ℕ) : ℕ :=
  min (if b ≤ t then min (t-b) f+1 else 0) (hi-2*b) - (lo-2*b)
private def closedCount : Fin 4 → ℕ → ℕ → ℕ → ℕ
  | 0, t, lo, hi => cell 0 19 t lo hi +
      cell 1 17 t lo hi +
      cell 2 15 t lo hi +
      cell 3 13 t lo hi +
      cell 4 11 t lo hi +
      cell 5 8 t lo hi +
      cell 6 6 t lo hi +
      cell 7 4 t lo hi +
      cell 8 2 t lo hi
  | 1, t, lo, hi => cell 0 26 t lo hi +
      cell 1 24 t lo hi +
      cell 2 22 t lo hi +
      cell 3 20 t lo hi +
      cell 4 18 t lo hi +
      cell 5 15 t lo hi +
      cell 6 13 t lo hi +
      cell 7 11 t lo hi +
      cell 8 9 t lo hi +
      cell 9 6 t lo hi +
      cell 10 4 t lo hi +
      cell 11 2 t lo hi
  | 2, t, lo, hi => cell 0 32 t lo hi +
      cell 1 30 t lo hi +
      cell 2 28 t lo hi +
      cell 3 25 t lo hi +
      cell 4 23 t lo hi +
      cell 5 21 t lo hi +
      cell 6 18 t lo hi +
      cell 7 16 t lo hi +
      cell 8 14 t lo hi +
      cell 9 11 t lo hi +
      cell 10 9 t lo hi +
      cell 11 6 t lo hi +
      cell 12 3 t lo hi
  | 3, t, lo, hi => cell 0 39 t lo hi +
      cell 1 36 t lo hi +
      cell 2 34 t lo hi +
      cell 3 32 t lo hi +
      cell 4 29 t lo hi +
      cell 5 27 t lo hi +
      cell 6 25 t lo hi +
      cell 7 22 t lo hi +
      cell 8 20 t lo hi +
      cell 9 17 t lo hi +
      cell 10 15 t lo hi +
      cell 11 12 t lo hi +
      cell 12 10 t lo hi +
      cell 13 7 t lo hi +
      cell 14 4 t lo hi
private theorem closedCount_eq (i : Fin 4) (t lo hi : ℕ) :
    PositiveJetRank.count (PositiveJetSlots.positiveSet (top i) (shape i)) t lo hi =
      closedCount i t lo hi := by
  rw [PositiveJetSlots.count_eq]
  fin_cases i <;>
    simp [top, shape, closedCount, cell, PositiveJetSlots.width, sum_range_succ]
private theorem rows_eq (i : Fin 4) : let c := profile i
    PositiveJetCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H =
      SecondOrderPrimeFieldCuts.balanced (fun t =>
        SecondOrderPrimeFieldCuts.balanced (fun z =>
          min (countBelow t (c.W+c.m-(z+t)) - countBelow t (c.W-(z+t)))
            (closedCount i t (c.W-z) (c.W+1))) 0 (c.W+c.m) 8 * (c.H+1-t)) 0 (c.v+1) 8 := by
  dsimp only
  rw [PositiveJetCertificate.rowSlots, ← balanced_cost _ _ (by fin_cases i <;> decide)]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [PositiveJetRank.gradeBudget, ← balanced_cost _ _ (by fin_cases i <;> decide)]
  exact sum_congr rfl fun z _ => congrArg _ (closedCount_eq i t _ _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the exact-location class-cap source count.
theorem counts (i : Fin 4) : let c := profile i
    length30 * PositiveJetCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i) := by
  dsimp only
  rw [rows_eq i,
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      have := cap_le i b
      have : (profile i).v + 1 ≤ 2 ^ 8 := by fin_cases i <;> decide
      omega)]
  fin_cases i <;> decide +kernel
private theorem units (i : Fin 4) : let c := profile i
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
private theorem payment (i : Fin 4) : let c := profile i
    c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (top i) 0 (cap i) ≤
      BlsScalarSubgroup.P / 2 ^ 128 := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

set_option maxHeartbeats 2000000 in
-- Specialization of the chain estimate unfolds all three sets of production constants.
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 4) (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile i).k - 1) (profile i).v < ringChar F) :
    let c := profile i
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := profile i
  have hd : 0 < c.k - 1 := by fin_cases i <;> decide
  have hcap (b : ℕ) (_ : b ≤ top i) : (c.k - 1) * cap i b ≤ c.m * c.A :=
    (Nat.mul_le_mul_left _ (cap_le i b)).trans (by fin_cases i <;> decide)
  have hshape : ∀ b ≤ top i, shape i b+2*b ≤ c.W := by
    have hh : ∀ b : Fin (top i+1), shape i b.val+2*b.val ≤ c.W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩
  obtain ⟨cert, he, hsupp⟩ := PositiveJetSlots.certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := top i) (shape i) (cap i)
    (by fin_cases i <;> decide) (show c.k ≤ c.k - 1 + 1 by omega)
    hshape (cap_antitone i) (by fin_cases i <;> decide) hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by fin_cases i <;> decide) (counts i)
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := ClassCapMixedChain.chain_bound chain (by fin_cases i <;> decide : 0 < c.k)
    (le_refl c.H)
    (units i).1 (units i).2.1 (units i).2.2
    (cap i) c.v (top i) 0 cert.jetTotalDegree_le he hsupp
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast payment i
#print axioms counts
#print axioms recover
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Closed safe error counts, in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![334353220, 576305477, 739279041, 847907946]

/-- Gains over `HalfGradedMca` at half rate and `ClassCapColumnMca` at the lower rates. -/
theorem gain (j : Fin 4) :
    safe j = ![334067928, 575795696, 738374265, 846719714] j +
      ![285292, 509781, 904776, 1188232] j := by
  fin_cases j <;> decide
variable {p : ℕ} [Fact p.Prime]

/-- Safety on all injective prime-field grids, without the smoothness assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let c := profile j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : c.A + safe j = 2 ^ 30 := by fin_cases j <;> decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (c.k - 1) c.v < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by fin_cases j <;> decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover j D u w hchar)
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

/-- Existing failure bounds, retaining the stronger half-rate ceiling. -/
def ceiling : Fin 4 → ℕ := ![520093680, 792723457, 926941185, 1000341505]

/-- Bounds on the operational scalar answer for every supplied smooth domain. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  by_cases hj : j = 0
  · subst j
    have fail := McaPoleFailure.production_all D (by simp) (by rwa [ZMod.card]) 1
    rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
    obtain ⟨e, he, hle⟩ := mca_le_of_fail D (by rw [Fintype.card_fin]; decide) fail
    exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; decide)
      (safety hlo D 0) he, hle⟩
  have fail := SponsorPaddedDeepMca.production D (by rwa [ZMod.card]) j 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
  obtain ⟨e, he, hle⟩ :=
    mca_le_of_fail D (by rw [Fintype.card_fin]; fin_cases j <;> decide) fail
  refine ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, ?_⟩
  have hc : SponsorPaddedDeepMca.ceiling j = ceiling j := by
    fin_cases j
    · exact absurd rfl hj
    all_goals rfl
  exact hc ▸ hle
#print axioms safety
#print axioms all_width
#print axioms production
end ProximityGap.PositiveJetMca
