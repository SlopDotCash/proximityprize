/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradeDependentSlots
import ArkLib.Research.ProximityGap.Frontier.ShiftedCubicMca

/-! # Half-rate MCA improvement from nested grade supports

Only high total degrees lose selected boundary monomials. The grade-dependent
rank theorem saves their local constraints without discarding the same positive
pairs at lower degrees. The recovery caps and shifted scalar-height argument
are those of `ShiftedCubicMca`; all new counts are kernel evaluated.
-/
set_option autoImplicit false
-- Check the arithmetic chunks sequentially to bound elaboration memory.
set_option Elab.async false
namespace ProximityGap.GradeDependentHalfMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824

/-- Production parameters for rate one half. -/
def profile : ColumnBudgetMca.Profile :=
  ⟨739035165, 536870912, 44, 19, 60, 1140, 547008121, 71392, 76940063166959, 22053,
    72514563613954, 28752309285035320368061⟩

/-- Three nested cuts at total degrees 55, 57 and 59. -/
def shape (t b : ℕ) : ℕ := ShapedCubicMca.shape 0 b -
  (if b = 0 then (if 55 ≤ t then 1 else 0) + (if 57 ≤ t then 1 else 0) +
      (if 59 ≤ t then 1 else 0)
   else if b = 1 then (if 57 ≤ t then 1 else 0) + (if 59 ≤ t then 1 else 0)
   else if b = 2 then (if 59 ≤ t then 1 else 0) else 0)

private theorem nested (b : ℕ) : Antitone (fun t => shape t b) := by
  intro s t hst
  change shape t b ≤ shape s b
  unfold shape
  split_ifs <;> omega

private theorem shape_bound (t b : ℕ) (hb : b ≤ 8) : shape t b + 2 * b ≤ 19 := by
  have hh : ShapedCubicMca.shape 0 b + 2 * b ≤ 19 := by
    interval_cases b <;> decide
  exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans hh

/-- Rectangular row covers, including the cuts on the altered top grades. -/
def topCut (t z : ℕ) : ℕ :=
  match t, z with
  | 45, 5 => 1
  | 47, 4 => 2
  | 48, 4 => 1
  | 49, 3 => 3
  | 50, 3 => 2
  | 51, 2 => 4
  | 51, 3 => 1
  | 52, 2 => 3
  | 53, 1 => 5
  | 53, 2 => 2
  | 54, 1 => 4
  | 54, 2 => 1
  | 55, 1 => 3
  | 55, 2 => 1
  | 56, 0 => 5
  | 56, 1 => 2
  | 56, 2 => 1
  | 57, 0 => 4
  | 57, 1 => 2
  | 57, 2 => 1
  | 58, 0 => 3
  | 58, 1 => 2
  | 58, 2 => 1
  | 59, 0 => 3
  | 59, 1 => 2
  | 59, 2 => 1
  | 60, 0 => 3
  | 60, 1 => 2
  | 60, 2 => 1
  | _, _ => CubicSupportBudget.defaultCut 44 19 8 (shape t) t z

def cut (t z : ℕ) : ℕ × ℕ := (0, topCut t z)

/-- Common parents certified separately in each displacement block. -/
def parent (t z : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match t, z with
  | 12, 32 => some (1,0,0,0)
  | 13, 31 => some (1,0,0,0)
  | 14, 30 => some (1,0,0,0)
  | 15, 29 => some (1,0,0,0)
  | 16, 28 => some (1,0,0,0)
  | 17, 27 => some (1,0,0,0)
  | 18, 26 => some (1,0,0,0)
  | 19, 25 => some (1,0,0,0)
  | 20, 24 => some (1,0,0,0)
  | 21, 23 => some (1,0,0,0)
  | 22, 22 => some (1,0,0,0)
  | 23, 21 => some (1,0,0,0)
  | 24, 20 => some (1,0,0,0)
  | 25, 19 => some (1,0,0,0)
  | 26, 18 => some (1,0,0,0)
  | 27, 17 => some (1,0,0,0)
  | 28, 16 => some (1,0,1,0)
  | 29, 15 => some (1,0,2,0)
  | 30, 14 => some (1,0,3,0)
  | 31, 13 => some (1,0,4,0)
  | 31, 14 => some (0,0,1,0)
  | 32, 12 => some (1,0,5,0)
  | 32, 13 => some (0,0,2,0)
  | 33, 12 => some (0,0,3,0)
  | 34, 11 => some (0,0,4,0)
  | 34, 12 => some (0,0,1,0)
  | 35, 10 => some (0,0,5,0)
  | 35, 11 => some (0,0,2,0)
  | 36, 10 => some (0,0,3,0)
  | 37, 9 => some (0,0,4,0)
  | 37, 10 => some (0,0,1,0)
  | 38, 9 => some (0,0,2,0)
  | 39, 8 => some (0,0,3,0)
  | 40, 8 => some (0,0,1,0)
  | 41, 7 => some (0,0,2,0)
  | 43, 6 => some (0,0,1,0)
  | _, _ => none

private theorem rows_eq (m W e v H : ℕ) (f : ℕ → ℕ → ℕ)
    (c : ℕ → ℕ → ℕ) (p : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hv : v + 1 ≤ 2 ^ 8) (hw : W + m ≤ 2 ^ 8) :
    GradeDependentCertificate.rowSlots m W e f v H (fun t z => (0, c t z)) p =
      SecondOrderPrimeFieldCuts.balanced (fun t =>
        SecondOrderPrimeFieldCuts.balanced (fun z =>
          CubicSupportBudget.block m W e (f t) t z (c t z) (p t z))
          0 (W + m) 8 * (H + 1 - t)) 0 (v + 1) 8 := by
  rw [GradeDependentCertificate.rowSlots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ hw]
  exact sum_congr rfl fun z _ => CubicSupportBudget.block_eq m W e (f t) t z (c t z) (p t z)

private theorem slots_eq {D L e H : ℕ} {f : ℕ → ℕ → ℕ} {C : ℕ → ℕ}
    (hb : e + 1 ≤ 2 ^ 8) (ht : ∀ b < e + 1, C b + 1 ≤ 2 ^ 8) :
    GradeDependentSlots.budget D L e H f C = SecondOrderPrimeFieldCuts.balanced
      (fun b => SecondOrderPrimeFieldCuts.balanced (fun t =>
        let q := PositiveJetSlots.width (f t) t b
        (q * (L - D * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (C b + 1) 8) 0 (e + 1) 8 := by
  rw [GradeDependentSlots.budget, ← balanced_cost _ _ hb]
  refine sum_congr rfl fun b h => balanced_cost _ _ (ht b (mem_range.mp h))

private def weightedGradeRows (t : ℕ) : ℕ :=
  SecondOrderPrimeFieldCuts.balanced (fun z =>
    CubicSupportBudget.block 44 19 8 (shape t) t z (topCut t z) (parent t z))
    0 63 8 * (1141 - t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk0 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 0 3 4 =
    484292 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk1 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 3 4 4 =
    3286804 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk2 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 7 4 4 =
    7908030 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk3 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 11 4 4 =
    11619470 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk4 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 15 3 4 =
    9505130 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk5 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 18 4 4 =
    11731386 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk6 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 22 4 4 =
    9805480 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk7 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 26 4 4 =
    7887439 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk8 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 30 3 4 =
    4725463 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk9 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 33 4 4 =
    4867925 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk10 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 37 4 4 =
    3445676 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk11 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 41 4 4 =
    2277484 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk12 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 45 4 4 =
    1362876 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk13 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 49 4 4 =
    699164 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk14 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 53 4 4 =
    271719 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem row_chunk15 : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 57 4 4 =
    40088 := by decide +kernel

private theorem combine_rows (f : ℕ → ℕ) :
    SecondOrderPrimeFieldCuts.balanced f 0 61 8 =
    ((((SecondOrderPrimeFieldCuts.balanced f 0 3 4 +
    SecondOrderPrimeFieldCuts.balanced f 3 4 4) +
    (SecondOrderPrimeFieldCuts.balanced f 7 4 4 +
    SecondOrderPrimeFieldCuts.balanced f 11 4 4)) +
    ((SecondOrderPrimeFieldCuts.balanced f 15 3 4 +
    SecondOrderPrimeFieldCuts.balanced f 18 4 4) +
    (SecondOrderPrimeFieldCuts.balanced f 22 4 4 +
    SecondOrderPrimeFieldCuts.balanced f 26 4 4))) +
    (((SecondOrderPrimeFieldCuts.balanced f 30 3 4 +
    SecondOrderPrimeFieldCuts.balanced f 33 4 4) +
    (SecondOrderPrimeFieldCuts.balanced f 37 4 4 +
    SecondOrderPrimeFieldCuts.balanced f 41 4 4)) +
    ((SecondOrderPrimeFieldCuts.balanced f 45 4 4 +
    SecondOrderPrimeFieldCuts.balanced f 49 4 4) +
    (SecondOrderPrimeFieldCuts.balanced f 53 4 4 +
    SecondOrderPrimeFieldCuts.balanced f 57 4 4)))) := by rfl

private theorem row_count : SecondOrderPrimeFieldCuts.balanced weightedGradeRows 0 61 8 =
    79918426 := by
  apply (combine_rows weightedGradeRows).trans
  rw [row_chunk0, row_chunk1, row_chunk2, row_chunk3, row_chunk4, row_chunk5,
    row_chunk6, row_chunk7, row_chunk8, row_chunk9, row_chunk10, row_chunk11,
    row_chunk12, row_chunk13, row_chunk14, row_chunk15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Combine the grade-wise rank tables at production length.
private theorem rows_value :
    GradeDependentCertificate.rowSlots profile.m profile.W 8 shape profile.v profile.H cut parent =
      79918426 :=
  (rows_eq profile.m profile.W 8 profile.v profile.H shape topCut parent
    (by decide) (by decide)).trans row_count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the full interpolation column sum at the proposed agreement count.
private theorem slots_value :
    GradeDependentSlots.budget (profile.k - 1) (profile.m * profile.A) 8 profile.H
      shape (fun _ => 60) = 85811756519764697 :=
  (slots_eq (by decide) (by intros; decide)).trans (by decide +kernel)

/-- Strict coefficient surplus for the actual grade-dependent matrix ranks. -/
theorem counts : let c := profile
    length30 * GradeDependentCertificate.rowSlots c.m c.W 8 shape c.v c.H cut parent <
      GradeDependentSlots.budget (c.k - 1) (c.m * c.A) 8 c.H shape (fun _ => 60) := by
  exact lt_of_eq_of_lt (congrArg (fun x => length30 * x) rows_value)
    (lt_of_lt_of_eq (by decide : length30 * 79918426 < 85811756519764697) slots_value.symm)

/-- Rounded incidence prices after each top-jet derivative. -/
def priceThree (z : ℕ) : ℕ := [22053, 22034, 22015, 21995, 21976, 21957, 21937, 21918].getD z 0
def priceTwo (z : ℕ) : ℕ :=
  [72514563613954, 72452250300107, 72389936986261, 72327623672415,
    72265310358568, 72202997044722, 72140683730875, 72078370417029].getD z 0

set_option maxRecDepth 10000 in
private theorem units : let c := profile
    (∀ z < 8, coeffThree length30 c.k c.L c.A (c.H - z) ≤ priceThree z) ∧
    (∀ z < 8, coeffTwo length30 c.k c.L c.A (c.H - z) ≤ priceTwo z) ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro z hz
    interval_cases z <;> norm_num [profile, priceThree, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro z hz
    interval_cases z <;> norm_num [profile, priceTwo, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals norm_num [profile, stageUnit, dimensionSensitiveIncidenceProduct, length30]

/-- Fully paid scalar exception bound. -/
def charge : ℕ := 154085853944870046270943965407645265390

set_option maxRecDepth 10000 in
theorem payment : let c := profile
    c.H + ShiftedHeightChain.cost c.k c.B c.v 8 0
      (fun _ => 60) priceThree priceTwo = charge ∧
      charge ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the integer envelopes and the aggregate charge in one certificate.
open Classical in
/-- Exact correlated agreement outside the BLS scalar exception budget. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (profile.k - 1) profile.v < ringChar F) :
    let c := profile
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := profile
  obtain ⟨cert, he, hsupp, hheight⟩ :=
    GradeDependentSlots.certificate_with_height (D := c.k - 1) (k := c.k) (H := c.H)
      (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := 8) shape (fun _ => 60) cut parent
      (by decide) (by decide) shape_bound nested (fun _ _ _ => le_refl _)
      (by decide) (by intros; decide) dom
      (fun x => powerBatchedCoordinate (ℓ := 1)
        fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
      (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  apply ActualHeightAgreement.line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by decide) (by decide) (by decide) hchar
  intro stages term chain
  have hsum := ShiftedHeightChain.chain_bound chain (by decide : 0 < c.k)
    units.1 units.2.1 units.2.2
    (fun _ => 60) c.v 8 0 cert.jetTotalDegree_le he hsupp
    (show ShiftedJetHeight.Stays cert.Q c.H 0 from hheight) (le_refl _)
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast (payment.1.le.trans payment.2)

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Half-rate safe errors at tolerance two to the minus 128. -/
def safe : ℕ := 334706659

theorem gain : safe = ShiftedCubicMca.safe 0 + 29064 := by decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety on every injective prime-field grid above the BLS field floor. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 0))
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]; decide
  have ha : profile.A + safe = 2 ^ 30 := by decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (profile.k - 1) profile.v < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  rw [hk]
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- The improved safe count holds at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 0) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) safe) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- The new lower endpoint with the established smooth-domain failure bound. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) = some e ∧
      safe + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling 0 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := ShiftedCubicMca.production hlo hhi D 0
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hu⟩

#print axioms counts
#print axioms payment
#print axioms recover
#print axioms gain
#print axioms safety
#print axioms all_width
#print axioms production
end ProximityGap.GradeDependentHalfMca
