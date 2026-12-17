/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget

/-! # Production MCA safety with revised Taylor supports

These profile changes improve the last three rates. They keep the cubic
parent inequalities fixed and vary the allowed first-jet degrees and
total-degree caps. The rank, interpolation and scalar inequalities are
replayed in the kernel for the specific supports.
-/
set_option autoImplicit false
namespace ProximityGap.ShapedCubicMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824

/-- All constants in sponsor rate order. -/
def profile : Fin 4 → ColumnBudgetMca.Profile
  | 0 => ⟨739067953, 536870912, 45, 19, 61, 1077, 547010722, 75223, 81098425470576, 20824,
      68555419875303, 27156214895657001667180⟩
  | 1 => ⟨497045689, 268435456, 41, 25, 75, 1464, 281342934, 92004, 99430453437461, 66736,
      110570340441823, 16408119104179223438078⟩
  | 2 => ⟨334311779, 134217728, 40, 31, 98, 1933, 146217681, 109984, 119142685147636, 210150,
      174920805902423, 9694620405029828371074⟩
  | 3 => ⟨225564534, 67108864, 39, 39, 129, 2306, 77289513, 132034, 143451616737405, 625424,
      261570956452592, 5333721010020730187677⟩

/-- Upper bound on the total jet degree in each top-jet layer. -/
def cap : Fin 4 → ℕ → ℕ
  | 0, _ => 61
  | 1, b => if b < 9 then 75 else 74
  | 2, b => if b < 9 then 98 else 97
  | 3, b => if b < 7 then 129 else if b < 10 then 128 else if b < 12 then 127 else 125

/-- Last allowed top-jet exponent. -/
def top : Fin 4 → ℕ := ![8,11,12,14]

/-- Allowed first-jet exponents range from zero through this value. -/
def shape : Fin 4 → ℕ → ℕ
  | 0, b => [19,17,15,13,11,9,7,5,2].getD b 0
  | 1, b => [25,23,21,19,17,15,13,11,9,7,5,3].getD b 0
  | 2, b => [31,29,27,25,23,21,19,17,14,11,8,5,2].getD b 0
  | 3, b => [37,36,35,33,31,28,25,22,19,16,13,10,7,4,1].getD b 0

private theorem cap_antitone (i : Fin 4) : Antitone (cap i) := by
  intro a b hab
  fin_cases i <;> dsimp [cap] <;> (try split_ifs) <;> omega
private theorem cap_le (i : Fin 4) (b : ℕ) : cap i b ≤ (profile i).v :=
  (cap_antitone i (Nat.zero_le b)).trans (by fin_cases i <;> decide)

/-- Reuse unchanged covers at half and quarter rate. In the last two rates,
only the nontrivial improvements over a full row or column cover are listed. -/
def topCut (i : Fin 4) (t z : ℕ) : ℕ :=
  match i, t, z with
  | 0, _, _ => CubicParentMca.topCut 0 t z
  | 1, _, _ => CubicParentMca.topCut 1 t z
  | 2, 44, 8 => 1
  | 2, 46, 7 => 2
  | 2, 47, 7 => 1
  | 2, 49, 6 => 2
  | 2, 50, 6 => 1
  | 2, 51, 5 => 3
  | 2, 52, 5 => 2
  | 2, 53, 5 => 1
  | 2, 54, 4 => 3
  | 2, 55, 4 => 2
  | 2, 56, 3 => 4
  | 2, 56, 4 => 1
  | 2, 57, 3 => 3
  | 2, 58, 3 => 2
  | 2, 59, 2 => 4
  | 2, 59, 3 => 1
  | 2, 60, 2 => 3
  | 2, 61, 1 => 5
  | 2, 61, 2 => 2
  | 2, 62, 1 => 4
  | 2, 62, 2 => 1
  | 2, 63, 1 => 3
  | 2, 64, 0 => 5
  | 2, 64, 1 => 2
  | 2, 65, 0 => 4
  | 2, 65, 1 => 1
  | 2, 66, 0 => 3
  | 2, 67, 0 => 2
  | 2, 68, 0 => 1
  | 3, 14, 37 => 1
  | 3, 15, 36 => 1
  | 3, 16, 35 => 1
  | 3, 17, 34 => 1
  | 3, 18, 33 => 1
  | 3, 19, 32 => 1
  | 3, 20, 31 => 1
  | 3, 21, 30 => 1
  | 3, 22, 29 => 1
  | 3, 23, 28 => 1
  | 3, 24, 27 => 1
  | 3, 25, 26 => 1
  | 3, 26, 25 => 1
  | 3, 27, 24 => 1
  | 3, 28, 23 => 1
  | 3, 29, 22 => 1
  | 3, 30, 21 => 1
  | 3, 31, 20 => 1
  | 3, 32, 19 => 1
  | 3, 46, 11 => 1
  | 3, 49, 10 => 1
  | 3, 51, 9 => 1
  | 3, 52, 9 => 1
  | 3, 54, 8 => 1
  | 3, 55, 8 => 1
  | 3, 56, 7 => 1
  | 3, 57, 7 => 1
  | 3, 58, 7 => 1
  | 3, 59, 6 => 1
  | 3, 60, 6 => 1
  | 3, 61, 5 => 2
  | 3, 61, 6 => 1
  | 3, 62, 5 => 1
  | 3, 63, 5 => 1
  | 3, 64, 4 => 2
  | 3, 64, 5 => 1
  | 3, 65, 4 => 1
  | 3, 66, 3 => 2
  | 3, 66, 4 => 1
  | 3, 67, 3 => 2
  | 3, 67, 4 => 1
  | 3, 68, 3 => 1
  | 3, 69, 2 => 2
  | 3, 69, 3 => 1
  | 3, 70, 2 => 2
  | 3, 70, 3 => 1
  | 3, 71, 1 => 2
  | 3, 71, 2 => 1
  | 3, 72, 1 => 2
  | 3, 72, 2 => 1
  | 3, 73, 1 => 2
  | 3, 73, 2 => 1
  | 3, 74, 0 => 2
  | 3, 74, 1 => 1
  | 3, 75, 0 => 2
  | 3, 75, 1 => 1
  | 3, 76, 0 => 2
  | 3, 76, 1 => 1
  | 3, 77, 0 => 1
  | _, _, _ => CubicSupportBudget.defaultCut (profile i).m (profile i).W (top i) (shape i) t z

/-- Powers of the difference, top-jet variable, quadratic and cubic. -/
def parent (i : Fin 4) (t z : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match i, t, z with
  | 0, _, _ => CubicParentMca.parent 0 t z
  | 1, _, _ => CubicParentMca.parent 1 t z
  | 2, 27, 18 => some (0,0,1,0)
  | 2, 28, 17 => some (0,0,2,1)
  | 2, 29, 16 => some (0,0,3,2)
  | 2, 30, 15 => some (0,0,4,3)
  | 2, 30, 16 => some (0,0,1,1)
  | 2, 31, 14 => some (0,0,5,4)
  | 2, 31, 15 => some (0,0,2,2)
  | 2, 32, 14 => some (0,0,3,3)
  | 2, 32, 15 => some (0,0,0,1)
  | 2, 33, 13 => some (0,0,4,4)
  | 2, 33, 14 => some (0,0,1,2)
  | 2, 34, 13 => some (0,0,2,3)
  | 2, 34, 14 => some (0,0,0,1)
  | 2, 35, 12 => some (0,0,3,4)
  | 2, 35, 13 => some (0,0,0,2)
  | 2, 36, 12 => some (0,0,1,3)
  | 2, 36, 13 => some (0,0,0,1)
  | 2, 37, 11 => some (0,0,2,4)
  | 2, 37, 12 => some (0,0,0,2)
  | 2, 38, 11 => some (0,0,0,3)
  | 2, 38, 12 => some (0,0,0,1)
  | 2, 39, 10 => some (0,0,1,4)
  | 2, 39, 11 => some (0,0,0,2)
  | 2, 40, 10 => some (0,0,0,3)
  | 2, 40, 11 => some (0,0,0,1)
  | 2, 41, 9 => some (0,1,0,4)
  | 2, 41, 10 => some (0,0,0,2)
  | 2, 42, 9 => some (0,0,0,3)
  | 2, 42, 10 => some (0,0,0,1)
  | 2, 43, 8 => some (0,2,0,4)
  | 2, 43, 9 => some (0,0,0,2)
  | 2, 44, 8 => some (0,1,0,3)
  | 2, 44, 9 => some (0,0,0,1)
  | 2, 45, 7 => some (0,3,0,4)
  | 2, 45, 8 => some (0,0,0,2)
  | 2, 46, 7 => some (0,2,0,3)
  | 2, 46, 8 => some (0,0,0,1)
  | 2, 47, 6 => some (0,4,0,4)
  | 2, 47, 7 => some (0,1,0,2)
  | 2, 48, 6 => some (0,3,0,3)
  | 2, 48, 7 => some (0,0,0,1)
  | 2, 49, 5 => some (0,5,0,4)
  | 2, 49, 6 => some (0,2,0,2)
  | 2, 50, 5 => some (0,4,0,3)
  | 2, 50, 6 => some (0,1,0,1)
  | 2, 51, 5 => some (0,3,0,2)
  | 2, 52, 4 => some (0,5,0,3)
  | 2, 52, 5 => some (0,2,0,1)
  | 2, 53, 4 => some (0,4,0,2)
  | 2, 54, 4 => some (0,3,0,1)
  | 2, 55, 3 => some (0,5,0,2)
  | 2, 56, 3 => some (0,4,0,1)
  | 2, 58, 2 => some (0,5,0,1)
  | 3, 30, 21 => some (0,1,0,1)
  | 3, 31, 20 => some (0,1,0,2)
  | 3, 32, 19 => some (0,1,0,3)
  | 3, 32, 20 => some (0,0,0,1)
  | 3, 33, 18 => some (0,1,0,4)
  | 3, 33, 19 => some (0,0,0,2)
  | 3, 34, 17 => some (0,1,0,5)
  | 3, 34, 18 => some (0,0,0,3)
  | 3, 34, 19 => some (0,0,0,1)
  | 3, 35, 16 => some (0,1,0,6)
  | 3, 35, 17 => some (0,0,0,4)
  | 3, 35, 18 => some (0,0,0,2)
  | 3, 36, 15 => some (0,1,0,7)
  | 3, 36, 16 => some (0,0,0,5)
  | 3, 36, 17 => some (0,0,0,3)
  | 3, 36, 18 => some (0,0,0,1)
  | 3, 37, 14 => some (0,1,0,8)
  | 3, 37, 15 => some (0,0,0,6)
  | 3, 37, 16 => some (0,0,0,4)
  | 3, 37, 17 => some (0,0,0,2)
  | 3, 38, 13 => some (0,1,0,9)
  | 3, 38, 14 => some (0,0,0,7)
  | 3, 38, 15 => some (0,0,0,5)
  | 3, 38, 16 => some (0,0,0,3)
  | 3, 38, 17 => some (0,0,0,1)
  | 3, 39, 13 => some (0,1,0,8)
  | 3, 39, 14 => some (0,0,0,6)
  | 3, 39, 15 => some (0,0,0,4)
  | 3, 39, 16 => some (0,0,0,2)
  | 3, 40, 12 => some (0,2,0,9)
  | 3, 40, 13 => some (0,1,0,7)
  | 3, 40, 14 => some (0,0,0,5)
  | 3, 40, 15 => some (0,0,0,3)
  | 3, 40, 16 => some (0,0,0,1)
  | 3, 41, 12 => some (0,1,0,8)
  | 3, 41, 13 => some (0,0,0,6)
  | 3, 41, 14 => some (0,0,0,4)
  | 3, 41, 15 => some (0,0,0,2)
  | 3, 42, 11 => some (0,2,0,9)
  | 3, 42, 12 => some (0,1,0,7)
  | 3, 42, 13 => some (0,0,0,5)
  | 3, 42, 14 => some (0,0,0,3)
  | 3, 42, 15 => some (0,0,0,1)
  | 3, 43, 11 => some (0,2,0,8)
  | 3, 43, 12 => some (0,1,0,6)
  | 3, 43, 13 => some (0,0,0,4)
  | 3, 43, 14 => some (0,0,0,2)
  | 3, 44, 10 => some (0,2,0,9)
  | 3, 44, 11 => some (0,1,0,7)
  | 3, 44, 12 => some (0,0,0,5)
  | 3, 44, 13 => some (0,0,0,3)
  | 3, 44, 14 => some (0,0,0,1)
  | 3, 45, 10 => some (0,2,0,8)
  | 3, 45, 11 => some (0,1,0,6)
  | 3, 45, 12 => some (0,0,0,4)
  | 3, 45, 13 => some (0,0,0,2)
  | 3, 46, 10 => some (0,2,0,7)
  | 3, 46, 11 => some (0,1,0,5)
  | 3, 46, 12 => some (0,0,0,3)
  | 3, 46, 13 => some (0,0,0,1)
  | 3, 47, 9 => some (0,2,0,8)
  | 3, 47, 10 => some (0,1,0,6)
  | 3, 47, 11 => some (0,0,0,4)
  | 3, 47, 12 => some (0,0,0,2)
  | 3, 48, 9 => some (0,2,0,7)
  | 3, 48, 10 => some (0,1,0,5)
  | 3, 48, 11 => some (0,0,0,3)
  | 3, 48, 12 => some (0,0,0,1)
  | 3, 49, 9 => some (0,2,0,6)
  | 3, 49, 10 => some (0,1,0,4)
  | 3, 49, 11 => some (0,0,0,2)
  | 3, 50, 8 => some (0,2,0,7)
  | 3, 50, 9 => some (0,1,0,5)
  | 3, 50, 10 => some (0,0,0,3)
  | 3, 50, 11 => some (0,0,0,1)
  | 3, 51, 8 => some (0,2,0,6)
  | 3, 51, 9 => some (0,1,0,4)
  | 3, 51, 10 => some (0,0,0,2)
  | 3, 52, 8 => some (0,2,0,5)
  | 3, 52, 9 => some (0,1,0,3)
  | 3, 52, 10 => some (0,0,0,1)
  | 3, 53, 7 => some (0,2,0,6)
  | 3, 53, 8 => some (0,1,0,4)
  | 3, 53, 9 => some (0,0,0,2)
  | 3, 54, 7 => some (0,2,0,5)
  | 3, 54, 8 => some (0,1,0,3)
  | 3, 54, 9 => some (0,0,0,1)
  | 3, 55, 7 => some (0,2,0,4)
  | 3, 55, 8 => some (0,1,0,2)
  | 3, 56, 6 => some (0,2,0,5)
  | 3, 56, 7 => some (0,1,0,3)
  | 3, 56, 8 => some (0,0,0,1)
  | 3, 57, 6 => some (0,2,0,4)
  | 3, 57, 7 => some (0,1,0,2)
  | 3, 58, 6 => some (0,2,0,3)
  | 3, 58, 7 => some (0,1,0,1)
  | 3, 59, 5 => some (0,2,0,4)
  | 3, 59, 6 => some (0,1,0,2)
  | 3, 60, 5 => some (0,2,0,3)
  | 3, 60, 6 => some (0,1,0,1)
  | 3, 61, 5 => some (0,2,0,2)
  | 3, 62, 4 => some (0,2,0,3)
  | 3, 62, 5 => some (0,1,0,1)
  | 3, 63, 4 => some (0,2,0,2)
  | 3, 64, 4 => some (0,2,0,1)
  | 3, 65, 3 => some (0,2,0,2)
  | 3, 66, 3 => some (0,2,0,1)
  | 3, 68, 2 => some (0,2,0,1)
  | _, _, _ => none

/-- Use a single cut on the top-jet exponent in each displacement block. -/
def cut (i : Fin 4) (t z : ℕ) : ℕ × ℕ := (0, topCut i t z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the exact-location class-cap source count.
theorem counts (i : Fin 4) : let c := profile i
    length30 * CubicParentCertificate.rowSlots c.m c.W
      (top i) (shape i) c.v c.H (cut i) (parent i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i) := by
  dsimp only
  unfold cut
  rw [CubicSupportBudget.rows_eq _ _ _ _ _ _ (topCut i) (parent i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide),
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
  refine ⟨?_, ?_, ?_⟩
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
  have hshape : ∀ b ≤ top i, shape i b + 2 * b ≤ c.W := by
    have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤ c.W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩
  obtain ⟨cert, he, hsupp⟩ := CubicParentSlots.certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := top i) (shape i) (cap i) (cut i) (parent i)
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

/-- Safe error counts at tolerance 2^(-128). -/
def safe : Fin 4 → ℕ := ![334673871,576696135,739430045,848177290]

theorem gain (j : Fin 4) :
    safe j = CubicParentMca.safe j + ![0,458,8825,15785] j := by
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

/-- Improved lower endpoints with the previously proved failure bounds. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D j
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hu⟩

#print axioms gain
#print axioms safety
#print axioms all_width
#print axioms production
end ProximityGap.ShapedCubicMca
