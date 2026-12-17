/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ShiftedCubicMca

/-! # Rebalanced class caps for quarter and sixteenth rate MCA

The existing cubic Taylor supports are retained. Jointly changing the total-degree
caps of the top-jet classes improves the coefficient surplus paid for by the
mixed separant chain. All counts below are evaluated by the kernel.
-/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityGap.RebalancedClassMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824


/-- Rows one and three of the sponsor rate table. -/
def row : Fin 2 → Fin 4 := ![1,3]
abbrev top (i : Fin 2) := ShapedCubicMca.top (row i)
abbrev shape (i : Fin 2) := ShapedCubicMca.shape (row i)
abbrev parent (i : Fin 2) := ShapedCubicMca.parent (row i)
abbrev topCut (i : Fin 2) := ShapedCubicMca.topCut (row i)
abbrev cut (i : Fin 2) := ShapedCubicMca.cut (row i)

/-- Total-degree caps, indexed by the exponent of the second jet. -/
def cap : Fin 2 → ℕ → ℕ
  | 0, b => if b < 8 then 75 else 74
  | 1, b => if b < 8 then 129 else if b < 10 then 128 else
      if b < 12 then 127 else if b < 13 then 126 else 125

private theorem cap_antitone (i : Fin 2) : Antitone (cap i) := by
  intro a b hab
  fin_cases i <;> simp only [cap] <;> split_ifs <;> omega

/-- Exact production parameters. -/
def profile : Fin 2 → ColumnBudgetMca.Profile
  | 0 => ⟨497041248, 268435456, 41, 25, 75, 1474, 281346203, 92004, 99425915208454, 67197,
      111310585591217, 16520850224994848591936⟩
  | 1 => ⟨225561024, 67108864, 39, 39, 129, 2305, 77288845, 132034, 143452514467041, 625193,
      261479181587760, 5331637957151748902447⟩

private theorem cap_le (i : Fin 2) (b : ℕ) : cap i b ≤ (profile i).v :=
  (cap_antitone i (Nat.zero_le b)).trans (by fin_cases i <;> decide)

private def weightedRows (i : Fin 2) (t : ℕ) : ℕ :=
  let c := profile i
  SecondOrderPrimeFieldCuts.balanced (fun z =>
    CubicSupportBudget.block c.m c.W (top i) (shape i) t z (topCut i t z) (parent i t z))
    0 (c.W + c.m) 8 * (c.H + 1 - t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_0 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 0 2 3 =
    237355 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_1 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 2 2 3 =
    904042 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_2 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 4 2 3 =
    1927725 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_3 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 6 3 3 =
    5414947 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_4 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 9 2 3 =
    5577550 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_5 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 11 3 3 =
    11419662 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_6 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 14 2 3 =
    9241958 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_7 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 16 3 3 =
    15062474 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_8 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 19 2 3 =
    10159404 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_9 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 21 2 3 =
    9812621 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_10 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 23 2 3 =
    9176447 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_11 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 25 3 3 =
    12151626 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_12 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 28 2 3 =
    6992454 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_13 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 30 3 3 =
    8954514 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_14 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 33 2 3 =
    5023689 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_15 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 35 3 3 =
    6251241 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_16 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 38 2 3 =
    3390191 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_17 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 40 2 3 =
    2830315 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_18 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 42 2 3 =
    2323557 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_19 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 44 3 3 =
    2651364 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_20 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 47 2 3 =
    1287635 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_21 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 49 3 3 =
    1342449 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_22 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 52 2 3 =
    578977 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_23 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 54 3 3 =
    516936 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_24 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 57 2 3 =
    178614 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_25 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 59 2 3 =
    93429 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_26 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 61 2 3 =
    40995 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_27 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 63 3 3 =
    14115 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_28 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 66 2 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_29 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 68 3 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_30 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 71 2 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk0_31 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 73 3 3 =
    0 := by decide +kernel

private theorem combine0 (f : ℕ → ℕ) :
    SecondOrderPrimeFieldCuts.balanced f 0 76 8 =
    (((((SecondOrderPrimeFieldCuts.balanced f 0 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 2 2 3) +
    (SecondOrderPrimeFieldCuts.balanced f 4 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 6 3 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 9 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 11 3 3) +
    (SecondOrderPrimeFieldCuts.balanced f 14 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 16 3 3))) +
    (((SecondOrderPrimeFieldCuts.balanced f 19 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 21 2 3) +
    (SecondOrderPrimeFieldCuts.balanced f 23 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 25 3 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 28 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 30 3 3) +
    (SecondOrderPrimeFieldCuts.balanced f 33 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 35 3 3)))) +
    ((((SecondOrderPrimeFieldCuts.balanced f 38 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 40 2 3) +
    (SecondOrderPrimeFieldCuts.balanced f 42 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 44 3 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 47 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 49 3 3) +
    (SecondOrderPrimeFieldCuts.balanced f 52 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 54 3 3))) +
    (((SecondOrderPrimeFieldCuts.balanced f 57 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 59 2 3) +
    (SecondOrderPrimeFieldCuts.balanced f 61 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 63 3 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 66 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 68 3 3) +
    (SecondOrderPrimeFieldCuts.balanced f 71 2 3 +
    SecondOrderPrimeFieldCuts.balanced f 73 3 3))))) := by rfl

private theorem row_count0 : SecondOrderPrimeFieldCuts.balanced (weightedRows 0) 0 76 8 =
    133556286 := by
  apply (combine0 (weightedRows 0)).trans
  rw [chunk0_0, chunk0_1, chunk0_2, chunk0_3, chunk0_4, chunk0_5, chunk0_6, chunk0_7,
      chunk0_8, chunk0_9, chunk0_10, chunk0_11, chunk0_12, chunk0_13, chunk0_14, chunk0_15,
      chunk0_16, chunk0_17, chunk0_18, chunk0_19, chunk0_20, chunk0_21, chunk0_22, chunk0_23,
      chunk0_24, chunk0_25, chunk0_26, chunk0_27, chunk0_28, chunk0_29, chunk0_30, chunk0_31]

private theorem rows_value0 :
    CubicParentCertificate.rowSlots (profile 0).m (profile 0).W (top 0) (shape 0)
      (profile 0).v (profile 0).H (cut 0) (parent 0) = 133556286 :=
  (CubicSupportBudget.rows_eq _ _ _ _ _ _ (topCut 0) (parent 0)
    (by decide) (by decide)).trans row_count0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the full interpolation column sum at the proposed agreement count.
private theorem slots_value0 :
    PositiveJetSlots.budget ((profile 0).k - 1) ((profile 0).m * (profile 0).A)
      (top 0) (profile 0).H (shape 0) (cap 0) = 143404970654752499 :=
  (slots_eq (by decide) (by
    intro b _
    have := cap_le 0 b
    have : (profile 0).v + 1 ≤ 2 ^ 8 := by decide
    omega)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_0 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 0 4 3 =
    1693272 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_1 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 4 4 3 =
    7625112 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_2 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 8 4 3 =
    16402584 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_3 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 12 4 3 =
    26224874 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_4 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 16 4 3 =
    33576190 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_5 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 20 4 3 =
    36369106 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_6 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 24 4 3 =
    35813206 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_7 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 28 4 3 =
    33194090 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_8 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 32 4 3 =
    29345374 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_9 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 36 4 3 =
    24362240 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_10 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 40 4 3 =
    18506241 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_11 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 44 4 3 =
    13563612 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_12 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 48 4 3 =
    9572561 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_13 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 52 4 3 =
    6435771 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_14 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 56 4 3 =
    4056576 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_15 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 60 5 3 =
    2708887 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_16 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 65 4 3 =
    942943 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_17 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 69 4 3 =
    328678 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_18 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 73 4 3 =
    49113 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_19 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 77 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_20 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 81 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_21 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 85 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_22 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 89 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_23 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 93 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_24 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 97 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_25 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 101 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_26 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 105 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_27 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 109 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_28 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 113 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_29 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 117 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_30 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 121 4 3 =
    0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel reduces the row counts for the indicated block of grades.
private theorem chunk1_31 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 125 5 3 =
    0 := by decide +kernel

private theorem combine1 (f : ℕ → ℕ) :
    SecondOrderPrimeFieldCuts.balanced f 0 130 8 =
    (((((SecondOrderPrimeFieldCuts.balanced f 0 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 4 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 8 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 12 4 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 16 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 20 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 24 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 28 4 3))) +
    (((SecondOrderPrimeFieldCuts.balanced f 32 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 36 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 40 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 44 4 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 48 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 52 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 56 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 60 5 3)))) +
    ((((SecondOrderPrimeFieldCuts.balanced f 65 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 69 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 73 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 77 4 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 81 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 85 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 89 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 93 4 3))) +
    (((SecondOrderPrimeFieldCuts.balanced f 97 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 101 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 105 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 109 4 3)) +
    ((SecondOrderPrimeFieldCuts.balanced f 113 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 117 4 3) +
    (SecondOrderPrimeFieldCuts.balanced f 121 4 3 +
    SecondOrderPrimeFieldCuts.balanced f 125 5 3))))) := by rfl

private theorem row_count1 : SecondOrderPrimeFieldCuts.balanced (weightedRows 1) 0 130 8 =
    300770430 := by
  apply (combine1 (weightedRows 1)).trans
  rw [chunk1_0, chunk1_1, chunk1_2, chunk1_3, chunk1_4, chunk1_5, chunk1_6, chunk1_7,
      chunk1_8, chunk1_9, chunk1_10, chunk1_11, chunk1_12, chunk1_13, chunk1_14, chunk1_15,
      chunk1_16, chunk1_17, chunk1_18, chunk1_19, chunk1_20, chunk1_21, chunk1_22, chunk1_23,
      chunk1_24, chunk1_25, chunk1_26, chunk1_27, chunk1_28, chunk1_29, chunk1_30, chunk1_31]

private theorem rows_value1 :
    CubicParentCertificate.rowSlots (profile 1).m (profile 1).W (top 1) (shape 1)
      (profile 1).v (profile 1).H (cut 1) (parent 1) = 300770430 :=
  (CubicSupportBudget.rows_eq _ _ _ _ _ _ (topCut 1) (parent 1)
    (by decide) (by decide)).trans row_count1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the full interpolation column sum at the proposed agreement count.
private theorem slots_value1 :
    PositiveJetSlots.budget ((profile 1).k - 1) ((profile 1).m * (profile 1).A)
      (top 1) (profile 1).H (shape 1) (cap 1) = 322949792113188783 :=
  (slots_eq (by decide) (by
    intro b _
    have := cap_le 1 b
    have : (profile 1).v + 1 ≤ 2 ^ 8 := by decide
    omega)).trans (by decide +kernel)

/-- Strict coefficient surplus for each interpolation system. -/
theorem counts (i : Fin 2) : let c := profile i
    length30 * CubicParentCertificate.rowSlots c.m c.W
      (top i) (shape i) c.v c.H (cut i) (parent i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i) := by
  fin_cases i
  · exact lt_of_eq_of_lt (congrArg (fun x => length30 * x) rows_value0)
      (lt_of_lt_of_eq (by decide : length30 * 133556286 < 143404970654752499) slots_value0.symm)
  · exact lt_of_eq_of_lt (congrArg (fun x => length30 * x) rows_value1)
      (lt_of_lt_of_eq (by decide : length30 * 300770430 < 322949792113188783) slots_value1.symm)

def priceThree : Fin 2 → ℕ → ℕ
  | 0, z => [67197, 67151, 67106, 67060, 67015, 66969, 66924, 66878, 66832, 66787, 66741].getD z 0
  | 1, z => [625193, 624922, 624651, 624380, 624108, 623837, 623566, 623295, 623024, 622752,
      622481, 622210, 621939, 621667].getD z 0

def priceTwo : Fin 2 → ℕ → ℕ
  | 0, z => [111310585591217, 111237161119709, 111163736648200, 111090312176691,
      111016887705183, 110943463233674, 110870038762165, 110796614290657, 110723189819148,
      110649765347639, 110576340876131].getD z 0
  | 1, z => [261479181587760, 261369968613885, 261260755640010, 261151542666135,
      261042329692260, 260933116718385, 260823903744509, 260714690770634, 260605477796759,
      260496264822884, 260387051849009, 260277838875134, 260168625901259, 260059412927384].getD z 0
set_option maxRecDepth 10000 in
private theorem units (i : Fin 2) : let c := profile i
    (∀ z < top i, coeffThree length30 c.k c.L c.A (c.H - z) ≤ priceThree i z) ∧
    (∀ z < top i, coeffTwo length30 c.k c.L c.A (c.H - z) ≤ priceTwo i z) ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro z hz
    fin_cases i <;> norm_num [top, row, ShapedCubicMca.top] at hz <;> interval_cases z <;>
      norm_num [profile, priceThree, coeffThree, SharpMixedChain.factor,
        dimensionSensitiveIncidenceProduct, length30]
  · intro z hz
    fin_cases i <;> norm_num [top, row, ShapedCubicMca.top] at hz <;> interval_cases z <;>
      norm_num [profile, priceTwo, coeffTwo, SharpMixedChain.factor,
        dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]

def charge : Fin 2 → ℕ := ![154093908547680011212009227116124079780,
      154094820492063733251533002523608141195]

set_option maxRecDepth 10000 in
theorem payment (i : Fin 2) : let c := profile i
    c.H + ShiftedHeightChain.cost c.k c.B c.v (top i) 0
      (cap i) (priceThree i) (priceTwo i) = charge i ∧
      charge i ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 2000000 in
-- Specialization of the chain estimate unfolds all three sets of production constants.
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 2) (dom : Fin length30 ↪ F)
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
  obtain ⟨cert, he, hsupp, hheight⟩ :=
      CubicParentSlots.certificate_with_height (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := top i) (shape i) (cap i) (cut i) (parent i)
    (by fin_cases i <;> decide) (show c.k ≤ c.k - 1 + 1 by omega)
    hshape (cap_antitone i) (by fin_cases i <;> decide) hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by fin_cases i <;> decide) (counts i)
  apply ActualHeightAgreement.line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := ShiftedHeightChain.chain_bound chain (by fin_cases i <;> decide : 0 < c.k)
    (units i).1 (units i).2.1 (units i).2.2
    (cap i) c.v (top i) 0 cert.jetTotalDegree_le he hsupp
    (show ShiftedJetHeight.Stays cert.Q c.H 0 from hheight) (le_refl _)
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast ((payment i).1.le.trans (payment i).2)
#print axioms payment
#print axioms counts
#print axioms recover
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error counts at tolerance 2^(-128). -/
def safe : Fin 2 → ℕ := ![576700576,848180800]

theorem gain (j : Fin 2) :
    safe j = ShiftedCubicMca.safe (row j) + ![591,378] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety on all injective prime-field grids, without the smoothness assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 2) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) (row j)))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let c := profile j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) (row j) = c.k := by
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
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 2) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) (row j)) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D j

/-- Improved lower endpoints with the previously proved failure bounds. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 2) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) (row j)) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling (row j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := ShiftedCubicMca.production hlo hhi D (row j)
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hu⟩

#print axioms gain
#print axioms safety
#print axioms all_width
#print axioms production
end ProximityGap.RebalancedClassMca
