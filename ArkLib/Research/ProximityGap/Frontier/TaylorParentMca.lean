/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorParentSlots
import ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverSlots
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction
import ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
/-! # Operational MCA bounds using a common quadratic Taylor parent

Unconditional BLS-budget safety on every injective prime-field grid of
length `2^30`, at every positive width. Three counts improve; the
sixteenth-rate count is retained. The exact thresholds remain open.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorParentMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824

/-- Reuse the numerical profile interface of the full-support construction. -/
abbrev Profile := ColumnBudgetMca.Profile

/-- All four rates share one lower cut on the prime field size. -/
def profile : Fin 4 → Profile
  | 0 => ⟨739118308, 536870912, 44, 18, 60, 1138, 547048257, 67274, 72510589723239,
      21990, 72298641045378, 28681411125386342102812⟩
  | 1 => ⟨497077409, 268435456, 41, 25, 75, 1454, 281424558, 91533, 98926792880811,
      66271, 109781272300454, 16295884802477808382881⟩
  | 2 => ⟨334400770, 134217728, 40, 33, 98, 1936, 146250208, 111067,
      120314295381755, 210219, 174945136463195, 9702028721652065898399⟩
  | 3 => ⟨225774454, 67108864, 39, 39, 129, 2293, 77401883, 137477, 149374049997447,
      619776, 259084148838523, 5292512366349400163686⟩

/-- Total-degree ceilings, retained in the mixed separant charge. -/
def cap : Fin 4 → ℕ → ℕ
  | 0, _ => 60
  | 1, _ => 75
  | 2, b => if b < 9 then 98 else 97
  | 3, b => if b < 8 then 129 else if b < 11 then 128 else 127

/-- Top exponents. -/
def top : Fin 4 → ℕ := ![8,11,12,14]

/-- Shaped positive supports. -/
def shape : Fin 4 → ℕ → ℕ
  | 0, b => [18,16,14,12,10,8,6,4,2].getD b 0
  | 1, b => [25,23,21,19,17,15,13,11,9,7,5,2].getD b 0
  | 2, b => [31,29,27,25,23,21,18,16,14,11,9,6,4].getD b 0
  | 3, b => [37,36,34,32,30,27,25,23,20,18,15,12,10,7,4].getD b 0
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
  min (if b ≤ t then min (t - b) f + 1 else 0) (hi - 2 * b) - (lo - 2 * b)
private def lowClosed : Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, t, lo, hi, cut => (if 0 < cut then cell 0 18 t lo hi else 0) +
      (if 1 < cut then cell 1 16 t lo hi else 0) +
      (if 2 < cut then cell 2 14 t lo hi else 0) +
      (if 3 < cut then cell 3 12 t lo hi else 0) +
      (if 4 < cut then cell 4 10 t lo hi else 0) +
      (if 5 < cut then cell 5 8 t lo hi else 0) +
      (if 6 < cut then cell 6 6 t lo hi else 0) +
      (if 7 < cut then cell 7 4 t lo hi else 0) +
      (if 8 < cut then cell 8 2 t lo hi else 0)
  | 1, t, lo, hi, cut => (if 0 < cut then cell 0 25 t lo hi else 0) +
      (if 1 < cut then cell 1 23 t lo hi else 0) +
      (if 2 < cut then cell 2 21 t lo hi else 0) +
      (if 3 < cut then cell 3 19 t lo hi else 0) +
      (if 4 < cut then cell 4 17 t lo hi else 0) +
      (if 5 < cut then cell 5 15 t lo hi else 0) +
      (if 6 < cut then cell 6 13 t lo hi else 0) +
      (if 7 < cut then cell 7 11 t lo hi else 0) +
      (if 8 < cut then cell 8 9 t lo hi else 0) +
      (if 9 < cut then cell 9 7 t lo hi else 0) +
      (if 10 < cut then cell 10 5 t lo hi else 0) +
      (if 11 < cut then cell 11 2 t lo hi else 0)
  | 2, t, lo, hi, cut => (if 0 < cut then cell 0 31 t lo hi else 0) +
      (if 1 < cut then cell 1 29 t lo hi else 0) +
      (if 2 < cut then cell 2 27 t lo hi else 0) +
      (if 3 < cut then cell 3 25 t lo hi else 0) +
      (if 4 < cut then cell 4 23 t lo hi else 0) +
      (if 5 < cut then cell 5 21 t lo hi else 0) +
      (if 6 < cut then cell 6 18 t lo hi else 0) +
      (if 7 < cut then cell 7 16 t lo hi else 0) +
      (if 8 < cut then cell 8 14 t lo hi else 0) +
      (if 9 < cut then cell 9 11 t lo hi else 0) +
      (if 10 < cut then cell 10 9 t lo hi else 0) +
      (if 11 < cut then cell 11 6 t lo hi else 0) +
      (if 12 < cut then cell 12 4 t lo hi else 0)
  | 3, t, lo, hi, cut => (if 0 < cut then cell 0 37 t lo hi else 0) +
      (if 1 < cut then cell 1 36 t lo hi else 0) +
      (if 2 < cut then cell 2 34 t lo hi else 0) +
      (if 3 < cut then cell 3 32 t lo hi else 0) +
      (if 4 < cut then cell 4 30 t lo hi else 0) +
      (if 5 < cut then cell 5 27 t lo hi else 0) +
      (if 6 < cut then cell 6 25 t lo hi else 0) +
      (if 7 < cut then cell 7 23 t lo hi else 0) +
      (if 8 < cut then cell 8 20 t lo hi else 0) +
      (if 9 < cut then cell 9 18 t lo hi else 0) +
      (if 10 < cut then cell 10 15 t lo hi else 0) +
      (if 11 < cut then cell 11 12 t lo hi else 0) +
      (if 12 < cut then cell 12 10 t lo hi else 0) +
      (if 13 < cut then cell 13 7 t lo hi else 0) +
      (if 14 < cut then cell 14 4 t lo hi else 0)
private theorem lowClosed_eq (i : Fin 4) (t lo hi b : ℕ) :
    PositiveJetRank.count ((PositiveJetSlots.positiveSet (top i) (shape i)).filter
      fun q => q.2 < b) t lo hi = lowClosed i t lo hi b := by
  rw [PositiveJetCoverSlots.low_count]
  fin_cases i <;>
    simp [top, shape, lowClosed, cell, PositiveJetSlots.width, sum_range_succ]

/-- Sparse corrections to the blockwise minimum row/column cover. -/
def topCut (i : Fin 4) (t z : ℕ) : ℕ :=
  match i, t, z with
  | 0, 44, 5 => 1
  | 0, 46, 4 => 2
  | 0, 47, 4 => 1
  | 0, 48, 3 => 3
  | 0, 49, 3 => 2
  | 0, 50, 2 => 4
  | 0, 50, 3 => 1
  | 0, 51, 2 => 3
  | 0, 52, 1 => 5
  | 0, 52, 2 => 2
  | 0, 53, 1 => 4
  | 0, 53, 2 => 1
  | 0, 54, 0 => 6
  | 0, 54, 1 => 3
  | 0, 55, 0 => 5
  | 0, 55, 1 => 2
  | 0, 56, 0 => 4
  | 0, 56, 1 => 1
  | 0, 57, 0 => 3
  | 0, 58, 0 => 2
  | 0, 59, 0 => 1
  | 1, 41, 7 => 2
  | 1, 42, 7 => 1
  | 1, 43, 6 => 3
  | 1, 44, 6 => 2
  | 1, 45, 5 => 4
  | 1, 45, 6 => 1
  | 1, 46, 5 => 3
  | 1, 47, 4 => 5
  | 1, 47, 5 => 2
  | 1, 48, 4 => 4
  | 1, 48, 5 => 1
  | 1, 49, 3 => 6
  | 1, 49, 4 => 3
  | 1, 50, 3 => 5
  | 1, 50, 4 => 2
  | 1, 51, 2 => 7
  | 1, 51, 3 => 4
  | 1, 51, 4 => 1
  | 1, 52, 2 => 6
  | 1, 52, 3 => 3
  | 1, 53, 1 => 8
  | 1, 53, 2 => 5
  | 1, 53, 3 => 2
  | 1, 54, 1 => 7
  | 1, 54, 2 => 4
  | 1, 54, 3 => 1
  | 1, 55, 1 => 6
  | 1, 55, 2 => 3
  | 1, 56, 0 => 8
  | 1, 56, 1 => 5
  | 1, 56, 2 => 2
  | 1, 57, 0 => 7
  | 1, 57, 1 => 4
  | 1, 57, 2 => 1
  | 1, 58, 0 => 6
  | 1, 58, 1 => 3
  | 1, 59, 0 => 5
  | 1, 59, 1 => 2
  | 1, 60, 0 => 4
  | 1, 60, 1 => 1
  | 1, 61, 0 => 3
  | 1, 62, 0 => 2
  | 1, 63, 0 => 1
  | 2, 44, 10 => 1
  | 2, 46, 9 => 2
  | 2, 47, 9 => 1
  | 2, 48, 8 => 3
  | 2, 49, 8 => 2
  | 2, 50, 8 => 1
  | 2, 51, 7 => 3
  | 2, 52, 7 => 2
  | 2, 53, 6 => 4
  | 2, 53, 7 => 1
  | 2, 54, 6 => 3
  | 2, 55, 6 => 2
  | 2, 56, 5 => 4
  | 2, 56, 6 => 1
  | 2, 57, 5 => 3
  | 2, 58, 5 => 2
  | 2, 59, 4 => 4
  | 2, 59, 5 => 1
  | 2, 60, 4 => 3
  | 2, 61, 4 => 2
  | 2, 62, 3 => 4
  | 2, 62, 4 => 1
  | 2, 63, 3 => 3
  | 2, 64, 3 => 2
  | 2, 65, 3 => 1
  | 2, 66, 2 => 3
  | 2, 67, 2 => 2
  | 2, 68, 2 => 1
  | 3, 14, 37 => 1
  | 3, 15, 36 => 1
  | 3, 16, 35 => 1
  | 3, 17, 33 => 2
  | 3, 17, 34 => 1
  | 3, 18, 32 => 2
  | 3, 18, 33 => 1
  | 3, 19, 31 => 2
  | 3, 19, 32 => 1
  | 3, 20, 30 => 2
  | 3, 20, 31 => 1
  | 3, 21, 29 => 2
  | 3, 21, 30 => 1
  | 3, 22, 28 => 2
  | 3, 22, 29 => 1
  | 3, 23, 27 => 2
  | 3, 23, 28 => 1
  | 3, 24, 26 => 2
  | 3, 24, 27 => 1
  | 3, 25, 25 => 2
  | 3, 25, 26 => 1
  | 3, 26, 24 => 2
  | 3, 26, 25 => 1
  | 3, 27, 23 => 2
  | 3, 27, 24 => 1
  | 3, 28, 22 => 2
  | 3, 28, 23 => 1
  | 3, 29, 21 => 2
  | 3, 29, 22 => 1
  | 3, 30, 20 => 2
  | 3, 30, 21 => 1
  | 3, 31, 19 => 2
  | 3, 31, 20 => 1
  | 3, 32, 19 => 1
  | 3, 33, 18 => 1
  | 3, 34, 17 => 1
  | 3, 35, 16 => 1
  | 3, 43, 12 => 1
  | 3, 45, 11 => 1
  | 3, 46, 11 => 1
  | 3, 47, 10 => 1
  | 3, 48, 10 => 1
  | 3, 49, 10 => 1
  | 3, 50, 9 => 1
  | 3, 51, 9 => 1
  | 3, 52, 8 => 2
  | 3, 52, 9 => 1
  | 3, 53, 8 => 1
  | 3, 54, 8 => 1
  | 3, 55, 7 => 2
  | 3, 55, 8 => 1
  | 3, 56, 7 => 1
  | 3, 57, 6 => 3
  | 3, 57, 7 => 1
  | 3, 58, 6 => 2
  | 3, 58, 7 => 1
  | 3, 59, 6 => 1
  | 3, 60, 5 => 3
  | 3, 60, 6 => 1
  | 3, 61, 5 => 2
  | 3, 61, 6 => 1
  | 3, 62, 5 => 1
  | 3, 63, 4 => 3
  | 3, 63, 5 => 1
  | 3, 64, 4 => 2
  | 3, 64, 5 => 1
  | 3, 65, 4 => 1
  | 3, 66, 3 => 3
  | 3, 66, 4 => 1
  | 3, 67, 3 => 2
  | 3, 67, 4 => 1
  | 3, 68, 3 => 1
  | 3, 69, 2 => 3
  | 3, 69, 3 => 1
  | 3, 70, 2 => 2
  | 3, 70, 3 => 1
  | 3, 71, 2 => 1
  | 3, 72, 2 => 1
  | 3, 73, 1 => 2
  | 3, 73, 2 => 1
  | 3, 74, 1 => 1
  | 3, 75, 1 => 1
  | 3, 76, 1 => 1
  | _, _, _ =>
    let c := profile i
    if countBelow t (c.W + c.m - (z + t)) - countBelow t (c.W - (z + t)) ≤
      lowClosed i t (c.W - z) (c.W + 1) (top i + 1) then 0 else t + 1

/-- Selected common parents; all other blocks use rectangular covers. -/
def parent (i : Fin 4) (t z : ℕ) : Option (ℕ × ℕ) :=
  match i, t, z with
  | 0, 29, 15 => some (0,1)
  | 0, 30, 14 => some (0,2)
  | 0, 31, 13 => some (0,3)
  | 0, 32, 12 => some (0,4)
  | 0, 32, 13 => some (0,1)
  | 0, 33, 11 => some (0,5)
  | 0, 33, 12 => some (0,2)
  | 0, 34, 10 => some (0,6)
  | 0, 34, 11 => some (0,3)
  | 0, 35, 10 => some (0,4)
  | 0, 35, 11 => some (0,1)
  | 0, 36, 9 => some (0,5)
  | 0, 36, 10 => some (0,2)
  | 0, 37, 9 => some (0,3)
  | 0, 38, 8 => some (0,4)
  | 0, 38, 9 => some (0,1)
  | 0, 39, 8 => some (0,2)
  | 0, 40, 7 => some (0,3)
  | 0, 41, 7 => some (0,1)
  | 0, 42, 6 => some (0,2)
  | 0, 44, 5 => some (1,1)
  | 1, 19, 22 => some (0,1)
  | 1, 20, 21 => some (0,2)
  | 1, 21, 20 => some (0,3)
  | 1, 22, 19 => some (0,4)
  | 1, 22, 20 => some (0,1)
  | 1, 23, 18 => some (0,5)
  | 1, 23, 19 => some (0,2)
  | 1, 24, 17 => some (0,6)
  | 1, 24, 18 => some (0,3)
  | 1, 25, 16 => some (0,7)
  | 1, 25, 17 => some (0,4)
  | 1, 25, 18 => some (0,1)
  | 1, 26, 16 => some (0,5)
  | 1, 26, 17 => some (0,2)
  | 1, 27, 15 => some (0,6)
  | 1, 27, 16 => some (0,3)
  | 1, 28, 14 => some (0,7)
  | 1, 28, 15 => some (0,4)
  | 1, 28, 16 => some (0,1)
  | 1, 29, 13 => some (0,8)
  | 1, 29, 14 => some (0,5)
  | 1, 29, 15 => some (0,2)
  | 1, 30, 13 => some (0,6)
  | 1, 30, 14 => some (0,3)
  | 1, 31, 12 => some (0,7)
  | 1, 31, 13 => some (0,4)
  | 1, 31, 14 => some (0,1)
  | 1, 32, 12 => some (0,5)
  | 1, 32, 13 => some (0,2)
  | 1, 33, 11 => some (0,6)
  | 1, 33, 12 => some (0,3)
  | 1, 34, 11 => some (0,4)
  | 1, 34, 12 => some (0,1)
  | 1, 35, 10 => some (0,5)
  | 1, 35, 11 => some (0,2)
  | 1, 36, 10 => some (0,3)
  | 1, 37, 9 => some (0,4)
  | 1, 37, 10 => some (0,1)
  | 1, 38, 9 => some (0,2)
  | 1, 39, 8 => some (1,3)
  | 1, 40, 8 => some (0,1)
  | 1, 41, 7 => some (2,2)
  | 1, 43, 6 => some (3,1)
  | 2, 25, 22 => some (0,1)
  | 2, 26, 21 => some (0,2)
  | 2, 27, 20 => some (0,3)
  | 2, 28, 19 => some (0,4)
  | 2, 29, 18 => some (0,5)
  | 2, 30, 18 => some (0,1)
  | 2, 31, 17 => some (0,2)
  | 2, 32, 16 => some (0,3)
  | 2, 33, 16 => some (0,1)
  | 2, 34, 15 => some (0,2)
  | 2, 36, 14 => some (0,1)
  | _, _, _ => none

/-- Rectangular covers use only the top-exponent cut on these profiles. -/
def cut (i : Fin 4) (t z : ℕ) : ℕ × ℕ := (0, topCut i t z)

private theorem fullClosed_eq (i : Fin 4) (t lo hi : ℕ) :
    PositiveJetRank.count (PositiveJetSlots.positiveSet (top i) (shape i)) t lo hi =
      lowClosed i t lo hi (top i + 1) := by
  rw [PositiveJetSlots.count_eq]
  fin_cases i <;> simp [top, shape, lowClosed, cell, PositiveJetSlots.width, sum_range_succ]

private def closedCost (i : Fin 4) (t z : ℕ) : ℕ :=
  let c := profile i
  let cover := PositiveJetCoverRank.highCount t (c.W - (z + t))
    (c.W + c.m - (z + t)) 0 (topCut i t z) +
    lowClosed i t (c.W - z) (c.W + 1) (topCut i t z)
  match parent i t z with
  | none => cover
  | some (a,b) => min cover (lowClosed i t (c.W - z) (c.W + 1) (top i + 1) +
      countBelow (t - a - 2 * b) (c.W + c.m - (z + t) - (a + 2 * b)) -
      (TaylorParentSupport.residualPairs (top i) (shape i) t (c.W - z) c.W a b).card)

private theorem block_eq (i : Fin 4) (t z : ℕ) :
    TaylorParentGrade.blockCost (profile i).m (profile i).W (top i) (shape i) t z
      (cut i t z) (parent i t z) = closedCost i t z := by
  simp only [TaylorParentGrade.blockCost, closedCost, cut, Nat.not_lt_zero, false_or,
    lowClosed_eq, fullClosed_eq]
  cases parent i t z with
  | none => rfl
  | some q => simp only [TaylorParentSupport.residuals_card]

private theorem rows_eq (i : Fin 4) : let c := profile i
    TaylorParentCertificate.rowSlots c.m c.W (top i) (shape i) c.v c.H (cut i) (parent i) =
      SecondOrderPrimeFieldCuts.balanced (fun t =>
        SecondOrderPrimeFieldCuts.balanced (fun z => closedCost i t z)
          0 (c.W + c.m) 8 * (c.H + 1 - t)) 0 (c.v + 1) 8 := by
  dsimp only
  rw [TaylorParentCertificate.rowSlots, ← balanced_cost _ _ (by fin_cases i <;> decide)]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [TaylorParentGrade.gradeBudget, ← balanced_cost _ _ (by fin_cases i <;> decide)]
  exact sum_congr rfl fun z _ => block_eq i t z
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the exact-location class-cap source count.
theorem counts (i : Fin 4) : let c := profile i
    length30 * TaylorParentCertificate.rowSlots c.m c.W
      (top i) (shape i) c.v c.H (cut i) (parent i) <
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
  have hshape : ∀ b ≤ top i, shape i b + 2 * b ≤ c.W := by
    have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤ c.W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩
  obtain ⟨cert, he, hsupp⟩ := TaylorParentSlots.certificate (H := c.H)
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

/-- Closed safe error counts, in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![334623516,576664415,739341054,847967370]

/-- Gains over the published `PositiveJetCoverMca` four-rate theorem. -/
theorem gain (j : Fin 4) :
    safe j = ![334447656,576430941,739320306,847967370] j +
      ![175860,233474,20748,0] j := by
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
end ProximityGap.TaylorParentMca
