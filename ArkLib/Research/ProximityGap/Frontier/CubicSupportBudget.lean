/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicParentMca

/-! # Evaluating cubic Taylor certificates for arbitrary first-jet profiles

The recursion counts the allowed exponents directly. Its proof is independent
of the number of top-jet layers and of the shape inside each layer. This lets
the kernel check new allocations without expanding a hand-written sum for
each proposed profile.
-/
set_option autoImplicit false
namespace ProximityGap.CubicSupportBudget
open Finset SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca

/-- Count first-jet exponents in layers below both the cut and the supplied length. -/
def window (f : ℕ → ℕ) (t lo hi cut : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => window f t lo hi cut b +
      if b < cut then min (PositiveJetSlots.width f t b) (hi - 2 * b) - (lo - 2 * b) else 0

private theorem window_eq (f : ℕ → ℕ) (t lo hi cut n : ℕ) :
    window f t lo hi cut n =
      ∑ b ∈ range n, if b < cut then
        min (PositiveJetSlots.width f t b) (hi - 2 * b) - (lo - 2 * b) else 0 := by
  induction n with
  | zero => simp [window]
  | succ n ih => rw [window, sum_range_succ, ih]

theorem low_eq (e : ℕ) (f : ℕ → ℕ) (t lo hi cut : ℕ) :
    PositiveJetRank.count ((PositiveJetSlots.positiveSet e f).filter fun q => q.2 < cut)
      t lo hi = window f t lo hi cut (e + 1) := by
  rw [PositiveJetCoverSlots.low_count, window_eq]

theorem full_eq (e : ℕ) (f : ℕ → ℕ) (t lo hi : ℕ) :
    PositiveJetRank.count (PositiveJetSlots.positiveSet e f) t lo hi =
      window f t lo hi (e + 1) (e + 1) := by
  rw [PositiveJetSlots.count_eq, window_eq]
  refine sum_congr rfl fun b hb => ?_
  rw [ite_eq_left (mem_range.mp hb)]

/-- Choose the smaller trivial cover whenever a block has no specified cut. -/
def defaultCut (m W e : ℕ) (f : ℕ → ℕ) (t z : ℕ) : ℕ :=
  if countBelow t (W + m - (z + t)) - countBelow t (W - (z + t)) ≤
    window f t (W - z) (W + 1) (e + 1) (e + 1) then 0 else t + 1

/-- The cheaper of a row/column cover and the residual count after factoring a parent. -/
def block (m W e : ℕ) (f : ℕ → ℕ) (t z b : ℕ) (p : Option (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  let cover := PositiveJetCoverRank.highCount t (W - (z + t)) (W + m - (z + t)) 0 b +
    window f t (W - z) (W + 1) b (e + 1)
  match p with
  | none => cover
  | some (h, i, j, k) =>
    min cover (window f t (W - z) (W + 1) (e + 1) (e + 1) +
      countBelow (t - i - 2 * j - 3 * k - h) (W + m - (z + t) - (i + 2 * j + 2 * k + h)) -
      (CubicTaylorParent.residualPairs e f t (W - z) W h i j k).card)

theorem block_eq (m W e : ℕ) (f : ℕ → ℕ) (t z b : ℕ) (p : Option (ℕ × ℕ × ℕ × ℕ)) :
    CubicParentGrade.blockCost m W e f t z (0, b) p = block m W e f t z b p := by
  simp only [CubicParentGrade.blockCost, block, Nat.not_lt_zero, false_or, low_eq, full_eq]
  cases p with
  | none => rfl
  | some q => simp only [CubicTaylorParent.residuals_card]

/-- A balanced finite sum for all grades and displacements of a new profile. -/
theorem rows_eq (m W e : ℕ) (f : ℕ → ℕ) (v H : ℕ) (cut : ℕ → ℕ → ℕ)
    (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (hv : v + 1 ≤ 2 ^ 8) (hw : W + m ≤ 2 ^ 8) :
    CubicParentCertificate.rowSlots m W e f v H (fun t z => (0, cut t z)) parent =
      SecondOrderPrimeFieldCuts.balanced (fun t =>
        SecondOrderPrimeFieldCuts.balanced (fun z => block m W e f t z (cut t z) (parent t z))
          0 (W + m) 8 * (H + 1 - t)) 0 (v + 1) 8 := by
  rw [CubicParentCertificate.rowSlots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ hw]
  exact sum_congr rfl fun z _ => block_eq m W e f t z (cut t z) (parent t z)

#print axioms full_eq
#print axioms rows_eq
end ProximityGap.CubicSupportBudget
