/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedLayeredList

/-! # Reusing saturated column counts in a layered source

Above the derivative-weight ceiling the total-degree cutoff excludes no
positive-jet monomial. Reusing that count avoids reducing the same sum at
every subsequent total degree. All natural-subtraction boundary cases remain.
-/
set_option autoImplicit false
namespace ProximityGap.LayeredSourceSaturation
open ThirdOrderAllWidthLists SecondOrderBlockCounts

/-- Saturation is exact whenever the last-slot cap lies below the weight cap. -/
theorem columns_eq {t W c : ℕ} (hW : W ≤ t) (hc : c ≤ W) :
    UnrestrictedResultantLists.columns t W c =
      UnrestrictedResultantLists.columns W W c := by
  simp only [UnrestrictedResultantLists.columns, Nat.min_eq_right (hc.trans hW),
    Nat.min_eq_right hc, sumTo_eq]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have point (s : ℕ) (hs : W ≤ s) :
      countBelow (s - a) (W + 1 - 3 * a) = unrestricted (W + 1 - 3 * a) := by
    rw [countBelow, Nat.min_eq_left (by omega)]
    have hz : W + 1 - 3 * a - (s - a) - 1 = 0 := by omega
    simp only [triangle, hz, Nat.mul_zero, Nat.zero_div, Nat.sub_zero]
  rw [point t hW, point W le_rfl]

/-- The cached argument is smaller only in the exact saturation range. -/
def columns (t W c : ℕ) : ℕ :=
  UnrestrictedResultantLists.columns (if W ≤ t ∧ c ≤ W then W else t) W c

theorem columns_correct (t W c : ℕ) :
    UnrestrictedResultantLists.columns t W c = columns t W c := by
  unfold columns
  split_ifs with h
  · exact columns_eq h.1 h.2
  · rfl

/-- Exact source evaluator with shared saturated column sums. -/
def source (D L v : ℕ) (W C : ℕ → ℕ) : ℕ :=
  sumTo (fun t => columns t (W t) (C t) * (L - D * t)) (v + 1)

theorem source_eq (D L v : ℕ) (W C : ℕ → ℕ) :
    PinnedLayeredLists.source D L v W C = source D L v W C := by
  simp only [PinnedLayeredLists.source, source, sumTo_eq]
  apply Finset.sum_congr rfl
  intro t _
  rw [columns_correct]

#print axioms columns_eq
#print axioms source_eq
end ProximityGap.LayeredSourceSaturation
