/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# The cost of erasing a common set of offsets in each rotated window

The number of omitted windows at any fixed offset is independent of the
offset. Each message gains exactly that allowance in its lower bound on
the number of successful windows. Only downward changes of its difference
from the reference enter the remaining loss.
-/

set_option autoImplicit false
namespace ProximityGap.ListWindowMasks
open Finset

variable {ι : Type*} [Fintype ι]

/-- Drop of the difference of two hit indicators along one directed edge. -/
def loss (σ : Equiv.Perm ι) (H R : ι → ℤ) (x : ι) : ℤ :=
  max 0 ((H x - R x) - (H (σ x) - R (σ x)))

/-- Total loss is half of the distance of the two signed boundaries. -/
theorem distance (σ : Equiv.Perm ι) (H R : ι → ℤ) :
    2 * ∑ x, loss σ H R x =
      ∑ x, |(H (σ x) - H x) - (R (σ x) - R x)| := by
  have eq (x : ι) : 2 * loss σ H R x =
      |(H (σ x) - H x) - (R (σ x) - R x)| + (H x - R x) - (H (σ x) - R (σ x)) := by
    unfold loss
    rw [abs_eq_max_neg, max_def, max_def]
    split_ifs <;> omega
  rw [mul_sum]
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp σ (fun x => H x - R x)]
  omega

/-- Cumulative downward changes pay for the decrease to any offset. -/
theorem path_drop (v : ℕ → ℤ) {j l : ℕ} (hj : j ≤ l) :
    v 0 - v j ≤ ∑ i ∈ range l, max 0 (v i - v (i + 1)) := by
  induction l generalizing j with
  | zero => simp [show j = 0 by omega]
  | succ l ih =>
    rw [sum_range_succ]
    by_cases h : j ≤ l
    · exact (ih h).trans (le_add_of_nonneg_right (le_max_left _ _))
    · have := ih (j := l) le_rfl
      rw [show j = l + 1 by omega]
      omega

/-- The marks at a window are queried where the reference is maximal.
When the reference is all zero, all offsets are queried. -/
theorem point_charge (l : ℕ) (H R : ℕ → ℤ) (peak accepted : ℤ)
    (attain : ∃ i ≤ l, R i = peak)
    (pass : accepted = 1 ∨ (accepted = 0 ∧ ∃ i ≤ l, R i = peak ∧ H i = 0))
    (bit : ∀ i ≤ l, H i ≤ 1) :
    H 0 + (peak - R 0) ≤ accepted +
      ∑ i ∈ range l, max 0 ((H i - R i) - (H (i + 1) - R (i + 1))) := by
  let v (i : ℕ) := H i - R i
  rcases pass with ok | ⟨fail, i, hi, top, miss⟩
  · obtain ⟨i, hi, top⟩ := attain
    have cost := path_drop v hi
    dsimp [v] at cost
    have := bit i hi
    omega
  · have cost := path_drop v hi
    dsimp [v] at cost
    omega

/-- Each offset is erased equally often. For a binary reference the
summands are one on the erased offsets and zero on the retained ones. -/
theorem equal_allowance (σ : Equiv.Perm ι) (R peak : ι → ℤ) (j : ℕ) :
    ∑ x, (peak x - R ((σ ^ j) x)) = ∑ x, (peak x - R x) := by
  rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp (σ ^ j) R]

/-- A simultaneous estimate on all windows of length l+1. -/
theorem windows (σ : Equiv.Perm ι) (l : ℕ) (H R peak accepted : ι → ℤ)
    (attain : ∀ x, ∃ i ≤ l, R ((σ ^ i) x) = peak x)
    (pass : ∀ x, accepted x = 1 ∨
      (accepted x = 0 ∧ ∃ i ≤ l, R ((σ ^ i) x) = peak x ∧ H ((σ ^ i) x) = 0))
    (bit : ∀ x, H x ≤ 1) :
    (∑ x, H x) + (∑ x, (peak x - R x)) ≤
      (∑ x, accepted x) + (l : ℤ) * ∑ x, loss σ H R x := by
  have localCost (x : ι) :
      H x + (peak x - R x) ≤ accepted x + ∑ i ∈ range l, loss σ H R ((σ ^ i) x) := by
    have h := point_charge l (fun i => H ((σ ^ i) x)) (fun i => R ((σ ^ i) x))
      (peak x) (accepted x) (attain x) (pass x) (fun _ _ => bit _)
    simpa only [loss, pow_zero, Equiv.Perm.one_apply, pow_succ', Equiv.Perm.mul_apply] using h
  have full := sum_le_sum (s := univ) fun x _ => localCost x
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := range l)] at full
  have orbit (i : ℕ) : ∑ x, loss σ H R ((σ ^ i) x) = ∑ x, loss σ H R x :=
    Equiv.sum_comp (σ ^ i) (loss σ H R)
  simpa only [orbit, sum_const, card_range, nsmul_eq_mul] using full

#print axioms distance
#print axioms path_drop
#print axioms point_charge
#print axioms equal_allowance
#print axioms windows
end ProximityGap.ListWindowMasks
