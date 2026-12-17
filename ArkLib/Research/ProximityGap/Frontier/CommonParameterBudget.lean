/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Exact envelopes for unequal message and locator parameter fields

This module checks the two numerical envelopes in
`docs / research / proximity - gap / common - parameter - constraint.md`. The geometric
derivation of those envelopes is a written proof, not a theorem here.
-/

namespace ProximityGap.CommonParameterBudget

open Finset

def budget : ℕ := 154095187621958656428822154526901524485
def diagonalMaximum : ℕ := 117107133475547295360224921604486452440
def descentMaximum : ℕ := 136878467698691643927535622654594554800

/-- Factorial evaluation keeps the kernel certificate polynomial in the indices. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def diagonalCap (d e : ℕ) : ℕ :=
  ∑ j ∈ range (e / 2 + 1), binom (d + j - 1) j * (e - 2 * j + 1)

def descentCap (d e : ℕ) : ℕ := binom (d / 2 + e + 1) (d / 2 + 1)

theorem diagonal_mono {d e e' : ℕ} (h : e ≤ e') :
    diagonalCap d e ≤ diagonalCap d e' := by
  unfold diagonalCap
  exact (sum_le_sum (fun j _ => Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.sub_le_sub_right h _) 1))).trans
    (sum_le_sum_of_subset (range_mono (by omega)))

theorem descent_mono {d e e' : ℕ} (h : e ≤ e') :
    descentCap d e ≤ descentCap d e' := by
  simp only [descentCap, binom_eq]
  exact Nat.choose_le_choose _ (by omega)

private def check (d : ℕ) : Bool :=
  decide (diagonalCap (d + 1) (185 - d) ≤ diagonalMaximum ∧
    descentCap (d + 1) (185 - d) ≤ descentMaximum)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
private theorem boundary : (List.range 186).all check = true := by decide +kernel

/-- Both envelopes are below the BLS tolerance budget throughout the triangle. -/
theorem triangle {d e : ℕ} (hd : 1 ≤ d) (hs : d + e ≤ 186) :
    diagonalCap d e ≤ diagonalMaximum ∧ descentCap d e ≤ descentMaximum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have h := of_decide_eq_true (show decide _ = true from
    List.all_eq_true.mp boundary k (List.mem_range.mpr (by omega)))
  change diagonalCap (k + 1) (185 - k) ≤ diagonalMaximum ∧
    descentCap (k + 1) (185 - k) ≤ descentMaximum at h
  exact ⟨(diagonal_mono (by omega)).trans h.1, (descent_mono (by omega)).trans h.2⟩

theorem maxima_below_budget : diagonalMaximum < budget ∧ descentMaximum < budget := by
  decide

/-- Arithmetic consequence of either of the written unequal-field bounds.
This statement does not assert that either geometric bound applies. -/
theorem degree_sum_of_overflow {M d e : ℕ} (hd : 1 ≤ d) (hM : budget < M)
    (hcap : M ≤ diagonalCap d e ∨ M ≤ descentCap d e) : 187 ≤ d + e := by
  by_contra h
  have ht := triangle hd (show d + e ≤ 186 by omega)
  have hb := maxima_below_budget
  rcases hcap with hcap | hcap <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates a finite table of binomial inequalities.
theorem boundary_is_sharp_for_envelopes :
    diagonalCap 82 104 = diagonalMaximum ∧
    descentCap 102 84 = descentMaximum ∧
    budget < diagonalCap 83 104 ∧ budget < descentCap 102 85 := by decide +kernel

#print axioms triangle
#print axioms degree_sum_of_overflow
#print axioms boundary_is_sharp_for_envelopes

end ProximityGap.CommonParameterBudget
