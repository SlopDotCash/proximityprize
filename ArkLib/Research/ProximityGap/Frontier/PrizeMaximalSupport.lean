/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Basic

/-!
# Maximal complete subspaces on a common parameter line

A degree-d evaluation code on distinct points has vanishing subspaces W with
the dimension and lattice laws below. Two such subspaces contained in U with
dimension sum greater than dim U force a larger complete subspace in U.
This file proves that step and the finite arithmetic for the two populations.
The polynomial interpretation, products indexed by bases and separation
on marked supports are written in the companion note.
-/

namespace ProximityGap.PrizeMaximalSupport

open Module

section Complete

variable {K E α : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [DecidableEq α]

/-- A minimal vanishing set T for a complete subspace of U must be contained
in every other vanishing set S whose complete subspace has large enough rank. -/
theorem support_forced (U : Submodule K E) (W : Finset α → Submodule K E)
    (D : ℕ) (hdim : ∀ I, finrank K (W I) = D - I.card)
    (hanti : ∀ {I J}, I ⊆ J → W J ≤ W I)
    (hunion : ∀ I J, W (I ∪ J) = W I ⊓ W J)
    (T S : Finset α) (hT : W T ≤ U) (hS : W S ≤ U)
    (hmin : ∀ I, I ⊆ T → W I ≤ U → T.card ≤ I.card)
    (hbig : finrank K U < finrank K (W T) + finrank K (W S)) :
    T ⊆ S := by
  have hsub : W T ⊔ W S ≤ U := sup_le hT hS
  have hrank := Submodule.finrank_mono hsub
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W T) (W S)
  rw [← hunion, hdim, hdim, hdim] at hsum
  rw [hdim, hdim] at hbig
  have hinter : W T ⊔ W S ≤ W (T ∩ S) :=
    sup_le (hanti Finset.inter_subset_left) (hanti Finset.inter_subset_right)
  have heq : W T ⊔ W S = W (T ∩ S) := by
    apply Submodule.eq_of_le_of_finrank_le hinter
    rw [hdim]
    have hc := Finset.card_union_add_card_inter T S
    omega
  rw [heq] at hsub
  exact Finset.inter_eq_left.mp
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (hmin _ Finset.inter_subset_left hsub))

end Complete

def budget : ℕ := 154095187621958656428822154526901524485

/-- Factorial formula for efficient kernel reduction of the finite table. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Rank per remaining label after allowing all cliques of size at most a+1. -/
def freeRank (r a : ℕ) : ℕ :=
  (r + 2) * (r + 1) / 2 - r * (a + 1) / 2

/-- Complete-subspace labels and remaining labels, including a nonnegative
allowance for the first population when there is no large clique. -/
def cap (r a excess : ℕ) : ℕ :=
  binom (135 - a) (133 - r) / (134 - r) +
    binom (135 + excess) r / freeRank r a

private def row (i a : ℕ) : Bool :=
  let r := 61 + i
  decide (2 * a ≤ r → 0 < freeRank r a ∧
    cap r a 6 ≤ 143765831240223036834427931505583639062 ∧
    (r ≤ 63 → cap r a 7 < budget))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The twelve production splits, with the endpoint improvement at r ≤ 63. -/
theorem table :
    (List.range 12).all (fun i => (List.range 37).all (row i)) = true := by
  decide +kernel

/-- Apply the arithmetic to the two explicit separation inequalities.
No assumptions about messages are hidden in the arithmetic. -/
theorem count_below_budget {r a excess fixed rest : ℕ}
    (hr : 61 ≤ r) (hr' : r ≤ 72) (ha : 2 * a ≤ r)
    (hexcess : excess ≤ 6 ∨ (r ≤ 63 ∧ excess ≤ 7))
    (hfixed : fixed * (134 - r) ≤ (135 - a).choose (133 - r))
    (hrest : rest * freeRank r a ≤ (135 + excess).choose r) :
    fixed + rest < budget := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hr
  have ht := List.all_eq_true.mp table i (List.mem_range.mpr (by omega))
  have hv := List.all_eq_true.mp ht a (List.mem_range.mpr (by omega))
  unfold row at hv
  have h := of_decide_eq_true hv ha
  have hc : ∀ k, excess ≤ k → fixed + rest ≤ cap (61 + i) a k := by
    intro k hk
    unfold cap
    rw [binom_eq, binom_eq]
    apply Nat.add_le_add
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr hfixed
    · apply (Nat.le_div_iff_mul_le h.1).mpr
      exact hrest.trans (Nat.choose_le_choose _ (by omega))
  rcases hexcess with h6 | ⟨hi, h7⟩
  · exact (hc 6 h6).trans_lt (h.2.1.trans_lt (by decide))
  · exact (hc 7 h7).trans_lt (h.2.2 hi)

#print axioms support_forced
#print axioms binom_eq
#print axioms table
#print axioms count_below_budget

end ProximityGap.PrizeMaximalSupport
