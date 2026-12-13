/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A shared dimension bound for derivative orders

The locator relations at level s see every order whose deficit
reaches that level. This file combines the local dimension inequalities
and checks the incidence bound for a simultaneous matrix pencil.
See `mca-derivative-budget.md` for the geometric argument.
-/

set_option autoImplicit false
namespace ProximityGap.McaDerivativeBudget
open Finset

/-- The deficit at positive order j is stored at index j-1.
Every occupied level pays both for the initial space and for
all the derivative orders through the largest active index. -/
theorem shared (orders : Finset ℕ) (b δ : ℕ → ℕ) (J h : ℕ)
    (cap : ∀ j ∈ orders, δ j ≤ J)
    (base : ∀ s < J, h ≤ b s)
    (active : ∀ j ∈ orders, ∀ s < δ j, h + (j + 1) ≤ b s) :
    h * J + (∑ j ∈ orders, δ j) ≤ ∑ s ∈ range J, b s := by
  have count (s : ℕ) (hs : s < J) :
      h + (orders.filter fun j => s < δ j).card ≤ b s := by
    have sub : (orders.filter fun j => s < δ j) ⊆ range (b s - h) := by
      intro j hj
      obtain ⟨hj, hl⟩ := mem_filter.mp hj
      have := active j hj s hl
      exact mem_range.mpr (by omega)
    have h₁ := card_le_card sub
    rw [card_range] at h₁
    have := base s hs
    omega
  have total := sum_le_sum (s := range J) (fun s hs => count s (mem_range.mp hs))
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm J h] at total
  refine le_trans (le_of_eq ?_) total
  simp only [card_filter]
  rw [sum_comm (s := range J)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have h₁ := cap j hj
  have eq : (range J).filter (fun s => s < δ j) = range (δ j) := by
    ext s
    simp only [mem_filter, mem_range]
    omega
  rw [← card_filter, eq, card_range]

/-- Cost of one derivative order, including orders with zero deficit. -/
theorem single (b : ℕ → ℕ) (J h j δ : ℕ) (cap : δ ≤ J)
    (active : ∀ s < δ, h + j ≤ b s) :
    (h + j) * δ ≤ ∑ s ∈ range J, b s := by
  calc
    _ = ∑ _s ∈ range δ, (h + j) := by simp [Nat.mul_comm]
    _ ≤ ∑ s ∈ range δ, b s := sum_le_sum fun s hs => active s (mem_range.mp hs)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono cap) (by intros; omega)

/-- The labels on factors with at most d identity sites must each use
at least A-d nonidentity incidences. The other factors contribute at
most n labels per factor after removing the singular specializations. -/
theorem pencil (M n r A d c sparse lines singular : ℕ)
    (total : M ≤ sparse + lines + singular)
    (few : (A - d) * sparse ≤ n * r ^ 2)
    (large : lines ≤ n * r) (repeated : singular ≤ r ^ 2)
    (gap : d < A) (slope : n ≤ c * (A - d)) :
    M ≤ n * r + (c + 1) * r ^ 2 := by
  have aux : sparse ≤ c * r ^ 2 := by
    apply le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt gap)
    calc
      _ ≤ n * r ^ 2 := few
      _ ≤ c * (A - d) * r ^ 2 := Nat.mul_le_mul_right _ slope
      _ = _ := by ring
  rw [add_mul, one_mul]
  omega

/-- At half rate even a simultaneous pencil of size k cannot
accommodate one over-budget family. -/
theorem bls :
    (2 : ℕ) ^ 30 * 2 ^ 29 + (64 + 1) * (2 ^ 29) ^ 2 <
      154095187621958656428822154526901524486 := by
  norm_num

/-- At order 61 the obstruction already forces the complete span
whenever the compatible space has at most 2636 extra dimensions. -/
theorem sixtyOne {y c : ℕ} (hy : y ≤ 2636)
    (cost : 62 * (16779668 - c) + y ≤ 2 * 520091244) :
    y ≤ c + 62 := by
  omega

end ProximityGap.McaDerivativeBudget

#print axioms ProximityGap.McaDerivativeBudget.shared
#print axioms ProximityGap.McaDerivativeBudget.single
#print axioms ProximityGap.McaDerivativeBudget.pencil
#print axioms ProximityGap.McaDerivativeBudget.bls
#print axioms ProximityGap.McaDerivativeBudget.sixtyOne
