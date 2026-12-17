/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # From determinant orders on bases to energy on all rows

The three combinatorial steps in the prefix estimate are counting
distinct exponent pairs, threshold summation for a greedy basis, and
passing from the weighted count on that basis to the entire population.
See `mca-prefix-energy.md` for the application to rational predictions.
-/

set_option autoImplicit false
namespace ProximityGap.McaPrefixEnergy
open Finset

variable {I J : Type*}

/-- In an alternating minor the pairs of exponents have to be distinct.
Count ordered pairs by the larger exponent, allowing ties. -/
theorem distinctPairs (s : Finset I) (u e : I → ℕ) {C : ℕ}
    (width : ∀ i ∈ s, e i < C)
    (unique : Set.InjOn (fun i => (u i, e i)) ↑s) :
    s.card ^ 2 ≤ C * (2 * (∑ i ∈ s, u i) + s.card) := by
  classical
  have below (k : ℕ) :
      (s.filter fun i => u i < k).card ≤ k * C := by
    rw [show k * C = (range k ×ˢ range C).card by simp]
    refine card_le_card_of_injOn (fun i => (u i, e i)) ?_ ?_
    · intro i hi
      have h := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_range.mpr h.2, mem_range.mpr (width _ h.1)⟩
    · exact unique.mono (show ↑(s.filter fun i => u i < k) ⊆ (↑s : Set I)
        from fun i hi => (mem_filter.mp hi).1)
  have total : s.card ^ 2 = (∑ i ∈ s, (s.filter fun j => u j < u i).card) +
      ∑ i ∈ s, (s.filter fun j => u j < u i + 1).card := by
    simp only [card_filter]
    rw [sum_comm (f := fun i j => if u j < u i then (1 : ℕ) else 0),
      ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    have eq (i j : I) :
        (if u i < u j then 1 else 0) + (if u j < u i + 1 then 1 else 0) = 1 := by
      split_ifs <;> omega
    simp only [eq, sum_const, smul_eq_mul, mul_one, sq]
  rw [total]
  refine le_trans (Nat.add_le_add
    (sum_le_sum (s := s) (fun i _ => below (u i)))
    (sum_le_sum (s := s) (fun i _ => below (u i + 1)))) ?_
  rw [← sum_mul, ← sum_mul, sum_add_distrib]
  simp only [sum_const, smul_eq_mul, mul_one]
  exact le_of_eq (by ring)

/-- The weight sum of the selected rows dominates its proportional
share if the conclusion holds on every threshold set. -/
theorem thresholds (s t : Finset I) (w : I → ℕ) {M N : ℕ}
    (level : ∀ j, N * (s.filter fun i => j < w i).card ≤
      M * (t.filter fun i => j < w i).card) :
    N * (∑ i ∈ s, w i) ≤ M * (∑ i ∈ t, w i) := by
  classical
  let b := (s ∪ t).sup w
  have expand (r : Finset I) (hr : r ⊆ s ∪ t) :
      (∑ i ∈ r, w i) = ∑ j ∈ range b, (r.filter fun i => j < w i).card := by
    simp only [card_filter]
    rw [sum_comm (s := range b)]
    apply sum_congr rfl
    intro i hi
    have h : w i ≤ b := le_sup (f := w) (hr hi)
    have eq : (range b).filter (fun j => j < w i) = range (w i) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [← card_filter, eq, card_range]
  rw [expand s subset_union_left, expand t subset_union_right, mul_sum, mul_sum]
  exact sum_le_sum fun j _ => level j

/-- Use nonnegativity of a square to pass from one greedy basis to all
rows. The two mass vectors are indexed by nodes at every site. -/
theorem transfer (s : Finset J) (m r : J → ℕ) {M N Q : ℕ} (hn : 0 < N)
    (greedy : N * (∑ j ∈ s, m j ^ 2) ≤ M * (∑ j ∈ s, m j * r j))
    (basis : (∑ j ∈ s, r j ^ 2) ≤ Q * N) :
    N * (∑ j ∈ s, m j ^ 2) ≤ M ^ 2 * Q := by
  have aux (j : J) : 2 * N * M * (m j * r j) ≤
      N ^ 2 * m j ^ 2 + M ^ 2 * r j ^ 2 := by
    have hh := sq_nonneg ((N : ℤ) * m j - (M : ℤ) * r j)
    zify
    linarith only [hh]
  have main := sum_le_sum (s := s) (fun j _ => aux j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at main
  apply le_of_mul_le_mul_left _ hn
  linarith only [Nat.mul_le_mul_left (2*N) greedy, main, Nat.mul_le_mul_left (M^2) basis]

end ProximityGap.McaPrefixEnergy

#print axioms ProximityGap.McaPrefixEnergy.distinctPairs
#print axioms ProximityGap.McaPrefixEnergy.thresholds
#print axioms ProximityGap.McaPrefixEnergy.transfer
