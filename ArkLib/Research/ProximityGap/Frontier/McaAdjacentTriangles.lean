/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! # A shared edge in the six-neighbour graph at length 32

The six supports adjacent to the short support have 36 remaining incidences.
At most 14 can lead outside, leaving at least 22 in this graph.
-/
set_option autoImplicit false

namespace ProximityGap.McaAdjacentTriangles
open Finset

/-- In a six-vertex simple graph with at least eleven edges some edge is in
two distinct triangles. The neighbour sets are the input to this lemma. -/
theorem shared_edge {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 6)
    (N : V → Finset V) (noLoop : ∀ v, v ∉ N v)
    (edges : 22 ≤ ∑ v, (N v).card) :
    ∃ v w, w ∈ N v ∧ 1 < (N v ∩ N w).card := by
  have cap (v : V) : (N v).card ≤ 5 := by
    have h := card_le_card (show insert v (N v) ⊆ univ from subset_univ _)
    rw [card_insert_of_notMem (noLoop v), card_univ, hV] at h
    omega
  obtain ⟨v, hv⟩ : ∃ v, 4 ≤ (N v).card := by
    by_contra! small
    have h := sum_le_sum (s := univ) (f := fun v => (N v).card) (g := fun _ => 3)
      (fun i _ => Nat.le_of_lt_succ (small i))
    simp [hV] at h
    omega
  by_contra! bad
  have near (w : V) (hw : w ∈ N v) : (N w).card ≤ 7 - (N v).card := by
    have hi := bad v w hw
    have hu := card_le_card (subset_univ (N v ∪ N w))
    rw [card_univ, hV] at hu
    have eq := card_union_add_card_inter (N v) (N w)
    omega
  let B := insert v (N v)
  have bs : B.card = (N v).card + 1 := card_insert_of_notMem (noLoop v)
  have inside := sum_le_sum (s := N v) (f := fun i => (N i).card)
    (g := fun _ => 7 - (N v).card) near
  have outside := sum_le_sum (s := univ \ B) (f := fun i => (N i).card)
    (g := fun _ => 5) (fun i _ => cap i)
  have both := sum_sdiff (f := fun i => (N i).card) (subset_univ B)
  have split : (∑ i ∈ B, (N i).card) = (N v).card + ∑ i ∈ N v, (N i).card :=
    sum_insert (noLoop v)
  rw [sum_const, Nat.nsmul_eq_mul] at inside
  rw [sum_const, Nat.nsmul_eq_mul, card_sdiff_of_subset (subset_univ B), card_univ, hV, bs] at outside
  have cases : (N v).card = 4 ∨ (N v).card = 5 := by have := cap v; omega
  rcases cases with h | h <;> rw [h] at inside outside split <;> omega

#print axioms shared_edge

end ProximityGap.McaAdjacentTriangles
