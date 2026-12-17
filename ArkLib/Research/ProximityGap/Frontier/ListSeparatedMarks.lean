/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Separated hit patterns which cannot be filled

The third sum uses just twenty labels, with the three digits in disjoint
sets. Two overlapping initial interpolation checks then propagate a
Laurent formula to all 254 labels.
-/

set_option autoImplicit false
namespace ProximityGap.ListSeparatedMarks
open Finset

/-- Mixed radix coverage by three distinct groups of exponents. -/
theorem three_digits (x : ℕ) (hx : x < 256) :
    ∃ i j k : ℕ, i < 6 ∧ j < 6 ∧ k < 8 ∧
      ((1 + i) + (7 + 6 * j) + (38 + 36 * k)) % 256 = x := by
  have ex : ∃ y : ℕ, y < 256 ∧ (46 + y) % 256 = x := by
    by_cases h : x < 46
    · exact ⟨x + 210, by omega⟩
    · exact ⟨x - 46, by omega⟩
  obtain ⟨y, hy, rep⟩ := ex
  refine ⟨y % 6, y / 6 % 6, y / 6 / 6, ?_⟩
  have digit : 1 + y % 6 + (7 + 6 * (y / 6 % 6)) + (38 + 36 * (y / 6 / 6)) =
      46 + y := by omega
  rw [digit, rep]
  omega

/-- A prescribed sum can be achieved using two available exponents, avoiding
the equal and antipodal cases, after a bounded number of extra exclusions.
The permutation used in applications is reflection about a fixed sum. -/
theorem available_pair {ι : Type*} [Fintype ι]
    (s bad : Finset ι) (f : Equiv.Perm ι)
    (room : Fintype.card ι + bad.card < 2 * s.card) :
    ∃ x ∈ s, f x ∈ s ∧ x ∉ bad := by
  classical
  by_contra! h
  let t := s.map f.symm.toEmbedding
  have sub : s ∩ t ⊆ bad := by
    intro x hx
    obtain ⟨hs, ht⟩ := mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp ht
    exact h _ hs (by simpa using hy)
  have := card_le_card sub
  have eq := card_union_add_card_inter s t
  have bound := card_le_univ (s ∪ t)
  have same : t.card = s.card := card_map _
  omega

/-- A nonzero coordinate of a change on a cyclic quotient forces total
absolute change at least two. -/
theorem variation {ι : Type*} [Fintype ι] (p : Equiv.Perm ι) (v : ι → ℤ)
    (x : ι) (changed : v (p x) ≠ v x) :
    2 ≤ ∑ y, |v (p y) - v y| := by
  classical
  let u (y : ι) := v (p y) - v y
  have tot : ∑ y, u y = 0 := by
    simp only [u, sum_sub_distrib, Equiv.sum_comp p, sub_self]
  have rest : ∑ y ∈ univ.erase x, u y = -u x := by
    rw [sum_erase_eq_sub (mem_univ _), tot, zero_sub]
  have h := abs_sum_le_sum_abs u (univ.erase x)
  rw [rest, abs_neg] at h
  have nz : u x ≠ 0 := sub_ne_zero.mpr changed
  have pos := abs_pos.mpr nz
  change 2 ≤ ∑ y, |u y|
  rw [← add_sum_erase _ _ (mem_univ x)]
  omega

/-- If singleton orientations agree, equality of products determines the last
pair. Only its two possible orientations are ambiguous. -/
theorem last_pair {K : Type*} [Field K] (u v : K) (h : u * (-u) = v * (-v)) :
    u = v ∨ u = -v := by
  have eq : (u - v) * (u + v) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp eq with e | e
  · left
    exact sub_eq_zero.mp e
  · right
    exact eq_neg_of_add_eq_zero_left e

/-- A collision under two arbitrary extra marks loses at most two units
of distance, and the pairwise intersection stays below dimension. -/
theorem marked_cut (c : ℕ) (same : c ≤ 31) (bonus : ℕ)
    (small : bonus ≤ 1) (proper : c = 31 → bonus = 0) :
    c * 2 ^ 22 + (2 ^ 22 - 1) + bonus < 2 ^ 27 ∧
      2 * 18893 < (2 : ℕ) ^ 22 - 2 := by
  omega

/-- The geometric and arithmetic counts needed for the witness. -/
theorem witness_size :
    (2 : ℕ) ^ 128 < 404584611285165081740116449562302873600 ∧
    2 ^ 22 * 2748060743418748785683452687 <
      (404584611285165081740116449562302873600 : ℕ) ∧
    1000 * 4005 < (2 : ℕ) ^ 22 - 528 * 111 := by
  decide +kernel

#print axioms three_digits
#print axioms available_pair
#print axioms variation
#print axioms last_pair
#print axioms marked_cut
#print axioms witness_size
end ProximityGap.ListSeparatedMarks
