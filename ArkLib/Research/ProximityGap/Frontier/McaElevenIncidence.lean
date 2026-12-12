/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! # Eleven supports at length sixteen

Partition the eleven supports into singletons and groups of three on six sites.
The second moment forces a large contribution from one of the parts.
The geometric exclusions of these contributions are separate finite computations.
-/
set_option autoImplicit false
namespace ProximityGap.McaElevenIncidence
open Finset

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]

/-- Multiplicity of an evaluation site in the family of supports. -/
def frequency (A : ι → Finset X) (x : X) : ℕ := ∑ i, if x ∈ A i then 1 else 0

/-- Sum of intersection sizes with the support at i, including its self-intersection. -/
def weight (A : ι → Finset X) (i : ι) : ℕ := ∑ x ∈ A i, frequency A x

private theorem transpose (A : ι → Finset X) (w : X → ℕ) :
    (∑ i, ∑ x ∈ A i, w x) = ∑ x, frequency A x * w x := by
  have one (i : ι) : (∑ x ∈ A i, w x) = ∑ x, if x ∈ A i then w x else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [one]
  rw [sum_comm]
  simp only [frequency, sum_mul, ite_mul, one_mul, zero_mul]

/-- The integer inequality is sharp at frequencies two and three. -/
theorem second_moment (A : ι → Finset X) (hX : Fintype.card X = 16) :
    5 * (∑ i, (A i).card) ≤ (∑ i, weight A i) + 96 := by
  have point (x : X) : 5 * frequency A x ≤ frequency A x * frequency A x + 6 := by
    let n := frequency A x
    change 5 * n ≤ n * n + 6
    by_cases h : n ≤ 2
    · have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn with h | h | h <;> rw [h] <;> decide
    · have hmul := Nat.mul_le_mul_left (n - 3) (show 2 ≤ n by omega)
      have hsub : (n - 3) * n + 3 * n = n * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
  have total := sum_le_sum (s := univ) fun x _ => point x
  have mass := transpose A (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at mass
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, hX, Nat.nsmul_eq_mul] at total
  unfold weight
  rw [mass, transpose A (frequency A)]
  exact total

/-- Some singleton exceeds the bound seven (short) or eleven (full),
or a group of three has total weight at least thirty-three.
A singleton of size three is allowed in the partition. -/
theorem large_part [DecidableEq ι] (A : ι → Finset X) (hX : Fintype.card X = 16)
    (hi : Fintype.card ι = 11) (mass : 43 ≤ ∑ i, (A i).card)
    (parts : Finset (Finset ι)) (hd : Set.PairwiseDisjoint (parts : Set (Finset ι)) id)
    (cover : parts.biUnion id = univ)
    (shape : ∀ C ∈ parts, ((C.card = 1 ∧ (∑ i ∈ C, (A i).card) = 3) ∨
      (C.card = 1 ∧ (∑ i ∈ C, (A i).card) = 4) ∨
      (C.card = 3 ∧ (∑ i ∈ C, (A i).card) = 12))) :
    ∃ C ∈ parts, (if C.card = 3 then 33 else
      if (∑ i ∈ C, (A i).card) = 3 then 8 else 12) ≤ ∑ i ∈ C, weight A i := by
  by_contra! bad
  have part (C : Finset ι) (h : C ∈ parts) :
      (∑ i ∈ C, (weight A i + 5)) ≤ ∑ i ∈ C, (4 * (A i).card) := by
    have b := bad C h
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum]
    rcases shape C h with h' | h' | h' <;> split_ifs at b <;> omega
  have tot := sum_le_sum (s := parts) part
  have expand (f : ι → ℕ) : (∑ C ∈ parts, ∑ i ∈ C, f i) = ∑ i, f i := by
    simpa only [cover, id_eq] using (sum_biUnion (f := f) hd).symm
  rw [expand, expand, sum_add_distrib, sum_const, card_univ, hi, Nat.nsmul_eq_mul,
    ← mul_sum] at tot
  have := second_moment A hX
  omega

#print axioms second_moment
#print axioms large_part

end ProximityGap.McaElevenIncidence
