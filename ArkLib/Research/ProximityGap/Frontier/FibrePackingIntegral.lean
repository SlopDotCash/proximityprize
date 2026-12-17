/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FibrePacking
import Mathlib.Tactic.Linarith

/-! # Integral vote counts strengthen packing at the production size -/

set_option autoImplicit false
open Finset
namespace ProximityGap.WeightedFibreJohnson

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

/-- Use the supporting line through two adjacent integer multiplicities.
The diagonal cancels, even when the sets have unequal sizes. -/
theorem packMatchesIntegral (S : I → Finset X) {b : ℕ}
    (score : ∀ i, b ≤ (S i).card)
    (sep : ∀ i j, i ≠ j → 2 * (S i ∩ S j).card ≤ Fintype.card X) (q : ℕ) :
    4 * q * Fintype.card I * b ≤ Fintype.card X *
      (2 * q * (q + 1) + Fintype.card I * (Fintype.card I - 1)) := by
  classical
  let d : X → ℕ := fun x => ∑ i, if x ∈ S i then 1 else 0
  have pair (f : X → ℕ) :
      (∑ x, f x * d x) = ∑ i, ∑ x ∈ S i, f x := by
    simp only [d, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have mass : (∑ x, d x) = ∑ i, (S i).card := by
    simpa only [one_mul, sum_const, Nat.nsmul_eq_mul, mul_one] using pair (fun _ => 1)
  have total : Fintype.card I * b ≤ ∑ i, (S i).card := by
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => score i)
  have row (i : I) :
      2 * (∑ x ∈ S i, d x) ≤ 2 * (S i).card + (Fintype.card I - 1) * Fintype.card X := by
    have he : (∑ x ∈ S i, d x) = ∑ j, (S i ∩ S j).card := by
      unfold d
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter]
    rw [he, mul_sum, ← add_sum_erase univ _ (mem_univ i), inter_self]
    refine Nat.add_le_add_left ?_ _
    calc
      _ ≤ ∑ _j ∈ univ.erase i, Fintype.card X :=
        sum_le_sum fun j hj => sep i j (ne_of_mem_erase hj).symm
      _ = _ := by rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Nat.nsmul_eq_mul]
  have upper := sum_le_sum (s := univ) fun i _ => row i
  rw [← mul_sum, ← pair d, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Nat.nsmul_eq_mul] at upper
  have point (t : ℕ) : (2 * q + 1) * t ≤ t * t + q * (q + 1) := by
    rcases le_or_gt t q with h | h
    · have he := Nat.sub_add_cancel h
      generalize q - t = u at he
      rw [← he]
      nlinarith [Nat.zero_le (u * u), Nat.zero_le u]
    · have he := Nat.sub_add_cancel (show q + 1 ≤ t from h)
      generalize t - (q + 1) = u at he
      rw [← he]
      nlinarith [Nat.zero_le (u * u), Nat.zero_le u]
  have lower := sum_le_sum (s := univ) fun x _ => point (d x)
  rw [← mul_sum, mass, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul] at lower
  linarith only [lower, upper, Nat.mul_le_mul_left q total]

/-- At length 2^30 the adjacent counts 39 and 40 exclude 56 sets. -/
theorem packMatches55 (S : I → Finset X)
    (hn : Fintype.card X = 2 ^ 30)
    (score : ∀ i, 762085764 ≤ (S i).card)
    (sep : ∀ i j, i ≠ j → 2 * (S i ∩ S j).card ≤ Fintype.card X) :
    Fintype.card I ≤ 55 := by
  have hs := packMatchesSharp S score sep
  have hi := packMatchesIntegral S score sep 39
  rw [hn] at hs hi
  by_cases h : Fintype.card I ≤ 55
  · exact h
  have he := Nat.sub_add_cancel (show 1 ≤ Fintype.card I by omega)
  have hlt : Fintype.card I < 57 := by linarith only [hs, he]
  have heq : Fintype.card I = 56 := by omega
  rw [heq] at hi
  exfalso
  exact (by decide : ¬ (4 * 39 * 56 * 762085764 ≤
    (2 : ℕ) ^ 30 * (2 * 39 * (39 + 1) + 56 * (56 - 1)))) hi

#print axioms packMatchesIntegral
#print axioms packMatches55
end ProximityGap.WeightedFibreJohnson
