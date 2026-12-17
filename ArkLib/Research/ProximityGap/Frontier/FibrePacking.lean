/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedFibreJohnson
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Choose

/-! # Packing match sets with pairwise overlaps at most half

Assign the common symbol none to a match and a private symbol some i
to each miss. The vote count in the weighted Johnson proof then counts
intersections exactly for distinct candidates.
-/

set_option autoImplicit false
open Finset

namespace ProximityGap.WeightedFibreJohnson

/-- The sets may coincide when their size is at most half the universe. -/
theorem packMatches {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (S : I → Finset X) {b : ℕ}
    (score : ∀ i, b ≤ (S i).card)
    (sep : ∀ i j, i ≠ j → 2 * (S i ∩ S j).card ≤ Fintype.card X) :
    2 * Fintype.card I * b ^ 2 ≤ (Fintype.card I + 1) * (Fintype.card X) ^ 2 := by
  classical
  by_cases hL : Fintype.card I = 0
  · simp [hL]
  have hpos : 0 < Fintype.card I := Nat.pos_of_ne_zero hL
  let G : I → X → Option I := fun i x => if x ∈ S i then none else some i
  let w : X → Option I → ℕ := fun _ v => if v = none then 1 else 0
  have hs (i : I) : b ≤ ∑ x, w x (G i x) := by
    have he (x : X) : w x (G i x) = if x ∈ S i then 1 else 0 := by
      by_cases hx : x ∈ S i <;> simp [G, w, hx]
    simp only [he, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    exact score i
  have hag (i j : I) (hij : i ≠ j) :
      (univ.filter fun x => G i x = G j x).card ≤ Fintype.card X / 2 := by
    have he : (univ.filter fun x => G i x = G j x) = S i ∩ S j := by
      ext x
      by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [G, hi, hj, hij]
    rw [he, Nat.le_div_iff_mul_le (by decide : 0 < 2), Nat.mul_comm]
    exact sep i j hij
  have hw : (∑ x, ∑ v, (w x v) ^ 2) = Fintype.card X := by
    have he (x : X) : (∑ v, (w x v) ^ 2) = 1 := by
      rw [sum_eq_single (none : Option I)]
      · simp [w]
      · intro v _ hv
        simp [w, hv]
      · simp
    simp only [he, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
  have hj := weightedJohnson w G hpos hs hag
  rw [hw] at hj
  let N := Fintype.card X
  let L := Fintype.card I
  have how : L - 1 + 1 = L := Nat.sub_add_cancel hpos
  calc
    2 * L * b ^ 2 = 2 * (L * b ^ 2) := by ring
    _ ≤ 2 * (N * (N + (L - 1) * (N / 2))) := Nat.mul_le_mul_left 2 hj
    _ = 2 * N ^ 2 + N * (L - 1) * (N / 2 * 2) := by ring
    _ ≤ 2 * N ^ 2 + N * (L - 1) * N :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self N 2)) _
    _ = (L - 1 + 1 + 1) * N ^ 2 := by ring
    _ = (L + 1) * N ^ 2 := by rw [how]

/-- Trimming before taking the second moment charges b on the diagonal.
This improves the constant when the size is only slightly above the
Johnson threshold. -/
theorem packMatchesSharp {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (S : I → Finset X) {b : ℕ}
    (score : ∀ i, b ≤ (S i).card)
    (sep : ∀ i j, i ≠ j → 2 * (S i ∩ S j).card ≤ Fintype.card X) :
    2 * Fintype.card I * b ^ 2 ≤
      Fintype.card X * (2 * b + (Fintype.card I - 1) * Fintype.card X) := by
  classical
  by_cases hL : Fintype.card I = 0
  · simp [hL]
  choose T hsub ht using fun i => exists_subset_card_eq (score i)
  let d : X → ℕ := fun x => ∑ i, if x ∈ T i then 1 else 0
  have pair (f : X → ℕ) :
      (∑ x, f x * d x) = ∑ i, ∑ x ∈ T i, f x := by
    simp only [d, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have row (i : I) : 2 * (∑ x ∈ T i, d x) ≤
      2 * b + (Fintype.card I - 1) * Fintype.card X := by
    have he : (∑ x ∈ T i, d x) = ∑ j, (T i ∩ T j).card := by
      unfold d
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter]
    rw [he, mul_sum, ← add_sum_erase univ _ (mem_univ i), inter_self, ht]
    refine Nat.add_le_add_left ?_ _
    calc
      _ ≤ ∑ _j ∈ univ.erase i, Fintype.card X := by
        refine sum_le_sum fun j hj => ?_
        have hh := card_le_card (inter_subset_inter (hsub i) (hsub j))
        exact (Nat.mul_le_mul_left 2 hh).trans (sep i j (ne_of_mem_erase hj).symm)
      _ = _ := by rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Nat.nsmul_eq_mul]
  have energy : 2 * (∑ x, d x ^ 2) ≤ Fintype.card I *
      (2 * b + (Fintype.card I - 1) * Fintype.card X) := by
    simp only [sq]
    rw [pair d, mul_sum]
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => row i)
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℕ)) d
  rw [pair (fun _ => 1)] at cs
  simp only [one_pow, sum_const, card_univ, ht, Nat.nsmul_eq_mul, mul_one] at cs
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hL)
  calc
    _ = 2 * (Fintype.card I * b) ^ 2 := by ring
    _ ≤ 2 * (Fintype.card X * ∑ x, d x ^ 2) := Nat.mul_le_mul_left 2 cs
    _ = Fintype.card X * (2 * ∑ x, d x ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (Fintype.card X) energy
    _ = _ := by ring

#print axioms packMatches
#print axioms packMatchesSharp
end ProximityGap.WeightedFibreJohnson
