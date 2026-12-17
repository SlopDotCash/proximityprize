/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagRankEvaluation

/-! # Closed evaluation for a fixed positive-factor ceiling

The arithmetic-progression proofs are adapted from `LayeredTriangularThree`.
The additional cap is incorporated before summing, removing the total-degree
loop from concrete kernel checks.
-/
set_option autoImplicit false
namespace ProximityGap.ConstantFlagRank
open Finset ThirdOrderAllWidthLists TriangularThree

theorem strip_eq (m k n : ℕ) (hk : k = 1 ∨ k = 4) :
    strip m k n = ∑ b ∈ range n, (m - k * b) := by
  let r := min n ((m + k - 1) / k)
  have h : (∑ b ∈ range r, (m - k * b)) + k * (r * (r - 1) / 2) = r * m := by
    rw [← sum_range_id, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range r, m := by
        apply sum_congr rfl
        intro b hb
        rw [mem_range] at hb
        apply Nat.sub_add_cancel
        rcases hk with rfl | rfl <;> omega
      _ = _ := by simp
  have he : (∑ b ∈ range r, (m - k * b)) = ∑ b ∈ range n, (m - k * b) := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro b hb hr
    rw [mem_range] at hb hr
    rcases hk with rfl | rfl <;> omega
  change r * m - k * (r * (r - 1) / 2) = _
  rw [← he]
  omega

theorem slice_eq (m n d : ℕ) :
    slice m n d = ∑ b ∈ range n, (m - b - min (3 * b) d) := by
  let p := min n ((d + 2) / 3)
  have hp : p ≤ n := min_le_left _ _
  have hs := sum_range_add (fun b => m - b - min (3 * b) d) p (n - p)
  rw [Nat.add_sub_of_le hp] at hs
  rw [hs]
  change strip m 4 p + strip (m - d - p) 1 (n - p) = _
  rw [strip_eq _ _ _ (Or.inr rfl),strip_eq _ _ _ (Or.inl rfl)]
  congr 1
  · apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    omega
  · apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    omega


theorem shifted_sum (m d x n : ℕ) :
    (∑ t ∈ range n, if x ≤ t then m - (t - x) - min (3 * (t - x)) d else 0) =
      slice m (n - x) d := by
  rw [slice_eq]
  by_cases hx : x ≤ n
  · rw [← Nat.add_sub_of_le hx, sum_range_add]
    have hz : (∑ t ∈ range x, if x ≤ t then m - (t - x) - min (3 * (t - x)) d else 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [mem_range] at ht
      exact ite_eq_right (by omega)
    rw [hz,zero_add]
    apply sum_congr (by congr 1; omega)
    intro t _
    simp
  · have hn : n - x = 0 := by omega
    rw [hn,sum_range_zero]
    apply sum_eq_zero
    intro t ht
    rw [mem_range] at ht
    exact ite_eq_right (by omega)

/-- A cubic-size evaluator; its number of summands is independent of `V`. -/
def fast (m W X V : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun j => sumTo (fun i =>
    if a + j + i ≤ X then slice m (V + 1 - a - j - i)
      (min (3 * (X - (a + j + i))) (allowance W i j a)) else 0)
    (W + 1 - 3 * a - 2 * j)) ((W - 3 * a) / 2 + 1)) (W / 3 + 1)

/-- Exact equality with the two-ceiling rank bound. -/
theorem fast_eq (m W X V : ℕ) :
    FlagTriangularThree.fast m (fun _ => W) (fun _ => X) V = fast m W X V := by
  simp only [FlagTriangularThree.fast, FlagTriangularThree.layer, fast, sumTo_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : a + j + i ≤ X
  · have he : ∀ t, (if a + j + i ≤ min t X then
        m - (t - a - j - i) - min (3 * (X - (a + j + i)))
          (min (3 * (t - a - j - i)) (allowance W i j a)) else 0) =
        (if a + j + i ≤ t then m - (t - (a + j + i))-
          min (3 * (t - (a + j + i)))
            (min (3 * (X - (a + j + i))) (allowance W i j a)) else 0) := by
      intro t
      split_ifs <;> omega
    simp_rw [he]
    rw [shifted_sum, ite_eq_left h]
    congr 1
    omega
  · have he : ∀ t, ¬a + j + i ≤ min t X := by intro t; omega
    simp only [he, ite_false, sum_const_zero, ite_eq_right h]

#print axioms fast_eq
#print axioms slice_eq
#print axioms shifted_sum
end ProximityGap.ConstantFlagRank
