/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayeredTriangularThree
import Batteries.Tactic.OpenPrivate

/-! # A closed arithmetic slice for terminal third-order grades

When `2(m+W-t) ≤ W` and `W ≤ t`, only the first linear branch of
the triangular allowance contributes. Summing its arithmetic progression
removes one entire enumeration index from production certificates.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdTriangularTail
open ThirdOrderAllWidthLists TriangularThree Finset
open private strip_eq from ArkLib.Research.ProximityGap.Frontier.LayeredTriangularThree

/-- Two loops, with the third index summed as a positive arithmetic progression. -/
def count (q W : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun j => strip (q - j - 2 * a) 4 (W + 1 - 3 * a - 2 * j))
    ((W - 3 * a) / 2 + 1)) (W / 3 + 1)

private theorem term (m W t a j i : ℕ)
    (ha : 3 * a ≤ W) (hj : 2 * j ≤ W - 3 * a) (hi : i ≤ W - 3 * a - 2 * j)
    (ht : W ≤ t)
    (hw : 2 * (m + W - t) ≤ W) :
    (if a + j + i ≤ t then
      m - (t - a - j - i) - min (3 * (t - a - j - i)) (allowance W i j a) else 0) =
      m + W - t - j - 2 * a - 4 * (W - i - 2 * j - 3 * a) := by
  dsimp only [allowance]
  split_ifs <;> omega

/-- Exact terminal-grade rank budget, with explicit saturation guards. -/
theorem layer_terminal (m W t : ℕ) (ht : W ≤ t)
    (hw : 2 * (m + W - t) ≤ W) :
    LayeredTriangularThree.layer m W t = count (m + W - t) W := by
  simp only [LayeredTriangularThree.layer, count, sumTo_eq]
  apply sum_congr rfl
  intro a ha
  have ha' : 3 * a ≤ W := by rw [mem_range] at ha; omega
  apply sum_congr rfl
  intro j hj
  have hj' : 2 * j ≤ W - 3 * a := by rw [mem_range] at hj; omega
  rw [strip_eq _ _ _ (Or.inr rfl)]
  calc
    _ = ∑ i ∈ range (W + 1 - 3 * a - 2 * j),
        (m + W - t - j - 2 * a - 4 * (W - i - 2 * j - 3 * a)) := by
      apply sum_congr rfl
      intro i hi
      apply term m W t a j i ha' hj' _ ht hw
      rw [mem_range] at hi
      omega
    _ = _ := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      congr 1
      omega

/-- The version restricted to grades through the last possible positive term. -/
theorem layer_eq (m W t : ℕ) (ht : W ≤ t) (_hm : m ≤ 4 * (t - W))
    (_hq : t ≤ m + W) (hw : 2 * (m + W - t) ≤ W) :
    LayeredTriangularThree.layer m W t = count (m + W - t) W :=
  layer_terminal m W t ht hw

/-- A grade at or above the sum of the multiplicity and index cap has no rank cost. -/
theorem layer_zero (m W t : ℕ) (h : m + W ≤ t) :
    LayeredTriangularThree.layer m W t = 0 := by
  simp only [LayeredTriangularThree.layer, sumTo_eq]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro i hi
  simp only [mem_range] at ha hj hi
  split <;> omega

/-- Split off a constant prefix and evaluate it by the rectangular formula. -/
theorem constant_prefix (m w v z : ℕ) (W : ℕ → ℕ) (hc : ∀ t ≤ v, W t = w) :
    LayeredTriangularThree.fast m W (v + z) =
      TriangularThree.fast m w v +
        sumTo (fun i => LayeredTriangularThree.layer m (W (v + 1 + i)) (v + 1 + i)) z := by
  rw [← LayeredTriangularThree.constant_fast]
  simp only [LayeredTriangularThree.fast, sumTo_eq]
  rw [show v + z + 1 = v + 1 + z by omega, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [hc t (by rw [mem_range] at ht; omega)]

#print axioms layer_terminal
#print axioms layer_zero
#print axioms constant_prefix
end ProximityGap.ThirdTriangularTail
