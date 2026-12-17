/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagTriangularThree
import ArkLib.Research.ProximityGap.Frontier.LayeredTriangularThree

/-! # Evaluating flag ranks with a rectangular prefix -/
namespace ProximityGap.FlagTriangularThree
open Finset ThirdOrderAllWidthLists

/-- Above the weight ceiling, the positive-factor ceiling is redundant. -/
theorem layer_redundant (m W X t : ℕ) (hWX : W ≤ X) :
    layer m W X t = LayeredTriangularThree.layer m W t := by
  simp only [layer,LayeredTriangularThree.layer,sumTo_eq]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at ha hj hi
  have hx : a + j + i ≤ X := by omega
  have hd : TriangularThree.allowance W i j a ≤ 3 * (X - (a + j + i)) := by
    dsimp only [TriangularThree.allowance]
    omega
  have he : min (3 * (t - a - j - i)) (TriangularThree.allowance W i j a) ≤
      3 * (X - (a + j + i)) := (min_le_right _ _).trans hd
  rw [min_eq_right he]
  simp only [le_min_iff, hx, and_true]

/-- Keep the bounded final slices explicit and sum the rectangular prefix in closed form. -/
theorem split_prefix (m W n l : ℕ) (X : ℕ → ℕ) (h : ∀ t < n, W ≤ X t) :
    sumTo (fun t => layer m W (X t) t) (n + l) =
      sumTo (fun t => LayeredTriangularThree.layer m W t) n +
      sumTo (fun u => layer m W (X (n + u)) (n + u)) l := by
  simp only [sumTo_eq]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t ht
  exact layer_redundant m W (X t) t (h t (mem_range.mp ht))

/-- The slices following the rectangular prefix ending in degree `v`. -/
def tail (m W v : ℕ) (X : ℕ → ℕ) (l : ℕ) : ℕ :=
  sumTo (fun u => layer m W (X (v + 1 + u)) (v + 1 + u)) l

/-- A symbolic split keeps concrete kernel checks from expanding an entire large prefix. -/
theorem fast_block (m W V v l : ℕ) (X : ℕ → ℕ) (he : V = v + l)
    (h : ∀ t ≤ v, W ≤ X t) :
    fast m (fun _ => W) X V = TriangularThree.fast m W v + tail m W v X l := by
  unfold fast
  rw [show V + 1=(v + 1) + l by omega,split_prefix m W (v + 1) l X (by
    intro t ht
    exact h t (by omega))]
  change LayeredTriangularThree.fast m (fun _ => W) v + tail m W v X l = _
  rw [LayeredTriangularThree.constant_fast]

#print axioms layer_redundant
#print axioms split_prefix
#print axioms fast_block
end ProximityGap.FlagTriangularThree
