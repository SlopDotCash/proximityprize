/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixCount

/-! # Uniform finite support of the joint rank cost

No grade at or beyond `m+W` contributes. This removes entire tapered tails
without evaluating terminal sums, and caps every constant-prefix length.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRankSupport
open Finset ThirdJointGradeCount ThirdJointPrefixCount

/-- The scalar exponent alone kills the deficit after grade `m+W`. -/
theorem count_eq_zero (m t W K : ℕ) (ht : m+W ≤ t) : count m t W K = 0 := by
  rw [count_eq_layer]
  simp only [layer,ThirdOrderAllWidthLists.sumTo_eq]
  apply sum_eq_zero
  intro l hl
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hl hj hi
  split
  · have hs : m ≤ t-i-j-l := by omega
    rw [Nat.sub_eq_zero_of_le hs,Nat.zero_sub]
  · rfl

/-- Prefix length can always be capped at `m+W`. -/
theorem prefix_truncate (m W K n : ℕ) :
    rankPrefix m W K n = rankPrefix m W K (min n (m+W)) := by
  rw [prefix_eq,prefix_eq]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro t ht hn
  rw [mem_range] at ht hn
  exact count_eq_zero m t W K (by omega)

/-- Drop a changing terminal tail once every layer is beyond its support. -/
theorem profile_zero_tail (m V h w k : ℕ) (W K : ℕ → ℕ) (hh : h ≤ V+1)
    (hW : ∀ t < h, W t = w) (hK : ∀ t < h, K t = k)
    (hz : ∀ t ∈ Ico h (V+1), m+W t ≤ t) :
    profile m V W K = rankPrefix m w k h := by
  rw [profile_split m V h w k W K hh hW hK]
  have hs : (∑ t ∈ Ico h (V+1), layer m t (W t) (K t)) = 0 := by
    apply sum_eq_zero
    intro t ht
    rw [← count_eq_layer]
    exact count_eq_zero _ _ _ _ (hz t ht)
  rw [hs,Nat.add_zero]

#print axioms count_eq_zero
#print axioms prefix_truncate
#print axioms profile_zero_tail
end ProximityGap.ThirdJointRankSupport
