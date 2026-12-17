/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayerBounds

/-! # The terminal layers and source count at rate 1/8

The schedule is constant through degree 1219. Pairs below specify
the first degree at which a new cap applies. The prefix rank is a
separate calculation, so this file can be checked independently.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedLayersEighth
open ThirdOrderAllWidthLists LayerBounds
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  schedule 525
    [(1220, 524), (1225, 523), (1230, 522), (1234, 521), (1239, 520), (1244, 519), (1249,
      518)]

theorem decreasing : Antitone weight := antitone _ _

theorem grade_bound : ∀ t ≤ 1250, 4 * t + 19 * weight t ≤ 14853 := by
  apply grade
  decide +kernel

private theorem first : ∀ t ≤ 1219, weight t = 525 := by
  intro t ht
  have h : t < 1220 := by omega
  simp only [weight, schedule, ite_eq_left h]

set_option maxHeartbeats 20000000 in
-- Evaluate the terminal two-index sums in the kernel.
theorem tail : tailSum 530 1219 31 weight = 0 := by
  decide +kernel

theorem block (base : TriangularThree.fast 530 525 1219 = 263504631907) :
    LayeredTriangularThree.fast 530 weight 1250 = 263504631907 := by
  have sp := split_rank 530 525 1219 31 weight first (by decide +kernel)
  rw [base, tail] at sp
  exact sp

set_option maxHeartbeats 20000000 in
-- The saturated column count still ranges over every selected degree.
theorem cols : PinnedLayeredLists.source (134217728 - 1) (530 * 316715794) 1250
    weight (fun _ => 175) = 282935946051051345935 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

theorem surplus : 2 ^ 30 * 263504631907 < 282935946051051345935 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- With one fewer agreement this particular support loses its strict surplus.
theorem boundary : PinnedLayeredLists.source (134217728 - 1) (530 * 316715793) 1250
    weight (fun _ => 175) ≤ 2 ^ 30 * 263504631907 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

#print axioms decreasing
#print axioms grade_bound
#print axioms tail
#print axioms block
#print axioms cols
#print axioms boundary
end ProximityGap.TaperedLayersEighth
