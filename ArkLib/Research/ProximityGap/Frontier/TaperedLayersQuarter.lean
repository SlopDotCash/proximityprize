/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayerBounds

/-! # The terminal layers and source count at rate 1/4

The schedule is constant through degree 942. Pairs below specify
the first degree at which a new cap applies. The prefix rank is a
separate calculation, so this file can be checked independently.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedLayersQuarter
open ThirdOrderAllWidthLists LayerBounds
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  schedule 437
    [(943, 436), (947, 435), (951, 434), (955, 433), (960, 432), (964, 431)]

theorem decreasing : Antitone weight := antitone _ _

theorem grade_bound : ∀ t ≤ 965, 4 * t + 17 * weight t ≤ 11197 := by
  apply grade
  decide +kernel

private theorem first : ∀ t ≤ 942, weight t = 437 := by
  intro t ht
  have h : t < 943 := by omega
  simp only [weight, schedule, ite_eq_left h]

set_option maxHeartbeats 20000000 in
-- Evaluate the terminal two-index sums in the kernel.
theorem tail : tailSum 541 942 23 weight = 69289 := by
  decide +kernel

theorem block (base : TriangularThree.fast 541 437 942 = 175467909207) :
    LayeredTriangularThree.fast 541 weight 965 = 175467978496 := by
  have sp := split_rank 541 437 942 23 weight first (by decide +kernel)
  rw [base, tail] at sp
  exact sp

set_option maxHeartbeats 20000000 in
-- The saturated column count still ranges over every selected degree.
theorem cols : PinnedLayeredLists.source (268435456 - 1) (541 * 479078959) 965
    weight (fun _ => 145) = 188407307787565644419 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

theorem surplus : 2 ^ 30 * 175467978496 < 188407307787565644419 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- With one fewer agreement this particular support loses its strict surplus.
theorem boundary : PinnedLayeredLists.source (268435456 - 1) (541 * 479078958) 965
    weight (fun _ => 145) ≤ 2 ^ 30 * 175467978496 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

#print axioms decreasing
#print axioms grade_bound
#print axioms tail
#print axioms block
#print axioms cols
#print axioms boundary
end ProximityGap.TaperedLayersQuarter
