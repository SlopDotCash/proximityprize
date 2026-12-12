/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftMass
import Batteries.Tactic.OpenPrivate

/-! # Mass bounds for the cost-three and cost-four anchor masks

The first four digits indexed by cost count the masks of cost at most three.
For the full cost-four budget we reuse the exact total from the same census.
-/

set_option autoImplicit false

namespace ProximityGap.McaAnchorLift
open Finset
open private masks_card digit_masks digit packed radix from
  ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftMass

private theorem card_through_three {α : Type} (s : Finset α) (f : α → ℕ) :
    (s.filter fun x => f x ≤ 3).card = ∑ k ∈ range 4, (s.filter fun x => f x = k).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  rw [mem_range]
  exact Nat.lt_succ_iff.symm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem computed_three :
    (∑ k ∈ range 4, digit (packed 6 0 + radix * packed 6 1) k) =
      39036436379603960324436456548570245148760 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  decide +kernel

/-- Mass retained when the sibling difference budget is reduced to three. -/
theorem mass_three :
    39000000000000000000000000000000000000000 ≤ (masks.filter fun x => cost 6 x ≤ 3).card := by
  rw [card_through_three]
  refine le_trans (b := 39036436379603960324436456548570245148760) (by decide) ?_
  rw [← computed_three]
  exact le_of_eq (sum_congr rfl fun k hk => digit_masks k (Nat.le_of_lt (mem_range.mp hk)))

/-- Mass of the full family with sibling difference budget four. -/
theorem mass_all : 104600000000000000000000000000000000000000 ≤ masks.card := by
  rw [masks_card]
  decide

#print axioms mass_three
#print axioms mass_all
end ProximityGap.McaAnchorLift
