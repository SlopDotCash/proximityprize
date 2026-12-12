/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuotientMaskBudget

/-! # Bounded sibling differences for a 256-point power quotient -/
set_option autoImplicit false
namespace ProximityGap.McaAnchorLift
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open scoped Classical

/-- Sum of absolute sibling occupancy differences. -/
def cost : (d : ℕ) → Mask d → ℕ
  | 0, _ => 0
  | d+1, (_,l,r) => ((occ (root d l) - occ (root d r)) + (occ (root d r) - occ (root d l))) + (cost d l + cost d r)

/-- The inverse root at the top is reserved for common zeros. -/
noncomputable def masks : Finset (Mask 6) :=
  univ.filter fun m => root 6 m ≤ 1 ∧ (signatures 6 m).1 = flat 6 7 ∧
    count 6 m = 130 ∧ cost 6 m ≤ 4

end ProximityGap.McaAnchorLift
