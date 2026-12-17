/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Removing a controlled overlap between two pole palettes

The finite overlap inequality and the arithmetic of the external named-field
census. These theorems do not assert that the production census was evaluated
in Lean. The semantic list lift is in `QuarterFibreReserve.third_fibre_list`.
-/
set_option autoImplicit false
namespace ProximityGap.PoleOverlapRefinement
open Finset

/-- It suffices to bound the intersection by a larger, easier-to-count set. -/
theorem controlled_union {I : Type*} [DecidableEq I] (A B E : Finset I)
    (h : A ∩ B ⊆ E) : A.card + B.card ≤ (A ∪ B).card + E.card := by
  have he := card_le_card h
  have hu := card_union_add_card_inter A B
  omega

/-- If all selected pole supports lie in `E`, deleting every low-cost support
from the opposite palette gives a valid lower bound for the union. -/
theorem pruning_bound {I : Type*} [DecidableEq I] (A B E : Finset I)
    (h : B ⊆ E) : A.card - (A ∩ E).card + B.card ≤ (A ∪ B).card := by
  have hi : A ∩ B ⊆ A ∩ E := inter_subset_inter_left h
  have hc := controlled_union A B (A ∩ E) hi
  have he : (A ∩ E).card ≤ A.card := card_le_card inter_subset_left
  omega

/-- First-prime arithmetic, conditional only in its interpretation as a census. -/
theorem first_arithmetic :
    113316 * 37 ≤ (2 ^ 22 : ℕ) ∧ 111137 * 37 ≤ (2 ^ 22 : ℕ) ∧
    848495110 - 2660278 + 229798790 = (1075633622 : ℕ) ∧
    1075633622 = (2 ^ 30 + 1891798 : ℕ) ∧
    36 * 2 ^ 22 + (2 ^ 22 - 1) + 37 + 918552540 = (2 ^ 30 : ℕ) ∧
    918552540 + 1 = (918552541 : ℕ) := by norm_num

/-- Second-prime arithmetic; the marked recurrence is checked separately. -/
theorem second_arithmetic :
    349504 * 12 ≤ (2 ^ 22 : ℕ) ∧ 347852 * 12 ≤ (2 ^ 22 : ℕ) ∧
    1735237635 - 4225686 + 422820304 = (2153832253 : ℕ) ∧
    2153832253 = (2 ^ 31 + 6348605 : ℕ) ∧
    36 * 2 ^ 22 + (2 ^ 22 - 1) + 12 + 918552565 = (2 ^ 30 : ℕ) ∧
    918552565 + 1 = (918552566 : ℕ) := by norm_num

#print axioms controlled_union
#print axioms pruning_bound
#print axioms first_arithmetic
#print axioms second_arithmetic
end ProximityGap.PoleOverlapRefinement
