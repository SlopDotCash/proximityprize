/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks

Ported from ArkLib PR #1511, commit a97aa3bf58894455d81fc8fa29f1ac4a719a13b2.
-/
import ArkLib.Data.Probability.MaxEventProbability
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Tactic.Positivity

/-!
# Bounds on exact finite event probabilities

These bounds include the empty challenge space. The canonical executable definitions
and their supremum characterization live in `ArkLib.Data.Probability.MaxEventProbability`.
-/

namespace Probability

variable {W S : Type*} [Fintype W] [Fintype S]

/-- The maximum event count is bounded by the size of the challenge space. -/
theorem maxEventCount_le_card (bad : W → S → Bool) :
    maxEventCount bad ≤ Fintype.card S := by
  apply Finset.sup_le
  intro w _
  exact Finset.card_filter_le _ _

/-- The maximum event probability is at most one, including empty finite spaces. -/
theorem maxEventProbability_le_one (bad : W → S → Bool) : maxEventProbability bad ≤ 1 := by
  unfold maxEventProbability
  apply div_le_one_of_le₀
  · exact Nat.cast_le.mpr (maxEventCount_le_card bad)
  · positivity

end Probability

#print axioms Probability.maxEventCount_le_card
#print axioms Probability.maxEventProbability_le_one
