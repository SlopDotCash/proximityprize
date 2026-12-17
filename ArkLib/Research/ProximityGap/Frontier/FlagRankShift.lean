/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagRankEvaluation

/-! # Removing the forced value-slot factors from a flag slice

A positive-factor cap forces at least `t - min t X` value-slot factors.
Its rank evaluator is exactly the ordinary slice at the smaller degree,
with the contact multiplicity reduced by that number. This is an identity
of the proved upper bounds, not a claim that either is the actual rank.
-/
set_option autoImplicit false

namespace ProximityGap.FlagTriangularThree
open Finset ThirdOrderAllWidthLists

/-- An exact reduction to the existing one-ceiling evaluator, including zero multiplicity. -/
theorem layer_eq_shifted (m W X t : ℕ) :
    layer m W X t =
      LayeredTriangularThree.layer (m - (t - min t X)) W (min t X) := by
  simp only [layer, LayeredTriangularThree.layer, sumTo_eq]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases h : a + j + i ≤ min t X
  · simp only [ite_eq_left h]
    omega
  · simp only [ite_eq_right h]

/-- Apply the shift separately in each homogeneous degree of an arbitrary flag. -/
theorem fast_eq_shifted (m : ℕ) (W X : ℕ → ℕ) (V : ℕ) :
    fast m W X V = sumTo (fun t =>
      LayeredTriangularThree.layer (m - (t - min t (X t))) (W t) (min t (X t)))
        (V + 1) := by
  simp only [fast, layer_eq_shifted]

#print axioms layer_eq_shifted
#print axioms fast_eq_shifted
end ProximityGap.FlagTriangularThree
