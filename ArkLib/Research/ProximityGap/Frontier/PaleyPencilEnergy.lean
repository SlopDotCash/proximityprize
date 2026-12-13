/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two affine energies for one multiplicity class -/

namespace ProximityGap.PaleyPencilEnergy

open Finset

/-- Apply to counts of two pencil fibres on the same labels. -/
theorem pencil {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (Q : ℝ)
    (hf : ∑ i ∈ S, f i ^ 2 ≤ Q ^ 2) (hg : ∑ i ∈ S, g i ^ 2 ≤ Q ^ 2) :
    ∑ i ∈ S, f i * g i ≤ Q ^ 2 := by
  have h := (sum_mul_sq_le_sq_mul_sq S f g).trans
    (mul_le_mul hf hg (by positivity) (sq_nonneg _))
  exact le_of_sq_le_sq (h.trans_eq (pow_two (Q ^ 2)).symm) (sq_nonneg Q)

/-- A class of k maps of multiplicity at least L and overlap at least a n.
F is the energy of this class. The constants C, D, R respectively allow
losses in the energy bound for the original family, the lower bound from
the overlap count, and the squared incidence estimate for the class. -/
theorem optimize (k L a n t Q F C D R : ℝ)
    (hk : 0 < k) (hR : 0 ≤ R)
    (hmass : k * L ≤ t ^ 2)
    (hfirst : k * L ^ 2 ≤ C * t ^ 2 * Q)
    (hlower : k ^ 4 * a ^ 6 ≤ D * n * F)
    (hupper : L ^ 2 * F ^ 2 ≤ R * k ^ 4 * (Q ^ 2 * k * L + t ^ 2 * Q ^ 2)) :
    (k * L * a ^ 2) ^ 6 ≤ 2 * R * D ^ 2 * C ^ 2 * n ^ 2 * t ^ 6 * Q ^ 4 := by
  have hbudget : Q ^ 2 * k * L + t ^ 2 * Q ^ 2 ≤ 2 * t ^ 2 * Q ^ 2 := by
    calc
      _ = Q ^ 2 * (k * L) + t ^ 2 * Q ^ 2 := by ring
      _ ≤ Q ^ 2 * t ^ 2 + t ^ 2 * Q ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hmass (sq_nonneg Q)) le_rfl
      _ = _ := by ring
  have hu := hupper.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < k ^ 4 by positivity)
  calc
    _ = (k * L ^ 2) ^ 2 * (L ^ 2 * (k ^ 4 * a ^ 6) ^ 2) := by ring
    _ ≤ (C * t ^ 2 * Q) ^ 2 * (L ^ 2 * (D * n * F) ^ 2) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hfirst 2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlower 2)
          (sq_nonneg L)) (by positivity) (by positivity)
    _ = (C * t ^ 2 * Q) ^ 2 * (D * n) ^ 2 * (L ^ 2 * F ^ 2) := by ring
    _ ≤ (C * t ^ 2 * Q) ^ 2 * (D * n) ^ 2 *
        (R * k ^ 4 * (2 * t ^ 2 * Q ^ 2)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

#print axioms pencil
#print axioms optimize
end ProximityGap.PaleyPencilEnergy
