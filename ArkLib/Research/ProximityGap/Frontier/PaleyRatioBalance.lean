/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exact quadratic-character balance in a family closed under marked scaling

The second moment is the block size times the first moment, even after weighting the
blocks by any function of the squared sum. This retains information in every shell.
-/

namespace ProximityGap.PaleyRatioBalance

open Finset

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- The sum includes the distinguished entry 1. -/
def score (D : Finset F) : ℤ := ∑ x ∈ D, quadraticChar F x

private theorem scale_score (D : Finset F) {x : F} (hx : x ≠ 0) :
    score (D.image (· / x)) = quadraticChar F x * score D := by
  have hi : quadraticChar F x⁻¹ = quadraticChar F x := by
    calc
      _ = quadraticChar F (x⁻¹ * x^2) := by
        rw [map_mul, quadraticChar_sq_one' hx, mul_one]
      _ = _ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  unfold score
  rw [sum_image (fun _ _ _ _ h => (div_left_inj' hx).mp h), mul_sum]
  exact sum_congr rfl fun y _ => by rw [div_eq_mul_inv, map_mul, hi, mul_comm]

/-- The finite marked-vertex identity, including the degenerate weight zero and empty family. -/
theorem weighted_balance (T : Finset (Finset F)) (n : ℕ)
    (hcard : ∀ D ∈ T, D.card = n) (hone : ∀ D ∈ T, (1 : F) ∈ D)
    (hzero : ∀ D ∈ T, ∀ x ∈ D, x ≠ 0)
    (hscale : ∀ D ∈ T, ∀ x ∈ D, D.image (· / x) ∈ T) (w : ℤ → ℤ) :
    ∑ D ∈ T, w (score D ^ 2) * score D ^ 2 =
      (n : ℤ) * ∑ D ∈ T, w (score D ^ 2) * score D := by
  let V := T.sigma (fun D => D)
  let f : (Σ _D : Finset F, F) → (Σ _D : Finset F, F) :=
    fun z => ⟨z.1.image (· / z.2), z.2⁻¹⟩
  have hmem (z) (hz : z ∈ V) : f z ∈ V := by
    obtain ⟨hd, hx⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨hscale _ hd _ hx, mem_image.mpr ⟨1, hone _ hd, one_div _⟩⟩
  have hinv (z) (hz : z ∈ V) : f (f z) = z := by
    obtain ⟨hd, hx⟩ := mem_sigma.mp hz
    have h0 := hzero _ hd _ hx
    simp only [f, image_image, Function.comp_def, div_inv_eq_mul, div_mul_cancel₀ _ h0,
      image_id', inv_inv]
  have hsum :
      (∑ z ∈ V, (w (score z.1 ^ 2) * score z.1) * quadraticChar F z.2) =
      ∑ z ∈ V, w (score z.1 ^ 2) * score z.1 := by
    refine sum_bij' (fun z _ => f z) (fun z _ => f z) hmem hmem hinv hinv ?_
    intro z hz
    obtain ⟨hd, hx⟩ := mem_sigma.mp hz
    have h0 := hzero _ hd _ hx
    simp only [f, scale_score _ h0, mul_pow, quadraticChar_sq_one h0, one_mul]
    ring
  unfold V at hsum
  rw [sum_sigma, sum_sigma] at hsum
  calc
    _ = ∑ D ∈ T, ∑ x ∈ D, (w (score D ^ 2) * score D) * quadraticChar F x := by
      refine sum_congr rfl fun D _ => ?_
      rw [← mul_sum]
      change _ = _ * score D
      ring
    _ = _ := hsum.trans (by
      rw [mul_sum]
      refine sum_congr rfl fun D hD => ?_
      change (∑ _x ∈ D, w (score D ^ 2) * score D) = _
      rw [sum_const, nsmul_eq_mul, hcard D hD])

#print axioms weighted_balance

end ProximityGap.PaleyRatioBalance
