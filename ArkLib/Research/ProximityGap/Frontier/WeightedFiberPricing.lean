/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.ShiftedPowerLift
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTests

/-! # Affine Taylor weights pay for coordinate cuts

For order r < k, every initial coordinate weight is at most the existing
incidence price. This discharges the coordinate-degree condition in
`FiberCutIncidence` without bounding the product of the weights.
Finiteness of shifted-power fibres needs neither separability nor avoidance.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.WeightedPinnedTaylor
variable {F σ : Type*} [Field F] {r k n A ν W u b : ℕ}

/-- Each affine weight is paid for by k copies of the Taylor cost. -/
theorem weight_le_mul_cost (hkr : r < k) (i : Fin (r + 1)) :
    weight u b i ≤ k * cost r u b ν W := by
  have hu : u ≤ cost r u b ν W := le_max_left _ _
  have hb : b ≤ cost r u b ν W :=
    (Nat.le_add_right b _).trans (le_max_right _ _)
  calc
    weight u b i ≤ cost r u b ν W + cost r u b ν W * i.val :=
      Nat.add_le_add hu (Nat.mul_le_mul_right _ hb)
    _ = (i.val + 1) * cost r u b ν W := by ring
    _ ≤ k * cost r u b ν W := Nat.mul_le_mul_right _ (by omega)

/-- The geometric coordinate price is automatic in the usual Taylor range.
No hypothesis on the product of weights is used. -/
theorem weight_le_rate (hkr : r < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (i : Fin (r + 1)) : (weight u b i : ℚ) ≤ rate n A k (cost r u b ν W) := by
  have hw : (weight u b i : ℚ) ≤ ((k * cost r u b ν W : ℕ) : ℚ) :=
    Nat.cast_le.mpr (weight_le_mul_cost hkr i)
  apply hw.trans
  unfold rate
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)).mpr
  have h : k * cost r u b ν W * A ≤ k * n * cost r u b ν W := by
    calc
      _ ≤ k * cost r u b ν W * n := Nat.mul_le_mul_left _ hAn
      _ = _ := by ring
  exact_mod_cast h

/-- Clearing a common denominator in affine weights scales every coordinate. -/
theorem weight_scale (t : ℕ) {l : ℕ} (i : Fin l) :
    weight (t * u) (t * b) i = t * weight u b i := by
  unfold weight
  ring

/-- The truncated separant loss is homogeneous, including loss zero. -/
theorem loss_scale (t : ℕ) :
    loss r (t * u) (t * b) ν W = t * loss r u b ν W := by
  unfold loss
  rw [show t * u * ν + t * b * W = t * (u * ν + b * W) by ring,
    show t * u + t * b * r = t * (u + b * r) by ring, Nat.mul_sub_left_distrib]

/-- The Taylor cost scales exactly, even at the change of active maximum. -/
theorem cost_scale (t : ℕ) :
    cost r (t * u) (t * b) ν W = t * cost r u b ν W := by
  unfold cost
  rw [loss_scale, show t * b + 2 * (t * loss r u b ν W) =
    t * (b + 2 * loss r u b ν W) by ring, Nat.mul_max_mul_left]

/-- Scaling the Taylor weights scales the incidence price linearly. -/
theorem rate_scale (t : ℕ) :
    rate n A k (cost r (t * u) (t * b) ν W) =
      (t : ℚ) * rate n A k (cost r u b ν W) := by
  rw [cost_scale]
  unfold rate
  push_cast
  ring

/-- The hypersurface bound after dividing by lift multiplicity. This is an
arithmetic expression, not an assertion of a list bound. -/
def affinePrice (r u b ν W n A k : ℕ) : ℚ :=
  ((u * ν + b * W : ℕ) : ℚ) * rate n A k (cost r u b ν W) ^ r /
    ∏ i : Fin (r + 1), (weight u b i : ℚ)

/-- Arbitrary positive common scaling has no cost after division by the number
of sheets. Thus clearing rational affine weights introduces no price penalty. -/
theorem affinePrice_scale (t : ℕ) (ht : 0 < t) :
    affinePrice r (t * u) (t * b) ν W n A k = affinePrice r u b ν W n A k := by
  unfold affinePrice
  simp_rw [weight_scale, Nat.cast_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    rate_scale, mul_pow]
  have hnum : ((t * u * ν + t * b * W : ℕ) : ℚ) =
      (t : ℚ) * ((u * ν + b * W : ℕ) : ℚ) := by push_cast; ring
  rw [hnum]
  have he : (t : ℚ) * ((u * ν + b * W : ℕ) : ℚ) *
      ((t : ℚ) ^ r * rate n A k (cost r u b ν W) ^ r) =
      (t : ℚ) ^ (r + 1) * (((u * ν + b * W : ℕ) : ℚ) *
        rate n A k (cost r u b ν W) ^ r) := by rw [pow_succ]; ring
  rw [he]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast ht.ne' : (t : ℚ) ≠ 0))

end ProximityGap.WeightedPinnedTaylor
namespace ProximityGap.ShiftedPowerLift
open MvPolynomial
variable {F σ : Type*} [Field F]

/-- The coordinate polynomial of the power map has degree at most its weight. -/
theorem coordinate_degree_le (w : σ → ℕ) (γ : σ → F) (i : σ) :
    (X i ^ w i + C (γ i) : MvPolynomial σ F).totalDegree ≤ w i := by
  apply (totalDegree_add _ _).trans
  simp

/-- This also holds at every branch value and in inseparable characteristic. -/
theorem coordinate_fiber_finite [Finite σ] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (γ y : σ → F) :
    {x : σ → F | ∀ i, aeval x (X i ^ w i + C (γ i)) = y i}.Finite := by
  classical
  let _ := Fintype.ofFinite σ
  apply (fiber w γ y).finite_toSet.subset
  intro x hx
  change x ∈ fiber w γ y
  rw [mem_fiber w hw]
  ext i
  simpa [powerMap] using hx i

/-- Coordinate evaluation agrees with the already exposed power map. -/
theorem coordinate_evaluation (w : σ → ℕ) (γ x : σ → F) :
    (fun i => aeval x (X i ^ w i + C (γ i))) = powerMap w γ x := by
  ext i
  simp [powerMap]

end ProximityGap.ShiftedPowerLift
#print axioms ProximityGap.WeightedPinnedTaylor.weight_le_mul_cost
#print axioms ProximityGap.WeightedPinnedTaylor.weight_le_rate
#print axioms ProximityGap.ShiftedPowerLift.coordinate_degree_le
#print axioms ProximityGap.ShiftedPowerLift.coordinate_fiber_finite
#print axioms ProximityGap.ShiftedPowerLift.coordinate_evaluation

#print axioms ProximityGap.WeightedPinnedTaylor.weight_scale
#print axioms ProximityGap.WeightedPinnedTaylor.loss_scale
#print axioms ProximityGap.WeightedPinnedTaylor.cost_scale
#print axioms ProximityGap.WeightedPinnedTaylor.rate_scale
#print axioms ProximityGap.WeightedPinnedTaylor.affinePrice_scale
