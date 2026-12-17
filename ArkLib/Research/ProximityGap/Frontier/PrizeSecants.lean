/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Reciprocal minors for split cubic secants

The algebraic identities below reduce collinearity of self-reciprocal
monic cubics to one minor. In the equal-product case its normalization
is anti-invariant, so multiplying by an anti-invariant square root of
minus one puts it in the fixed field. Norm estimates and the finite
census using these identities are written in `pp26-secants.md`.
-/
set_option autoImplicit false
namespace ProximityGap.PrizeSecants

variable {F : Type*} [Field F]

/-- Affine collinearity minor in two coordinates. -/
def chord (a b c u v w : F) : F := (v-u)*(c-a)-(w-u)*(b-a)

/-- Reciprocal conjugation exchanges the two nonconstant cubic minors. -/
theorem reciprocal_chord (σ : F ≃+* F) (a b c u v w : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hσu : σ u = u⁻¹) (hσv : σ v = v⁻¹) (hσw : σ w = w⁻¹) :
    chord (u*σ a) (v*σ b) (w*σ c) u v w =
      -(u*v*w) * σ (chord a b c u v w) := by
  simp only [chord, map_sub, map_mul, hσu, hσv, hσw]
  field_simp
  ring

/-- One vanishing minor implies the other when root products are units. -/
theorem reciprocal_chord_zero (σ : F ≃+* F) (a b c u v w : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hσu : σ u = u⁻¹) (hσv : σ v = v⁻¹) (hσw : σ w = w⁻¹)
    (h : chord a b c u v w = 0) :
    chord (u*σ a) (v*σ b) (w*σ c) u v w = 0 := by
  rw [reciprocal_chord σ a b c u v w hu hv hw hσu hσv hσw, h, map_zero, mul_zero]

/-- Equal root products leave a normalized minor which changes sign. -/
theorem equal_product_anti_invariant (σ : F ≃+* F)
    (hσ : ∀ x, σ (σ x) = x) (a b c : F) :
    σ ((b-a)*(σ c-σ a)-(c-a)*(σ b-σ a)) =
      -((b-a)*(σ c-σ a)-(c-a)*(σ b-σ a)) := by
  simp only [map_sub, map_mul, hσ]
  ring

/-- An anti-invariant multiplier puts the normalized minor in the fixed field. -/
theorem equal_product_fixed (σ : F ≃+* F)
    (hσ : ∀ x, σ (σ x) = x) (i a b c : F) (hi : σ i = -i) :
    σ (i*((b-a)*(σ c-σ a)-(c-a)*(σ b-σ a))) =
      i*((b-a)*(σ c-σ a)-(c-a)*(σ b-σ a)) := by
  rw [map_mul, hi, equal_product_anti_invariant σ hσ]
  ring

/-- A nonzero product-coordinate difference recovers the same affine parameter
in every coordinate whose chord vanishes. -/
theorem chord_recovers_parameter (a b c u v w : F) (huv : v-u ≠ 0)
    (h : chord a b c u v w = 0) :
    c = a + (w-u)/(v-u)*(b-a) := by
  dsimp [chord] at h
  field_simp [huv]
  linear_combination h

/-- Both cyclotomic bounds are strictly below a positive 128-bit budget field. -/
theorem transfer_cutoffs : (3:ℕ)^56 < 3^80 ∧ (3:ℕ)^80 < 2^128 := by
  norm_num

#print axioms reciprocal_chord
#print axioms reciprocal_chord_zero
#print axioms equal_product_anti_invariant
#print axioms equal_product_fixed
#print axioms chord_recovers_parameter
#print axioms transfer_cutoffs
end ProximityGap.PrizeSecants
