/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 18)
-/
import Mathlib.Tactic

/-!
# Lane 18 — two asymmetric one-parameter families for the dimension-four pattern `(3,3,2)`

For a Reed–Solomon code of dimension four, the order-3 higher-MDS condition for index sets
`J₁, J₂` of size three and `J₃ = {a, b}` of size two (pairwise disjoint) fails exactly when the two
planes spanned by the points of `J₁`, `J₂` on the twisted cubic and the secant through `a, b` have
a common point, i.e. when

`f₁(a) · f₂(b) = f₁(b) · f₂(a)`,  `fᵢ(X) = ∏_{x ∈ Jᵢ} (X - x)`

(`secantPlaneDet` below; the reduction itself is *not* formalised here).

This file proves that this binomial vanishes identically on two explicit families
(`secantPlaneDet_familyOne`, `secantPlaneDet_familyTwo`), in every field and for every nonzero
`t`; by homogeneity all eight points may also be multiplied by a common factor.  Both were
found by the exact probe `scripts/probes/s16_l18_dim4_332.py` on the `2^ν`-th roots of unity,
where (`t = ζ^m`) they are of "duplication type": the six differences on the two sides do not
match term by term, and the relation uses `1 - x² = (1 - x)(1 + x)`, as family **T** does in
dimension three.  Neither configuration is preserved by a reflection or rotation of the circle.

Nothing here bounds a list size; these are explicit *failures* of a genericity property.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L18Dim4

variable {F : Type*} [Field F]

/-- `f₁(a) f₂(b) - f₁(b) f₂(a)` for `f₁ = (X - x₁)(X - x₂)(X - x₃)`,
`f₂ = (X - y₁)(X - y₂)(X - y₃)`. -/
def secantPlaneDet (a b x₁ x₂ x₃ y₁ y₂ y₃ : F) : F :=
  (a - x₁) * (a - x₂) * (a - x₃) * ((b - y₁) * (b - y₂) * (b - y₃))
    - (b - x₁) * (b - x₂) * (b - x₃) * ((a - y₁) * (a - y₂) * (a - y₃))

/-- Homogeneity: a common factor on all eight points scales the binomial by `c⁶`. -/
theorem secantPlaneDet_smul (c a b x₁ x₂ x₃ y₁ y₂ y₃ : F) :
    secantPlaneDet (c * a) (c * b) (c * x₁) (c * x₂) (c * x₃) (c * y₁) (c * y₂) (c * y₃)
      = c ^ 6 * secantPlaneDet a b x₁ x₂ x₃ y₁ y₂ y₃ := by
  unfold secantPlaneDet
  ring

/-- Family one: `a = 1`, `b = t`, `J₁ = {t², -t², t⁻³}`, `J₂ = {t⁵, t⁶, -t⁻²}`. -/
theorem secantPlaneDet_familyOne (t : F) (ht : t ≠ 0) :
    secantPlaneDet 1 t (t ^ 2) (-t ^ 2) (t ^ 3)⁻¹ (t ^ 5) (t ^ 6) (-(t ^ 2)⁻¹) = 0 := by
  unfold secantPlaneDet
  field_simp
  ring

/-- Family two: `a = 1`, `b = t`, `J₁ = {t², t⁻⁴, t⁻¹}`, `J₂ = {t⁶, -t⁻², t⁻²}`. -/
theorem secantPlaneDet_familyTwo (t : F) (ht : t ≠ 0) :
    secantPlaneDet 1 t (t ^ 2) (t ^ 4)⁻¹ t⁻¹ (t ^ 6) (-(t ^ 2)⁻¹) (t ^ 2)⁻¹ = 0 := by
  unfold secantPlaneDet
  field_simp
  ring

#print axioms secantPlaneDet_smul
#print axioms secantPlaneDet_familyOne
#print axioms secantPlaneDet_familyTwo

end ArkLib.ProximityGap.Frontier.S16L18Dim4
