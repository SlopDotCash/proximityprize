/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper sections with local images and a second set of row conditions

The local test is membership in an embedded space. Row conditions are
charged only on its inverse image. The arithmetic allows a signed cutoff
and an unbounded nonnegative excess in discounted degree.
The concrete spaces, local ranks and geometric counts are separate inputs.
-/

namespace ProximityGap.PrizeSignedEighth
open Module

variable {F : Type*} [Field F]
variable {V W U R : Type*}
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable [AddCommGroup W] [Module F W] [FiniteDimensional F W]
variable [AddCommGroup U] [Module F U] [FiniteDimensional F U]
variable [AddCommGroup R] [Module F R] [FiniteDimensional F R]

/-- The two successive systems of constraints have a common solution outside
the forbidden subspace. The row map is only required on the local kernel. -/
theorem proper_lift (E : V →ₗ[F] W) (G : U →ₗ[F] W) (hG : Function.Injective G)
    (B : Submodule F V) (rows : LinearMap.ker ((LinearMap.range G).mkQ.comp E) →ₗ[F] R)
    (budget : finrank F W + finrank F (LinearMap.range rows) + finrank F B <
        finrank F V + finrank F U) :
    ∃ x : LinearMap.ker ((LinearMap.range G).mkQ.comp E),
      E x ∈ LinearMap.range G ∧ rows x = 0 ∧ (x : V) ∉ B := by
  let Q := (LinearMap.range G).mkQ.comp E
  have h₁ := Q.finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_le (LinearMap.range Q)
  have h₃ := (LinearMap.range G).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hG] at h₃
  have h₄ := rows.finrank_range_add_finrank_ker
  by_contra no
  have hinc : ∀ x : LinearMap.ker rows, ((x.val : LinearMap.ker Q) : V) ∈ B := by
    intro x
    by_contra hx
    apply no
    refine ⟨x.val, ?_, x.property, hx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp x.val.property
  let ι : (LinearMap.ker rows) →ₗ[F] B :=
    ((LinearMap.ker Q).subtype.comp (LinearMap.ker rows).subtype).codRestrict B hinc
  have hi : Function.Injective ι := by
    intro x y h
    have hv : ((ι x : B) : V) = (ι y : V) := congrArg (fun t : B => (t : V)) h
    exact Subtype.ext (Subtype.ext hv)
  have h₅ := LinearMap.finrank_le_finrank_of_injective hi
  change finrank F (LinearMap.range rows) + finrank F (LinearMap.ker rows) =
    finrank F (LinearMap.ker Q) at h₄
  omega

/-- Lifting to height H gives the signed quotient comparison after
the extra row conditions and the multiples have been charged. -/
theorem signed_margin (H L Z Y C C' Δ cost : ℤ) :
    (H * Z - C) - cost - (H - L) * (Z - Y) - ((H - Δ) * Y - C') =
    L * (Z - Y) - C + C' + Δ * Y - cost := by ring

/-- The zero-excess test suffices for every larger discounted degree. -/
theorem margin_for_all_excess (L α Z Y C C' Δ cost : ℤ)
    (base : 0 < L * (Z - Y) - C + C' + Δ * Y - cost)
    (slope : 0 ≤ Y - α * (Z - Y)) (e : ℤ) (he : 0 ≤ e) :
    0 < (L - α * e) * (Z - Y) - C + C' + (Δ + e) * Y - cost := by
  have prod := mul_nonneg he slope
  linarith only [base, prod]

/-- Arithmetic for the limiting row with positive degree 15. The four
moments and the maximum difference of ranks are externally computed. -/
theorem positive_degree_fifteen :
    let Z : ℤ := 4047938907961046452226976251318071748065799
    let Y : ℤ := 4047938589251235363794158126203011139454765
    let P : ℤ := 5102622518696336998015608507294528545208280397544506
    let P' : ℤ := 5102622034186568314573497127134974556530991425942260
    let U₀ : ℤ := 3517285221061389433577367265326764080070201032054912
    let U₁ : ℤ := 3517284889698827104869776398621098446914980982841255
    let cost : ℤ := 1073741824 * 39223077268041148121478412319055560140109282
    let Δ : ℤ := 34 * 134217727 - 17
    let L : ℤ := 1084673249 * 310672119 - 12395567 * (Δ + 310672119 - 134217727 + 4)
    let C : ℤ := 134217727 * P - U₀
    let C' : ℤ := 134217727 * P' - U₁
    ∀ e : ℤ, 0 ≤ e →
      0 < (L - 12395567 * e) * (Z - Y) - C + C' + (Δ + e) * Y - cost := by
  dsimp only
  exact margin_for_all_excess _ _ _ _ _ _ _ _ (by decide) (by decide)

#print axioms proper_lift
#print axioms signed_margin
#print axioms margin_for_all_excess
#print axioms positive_degree_fifteen
end ProximityGap.PrizeSignedEighth
