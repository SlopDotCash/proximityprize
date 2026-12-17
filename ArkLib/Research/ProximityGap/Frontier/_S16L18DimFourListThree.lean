/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 18)
-/
import Mathlib.Tactic

/-!
# Lane 18 — an asymmetric two-parameter family for dimension four, list size three

For a Reed–Solomon code of dimension four the pattern `(3,3,3,3)` (four pairwise disjoint index
sets of size three) is the list-size-3 analogue of the dimension-three involution condition: the
four planes through the triples of points on the twisted cubic `x ↦ (1 : x : x² : x³)` have a
common point iff the four monic split cubics `∏_{x ∈ Jᵢ} (X - x)` are linearly dependent, i.e.
iff the `4 × 4` determinant of the rows `(1, e₁, e₂, e₃)(Jᵢ)` (elementary symmetric functions)
vanishes.  That determinant is `cubicDet` below (written out by cofactor expansion).  The
reduction from the higher-order MDS property to this determinant is *not* formalised here.

`cubicDet_family` proves, in every commutative ring containing an element `w` with `w² = -1`,
that the determinant vanishes identically on the two-parameter family

`{S U², w U², -S}, {-U, w S² U, U}, {-S U², S, w}, {-S U, S U, w U}`

(and, by `cubicDet_smul`, on all its multiples by a common factor `c`): the determinant equals
`w S³ U⁴ (S² - 1)(U - 1)³(U + 1) · (w² + 1)`.  It is the dimension-four, list-size-three
analogue of family **T** (`_S16L18PolygonInvolution.involutionDet_doubling`).

What the exact probes say about it (`scripts/probes/s16_l18_dim4_3333_family_check.py`, found with
`s16_l18_dim4_3333.c`, `_family.c`, `_uniform.py`; not part of the kernel check): on `μ_{2^ν}` with
`w = ζ^{n/4}`, `S, U ∈ μ_n`, there are `16, 368, 2608` parameter pairs `(S, U)` giving twelve
distinct points for `n = 16, 32, 64`, of which `16, 352, 2240` give a configuration fixed by no map
`x ↦ ζ^c x^u` (`u` odd), i.e. by no rotation, reflection or Galois automorphism; none of them has
three dependent cubics or four equal products (so none comes from a lower-order failure or from the
common-product family). So asymmetric families like **T** persist to dimension four and list size
three. Nothing here bounds a list size; it is an explicit failure of a genericity property.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L18Dim4L3

variable {R : Type*} [CommRing R]

/-- The `3 × 3` determinant, expanded along the first row. -/
def det3 (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- The `4 × 4` determinant of the rows `(1, pₖ, qₖ, sₖ)`, expanded along the first row. -/
def det4Rows (p₀ q₀ s₀ p₁ q₁ s₁ p₂ q₂ s₂ p₃ q₃ s₃ : R) : R :=
  det3 p₁ q₁ s₁ p₂ q₂ s₂ p₃ q₃ s₃ - p₀ * det3 1 q₁ s₁ 1 q₂ s₂ 1 q₃ s₃
    + q₀ * det3 1 p₁ s₁ 1 p₂ s₂ 1 p₃ s₃ - s₀ * det3 1 p₁ q₁ 1 p₂ q₂ 1 p₃ q₃

/-- The determinant of the four rows `(1, e₁, e₂, e₃)` (elementary symmetric functions) of four
triples.  Up to sign it is the determinant of the coefficient vectors of the four monic split
cubics `(X - x)(X - y)(X - z)`, so over a field it vanishes iff they are linearly dependent. -/
def cubicDet (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ t₁ t₂ t₃ : R) : R :=
  det4Rows (x₁ + x₂ + x₃) (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) (x₁ * x₂ * x₃)
    (y₁ + y₂ + y₃) (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) (y₁ * y₂ * y₃)
    (z₁ + z₂ + z₃) (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) (z₁ * z₂ * z₃)
    (t₁ + t₂ + t₃) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (t₁ * t₂ * t₃)

/-- Homogeneity: a common factor on all twelve points scales the determinant by `c⁶`. -/
theorem cubicDet_smul (c x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ t₁ t₂ t₃ : R) :
    cubicDet (c * x₁) (c * x₂) (c * x₃) (c * y₁) (c * y₂) (c * y₃) (c * z₁) (c * z₂) (c * z₃)
        (c * t₁) (c * t₂) (c * t₃)
      = c ^ 6 * cubicDet x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ t₁ t₂ t₃ := by
  simp only [cubicDet, det4Rows, det3]
  ring

/-- **An asymmetric two-parameter family for the pattern `(3,3,3,3)`.**  If `w² = -1`, the
four triples `{S U², w U², -S}`, `{-U, w S² U, U}`, `{-S U², S, w}`, `{-S U, S U, w U}` give
linearly dependent split cubics, for all `S, U`. -/
theorem cubicDet_family (w S U : R) (hw : w ^ 2 = -1) :
    cubicDet (S * U ^ 2) (w * U ^ 2) (-S) (-U) (w * S ^ 2 * U) U (-(S * U ^ 2)) S w
      (-(S * U)) (S * U) (w * U) = 0 := by
  simp only [cubicDet, det4Rows, det3]
  linear_combination (w * S ^ 3 * U ^ 4 * (S - 1) * (S + 1) * (U - 1) ^ 3 * (U + 1)) * hw

#print axioms cubicDet_smul
#print axioms cubicDet_family

end ArkLib.ProximityGap.Frontier.S16L18Dim4L3
