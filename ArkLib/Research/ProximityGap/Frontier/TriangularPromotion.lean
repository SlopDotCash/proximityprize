/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Basic

/-!
# Seven linear regions for the triangular contact gain

The variables are integers, so the inner comparisons need no truncated subtraction.
The smallest permitted u accounts for either four or three successive gains.
The maximal v for this u removes two auxiliary variables without changing feasibility.
This is the arithmetic reduction only. The local polynomial basis and the count
of points in the resulting polytopes are separate steps.
-/
set_option autoImplicit false
namespace ProximityGap.TriangularPromotion

/-- Existence of a valid allocation. The bound B is the number of available
zero-order factors after the positive-order cutoff. -/
def allocation (B i j a C z δ : ℤ) : Prop :=
  ∃ u v g : ℤ, 0 ≤ u ∧ u ≤ B ∧ 0 ≤ v ∧ 0 ≤ g ∧ g ≤ a ∧ g ≤ C ∧
    δ ≤ 3*u + min u C ∧ δ ≤ i+u+2*v+min v C ∧ δ ≤ i+j+z+g ∧ u+v+g ≤ z

/-- Either u is under the cap and there are four possibilities, or the
cap binds and there are three. -/
def slice (C δ u : ℤ) : Prop :=
  1 ≤ u ∧ ((u ≤ C ∧ 0 ≤ 4*u-δ ∧ 4*u-δ < 4) ∨
    (C < u ∧ 0 ≤ 3*u+C-δ ∧ 3*u+C-δ < 3))

/-- Constraints for a proposed upper bound h for v. -/
def fits (i C δ u h : ℤ) : Prop :=
  0 ≤ h ∧ δ-i-u ≤ 3*h ∧ δ-i-u-C ≤ 2*h

/-- The common linear inequalities of the seven regions. -/
def region (B i j a C z δ u : ℤ) : Prop :=
  let g := δ-i-j-z
  slice C δ u ∧ u ≤ B ∧ g ≤ a ∧ g ≤ C ∧
    fits i C δ u (z-u) ∧ fits i C δ u (z-u-g)

theorem slice_iff {C δ u : ℤ} (hc : 0 ≤ C) (hd : 0 < δ) :
    slice C δ u ↔ u = max ((δ+3)/4) ((δ-C+2)/3) := by
  unfold slice
  omega

private theorem lower {C δ u : ℤ} (h : slice C δ u) :
    δ ≤ 3*u + min u C := by
  unfold slice at h
  omega

/-- There is no loss in using the smallest possible u. -/
private theorem least {C δ u U : ℤ} (h : slice C δ u) (hu : δ ≤ 3*U + min U C) :
    u ≤ U := by
  unfold slice at h
  omega

private theorem fit_down {i C δ u U v h : ℤ} (hu : u ≤ U) (hv : 0 ≤ v)
    (hh : v + U ≤ h + u) (hd : δ ≤ i+U+2*v+min v C) :
    fits i C δ u h := by
  unfold fits
  omega

/-- The two linear tests on v implement a single test at the maximum
permitted value z-u-max(0,g). -/
private theorem fit_up {i C δ u z g : ℤ} (h₁ : fits i C δ u (z-u))
    (h₂ : fits i C δ u (z-u-g)) :
    let v := z-u-max 0 g
    0 ≤ v ∧ δ ≤ i+u+2*v+min v C := by
  unfold fits at h₁ h₂
  dsimp
  omega

theorem region_iff {B i j a C z δ u : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ C) (hd : 0 < δ) :
    region B i j a C z δ u ↔
      allocation B i j a C z δ ∧ u = max ((δ+3)/4) ((δ-C+2)/3) := by
  constructor
  · rintro ⟨hs,hB,hga,hgC,h₁,h₂⟩
    have hv := fit_up h₁ h₂
    refine ⟨⟨u,z-u-max 0 (δ-i-j-z),max 0 (δ-i-j-z),?_,hB,hv.1,?_,?_,?_,
      lower hs,hv.2,?_,?_⟩,(slice_iff hc hd).mp hs⟩
    · have := hs.1; omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨⟨U,v,g,_,hU,hv,hg,hga,hgC,hlo,hhi,hdg,hz⟩,hu⟩
    have hs := (slice_iff hc hd).mpr hu
    have hle := least hs hlo
    exact ⟨hs, by omega, by omega, by omega,
      fit_down hle hv (by omega) hhi, fit_down hle hv (by omega) hhi⟩

/-- Each accepted positive gain contributes to exactly one region at one u. -/
theorem allocation_iff {B i j a C z δ : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ C) (hd : 0 < δ) :
    allocation B i j a C z δ ↔ ∃! u, region B i j a C z δ u := by
  constructor
  · intro h
    exact ⟨_, (region_iff ha hc hd).mpr ⟨h,rfl⟩, fun _ hu => ((region_iff ha hc hd).mp hu).2⟩
  · rintro ⟨u,hu,_⟩
    exact ((region_iff ha hc hd).mp hu).1

#print axioms allocation_iff

end ProximityGap.TriangularPromotion
