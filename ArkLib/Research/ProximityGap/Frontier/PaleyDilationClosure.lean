/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint

/-!
# Closure of the dilations meeting a finite set

If all the translates meeting the original set fit inside fewer than twice as
many labels, the corresponding dilations form a subgroup. Distinct quotient
classes translate the enlarged set to disjoint blocks.
-/

set_option autoImplicit false
namespace ProximityGap.PaleyDilationClosure

open Finset

variable {G : Type*} [CommGroup G]

/-- The elements of the ambient subgroup which carry some label back into the sample. -/
def returns (H : Subgroup G) (Y : Finset G) : Set G :=
  {d | d ∈ H ∧ ∃ y ∈ Y, d * y ∈ Y}

private theorem ratio_mem {H : Subgroup G} {Y : Finset G} {x y a b : G}
    (hx : x ∈ H) (hy : y ∈ H) (ha : a ∈ Y) (hb : b ∈ Y) (he : x * a = y * b) :
    x * y⁻¹ ∈ returns H Y := by
  refine ⟨H.mul_mem hx (H.inv_mem hy), a, ha, ?_⟩
  rwa [mul_comm x y⁻¹, mul_assoc, he, inv_mul_cancel_left]

/-- The enclosing set U need only contain the translates, and equality with
their union is unnecessary. -/
theorem closure (H : Subgroup G) (Y U : Finset G) (hne : Y.Nonempty)
    (hcover : ∀ d ∈ returns H Y, ∀ y ∈ Y, d * y ∈ U)
    (hsmall : U.card < 2 * Y.card) :
    ∃ D : Subgroup G, ∀ d, d ∈ D ↔ d ∈ returns H Y := by
  classical
  have h1 : (returns H Y).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨1, H.one_mem, y, hy, by simpa using hy⟩
  have hdiv : ∀ x ∈ returns H Y, ∀ y ∈ returns H Y, x * y⁻¹ ∈ returns H Y := by
    intro x hx y hy
    let T (d : G) := Y.image (d * ·)
    have sub (d : G) (hd : d ∈ returns H Y) : T d ⊆ U := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact hcover d hd a ha
    have size (d : G) : (T d).card = Y.card :=
      card_image_of_injective (f := (d * ·)) Y (fun _ _ h => mul_left_cancel h)
    have meet : ¬Disjoint (T x) (T y) := by
      intro hd
      have hle := card_le_card (union_subset (sub x hx) (sub y hy))
      rw [card_union_of_disjoint hd, size, size, ← Nat.two_mul] at hle
      exact (not_le.mpr hsmall) hle
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp meet
    obtain ⟨a, ha, he⟩ := mem_image.mp hz
    obtain ⟨b, hb, he'⟩ := mem_image.mp hz'
    exact ratio_mem hx.1 hy.1 ha hb (he.trans he'.symm)
  exact ⟨Subgroup.ofDiv (returns H Y) h1 hdiv, fun _ => Iff.rfl⟩

/-- Equality between two labels of the completed blocks forces equality of
the corresponding quotient classes. -/
theorem block_collision {H D : Subgroup G} {Y : Finset G}
    (hD : ∀ d, d ∈ D ↔ d ∈ returns H Y)
    {u v d e a b : G} (hu : u ∈ H) (hv : v ∈ H) (hd : d ∈ D) (he : e ∈ D)
    (ha : a ∈ Y) (hb : b ∈ Y) (hc : u * (d * a) = v * (e * b)) :
    u * v⁻¹ ∈ D := by
  have hud := H.mul_mem hu ((hD d).mp hd).1
  have hve := H.mul_mem hv ((hD e).mp he).1
  rw [← mul_assoc, ← mul_assoc] at hc
  have hr := (hD _).mpr (ratio_mem hud hve ha hb hc)
  rw [show u * d * (v * e)⁻¹ = u * v⁻¹ * (d * e⁻¹) by
    rw [mul_inv_rev]
    ac_rfl] at hr
  have h := D.mul_mem hr (D.inv_mem (D.mul_mem hd (D.inv_mem he)))
  rw [mul_assoc, mul_inv_cancel, mul_one] at h
  exact h

/-- Distinct quotient classes have disjoint translates of the full return set times Y. -/
theorem disjoint_blocks {H D : Subgroup G} {Y : Finset G}
    (hD : ∀ d, d ∈ D ↔ d ∈ returns H Y)
    {u v : G} (hu : u ∈ H) (hv : v ∈ H) (hne : u * v⁻¹ ∉ D) :
    Disjoint {x | ∃ d ∈ D, ∃ a ∈ Y, u * (d * a) = x}
      {x | ∃ e ∈ D, ∃ b ∈ Y, v * (e * b) = x} := by
  apply Set.disjoint_left.mpr
  rintro z ⟨d, hd, a, ha, rfl⟩ ⟨e, he, b, hb, hc⟩
  exact hne (block_collision hD hu hv hd he ha hb hc.symm)

#print axioms closure
#print axioms block_collision
#print axioms disjoint_blocks
end ProximityGap.PaleyDilationClosure
