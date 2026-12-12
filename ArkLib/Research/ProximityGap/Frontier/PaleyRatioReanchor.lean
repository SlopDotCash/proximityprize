/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finset.Card

/-!
# Reanchoring a clique of cross-ratios

A block includes the anchor 1. The other vertices form a clique for the ratio test.
Scaling by a marked vertex swaps it with the anchor. The reflection exchanges zero
and one, keeping the formal slot for the anchor. Both operations are involutions on
blocks with one marked nonanchor vertex.
-/

namespace ProximityGap.PaleyRatioReanchor

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- All ordered ratios of different entries lie in the support. -/
structure Block (H : Finset F) (n : ℕ) (D : Finset F) : Prop where
  card : D.card = n
  one : (1 : F) ∈ D
  nonzero : ∀ x ∈ D, x ≠ 0
  ratio : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x / y ∈ H

/-- The complement operation is a graph automorphism on the ratio support. -/
structure Symmetry (H : Finset F) : Prop where
  inv : ∀ x ∈ H, x⁻¹ ∈ H
  refl : ∀ x ∈ H, 1 - x ∈ H
  edge : ∀ x ∈ H, ∀ y ∈ H, x / y ∈ H → (1 - x) / (1 - y) ∈ H

/-- A block with one marked point outside the anchor. -/
def Marked (H : Finset F) (n : ℕ) :=
  {z : Finset F × F // Block H n z.1 ∧ z.2 ∈ z.1 ∧ z.2 ≠ 1}

variable {H D : Finset F} {n : ℕ}

omit [DecidableEq F] in
theorem Block.mem (h : Block H n D) {x : F} (hx : x ∈ D) (hne : x ≠ 1) : x ∈ H := by
  simpa using h.ratio x hx 1 h.one hne

theorem Block.scale (h : Block H n D) {x : F} (hx : x ∈ D) :
    Block H n (D.image (· / x)) := by
  have h0 := h.nonzero x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (card_image_of_injective D (fun _ _ hxy => (div_left_inj' h0).mp hxy)).trans h.card
  · exact mem_image.mpr ⟨x, hx, div_self h0⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    exact div_ne_zero (h.nonzero u hu) h0
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    rw [div_div_div_cancel_right₀ h0]
    exact h.ratio u hu v hv (fun e => hab (by rw [e]))

/-- Exchange the third anchor and the marked point. -/
def swap (z : Marked H n) : Marked H n :=
  let D := z.val.1
  let x := z.val.2
  have h : Block H n D := z.property.1
  have hx : x ∈ D := z.property.2.1
  ⟨(D.image (· / x), x⁻¹), h.scale hx, mem_image.mpr ⟨1, h.one, one_div _⟩,
    inv_ne_one.mpr z.property.2.2⟩

theorem swap_twice (z : Marked H n) : swap (swap z) = z := by
  have h0 := z.property.1.nonzero _ z.property.2.1
  apply Subtype.ext
  apply Prod.ext
  · simp only [swap, image_image, Function.comp_def, div_inv_eq_mul, div_mul_cancel₀ _ h0,
      image_id']
  · exact inv_inv _

/-- Reflection of a nonanchor entry. -/
def reflect (x : F) : F := if x = 1 then 1 else 1 - x

private theorem reflect_ne {x : F} (hx : x ≠ 0) (he : x ≠ 1) : reflect x ≠ 1 := by
  simp [reflect, he, hx]

private theorem reflect_twice {x : F} (hx : x ≠ 0) : reflect (reflect x) = x := by
  by_cases he : x = 1
  · simp [reflect, he]
  · rw [reflect, ite_eq_right (reflect_ne hx he), reflect, ite_eq_right he, sub_sub_cancel]

theorem Block.reflectBlock (h : Block H n D) (hs : Symmetry H) :
    Block H n (D.image reflect) := by
  refine ⟨?_, mem_image.mpr ⟨1, h.one, by simp [reflect]⟩, ?_, ?_⟩
  · refine (card_image_of_injOn ?_).trans h.card
    intro a ha b hb e
    exact (reflect_twice (h.nonzero a ha)).symm.trans
      ((congrArg reflect e).trans (reflect_twice (h.nonzero b hb)))
  · intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    by_cases he : x = 1
    · simp [reflect, he]
    · simpa [reflect, he] using (sub_ne_zero.mpr (Ne.symm he) : 1 - x ≠ 0)
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have hxy : x ≠ y := fun e => hab (by rw [e])
    by_cases ex : x = 1
    · subst x
      simpa [reflect, hxy.symm, one_div] using hs.inv _ (hs.refl _ (h.mem hy hxy.symm))
    by_cases ey : y = 1
    · subst y
      simpa [reflect, ex] using hs.refl _ (h.mem hx ex)
    simpa [reflect, ex, ey] using
      hs.edge _ (h.mem hx ex) _ (h.mem hy ey) (h.ratio _ hx _ hy hxy)

/-- Exchange the second and third anchors. -/
def flip (hs : Symmetry H) (z : Marked H n) : Marked H n :=
  ⟨(z.val.1.image reflect, reflect z.val.2), z.property.1.reflectBlock hs,
    mem_image_of_mem _ z.property.2.1,
    reflect_ne (z.property.1.nonzero _ z.property.2.1) z.property.2.2⟩

theorem flip_twice (hs : Symmetry H) (z : Marked H n) : flip hs (flip hs z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [flip, image_image]
    exact image_congr (g := id) (fun x hx => reflect_twice (z.property.1.nonzero x hx)) |>.trans
      image_id
  · exact reflect_twice (z.property.1.nonzero _ z.property.2.1)

/-- Exchange infinity and zero by taking reciprocals. -/
theorem Block.invert (h : Block H n D) : Block H n (D.image (·⁻¹)) := by
  refine ⟨(card_image_of_injective D inv_injective).trans h.card,
    mem_image.mpr ⟨1, h.one, inv_one⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact inv_ne_zero (h.nonzero x hx)
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    exact h.ratio y hy x hx (fun e => hab (by rw [e]))

/-- Inversion also transports a mark. -/
def invert (z : Marked H n) : Marked H n :=
  ⟨(z.val.1.image (·⁻¹), z.val.2⁻¹), z.property.1.invert,
    mem_image_of_mem _ z.property.2.1, inv_ne_one.mpr z.property.2.2⟩

theorem invert_twice (z : Marked H n) : invert (invert z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [invert, image_image, Function.comp_def, inv_inv, image_id']
  · exact inv_inv _

#print axioms Block.invert
#print axioms invert_twice
#print axioms Block.scale
#print axioms swap_twice
#print axioms Block.reflectBlock
#print axioms flip_twice

end ProximityGap.PaleyRatioReanchor
