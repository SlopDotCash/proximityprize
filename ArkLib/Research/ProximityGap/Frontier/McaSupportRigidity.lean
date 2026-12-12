/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Module

/-! # Rigidity of projected supports in the unique-decoding range

Injectivity of the syndrome on sums of two error spaces identifies parallel
segments in the original row space. A noncollinear family then leaves only
one scalar and a common error vector. See
`docs/research/proximity-gap/mca-apolar-reconstruction.md`.
-/

set_option autoImplicit false
namespace ProximityGap.McaSupportRigidity

variable {F V U ι : Type} [Field F] [AddCommGroup V] [Module F V]

private theorem switch_sub (a b c d : V) : a - b = c - d ↔ a - c = b - d := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [show a - c - (b - d) = a - b - (c - d) by module, h, sub_self]
  · intro h
    apply sub_eq_zero.mp
    rw [show a - b - (c - d) = a - c - (b - d) by module, h, sub_self]

/-- The difference vectors from the marked base point do not lie on a line. -/
def spreads (F : Type) [Field F] [Module F V] (x : ι → V) (o : ι) : Prop :=
  ∀ v : V, ∃ i, ∀ c : F, x i - x o ≠ c • v

/-- Preserving all segment directions in a noncollinear family forces a homothety
or a constant map, with a possible translation. -/
theorem parallel {x y : ι → V} {o : ι} (hx : spreads F x o)
    (h : ∀ i j, ∃ r : F, y i - y j = r • (x i - x j)) :
    ∃ r : F, ∀ j, y j - y o = r • (x j - x o) := by
  classical
  choose c hc using h
  let d := fun i => x i - x o
  have eq (i j : ι) (hi : d i ≠ 0) (hj : ∀ a : F, d j ≠ a • d i) : c i o = c j o := by
    have e : (c i o - c i j) • d i = (c j o - c i j) • d j := by
      rw [sub_smul, sub_smul, switch_sub]
      dsimp only [d]
      rw [← hc i o, ← hc j o, ← smul_sub, sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_right, hc i j]
    have he : c j o - c i j = 0 := by
      by_contra hn
      apply hj ((c j o - c i j)⁻¹ * (c i o - c i j))
      rw [mul_smul, e, inv_smul_smul₀ hn]
    rw [he, zero_smul] at e
    exact (sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hi)).trans
      (sub_eq_zero.mp he).symm
  obtain ⟨i,hi⟩ := hx 0
  have hz : d i ≠ 0 := by simpa [d] using hi 0
  refine ⟨c i o, fun j => ?_⟩
  rw [hc j o]
  change c j o • d j = c i o • d j
  by_cases hj : d j = 0
  · simp [hj]
  suffices c i o = c j o by rw [this]
  by_cases he : ∃ a : F, d j = a • d i
  · obtain ⟨a,ha⟩ := he
    obtain ⟨k,hk⟩ := hx (d i)
    refine (eq i k hz hk).trans (eq j k hj ?_).symm
    intro b hb
    apply hk (b * a)
    rw [mul_smul, ← ha]
    exact hb
  exact eq i j hz (fun a ha => he ⟨a,ha⟩)

variable [AddCommGroup U] [Module F U]

/-- If two vectors project into each of the same support spaces along `v`,
they differ by scaling, a multiple of `v`, and the image of a common lift.
The pairwise injectivity hypothesis follows from minimum distance above twice
the error budget. -/
theorem common_lift (π : V →ₗ[F] U) (R : ι → Submodule F V)
    (hin : ∀ i j, ∀ z ∈ R i ⊔ R j, π z = 0 → z = 0)
    {x y v : U} {a b : ι → F} (ha : Function.Injective a)
    {u w : ι → V} {o : ι} (hu : spreads F u o)
    (hs : ∀ i, u i ∈ R i) (ht : ∀ i, w i ∈ R i)
    (hx : ∀ i, π (u i) = x + a i • v) (hy : ∀ i, π (w i) = y + b i • v) :
    ∃ (r s : F) (t : V), (∀ i, t ∈ R i) ∧ y = r • x + s • v + π t := by
  have hp (i j : ι) : ∃ r : F, w i - w j = r • (u i - u j) := by
    by_cases h : i = j
    · exact ⟨0, by simp [h]⟩
    let r := (b i - b j) / (a i - a j)
    have he : r * (a i - a j) = b i - b j := div_mul_cancel₀ _
      (sub_ne_zero.mpr (ha.ne h))
    refine ⟨r, sub_eq_zero.mp (hin i j _ ?_ ?_)⟩
    · apply Submodule.sub_mem
      · exact Submodule.sub_mem _ (Submodule.mem_sup_left (ht i)) (Submodule.mem_sup_right (ht j))
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_left (hs i)) (Submodule.mem_sup_right (hs j)))
    · rw [map_sub, map_sub, map_smul, map_sub, hx, hx, hy, hy,
        add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
        smul_smul, he, sub_self]
  obtain ⟨r,hr⟩ := parallel hu hp
  refine ⟨r,r * a o - b o,w o - r • u o,fun i => ?_,?_⟩
  · have e : w o - r • u o = w i - r • u i := by
      rw [eq_comm, switch_sub, ← smul_sub, hr]
    rw [e]
    exact (R i).sub_mem (ht i) ((R i).smul_mem r (hs i))
  · rw [map_sub, map_smul, hx, hy]
    module

#print axioms parallel
#print axioms common_lift
end ProximityGap.McaSupportRigidity
