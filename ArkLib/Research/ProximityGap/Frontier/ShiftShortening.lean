/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Shortening commutes with growth by shifts

For polynomial subspaces, take the shift to be multiplication by X,
the map E to be evaluation, and R to be interpolation in the part of U
that stays inside U under one shift. The ambient space can be infinite.
-/

namespace ProximityGap.ShiftShortening

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The span of U through its first t shifts. -/
def grow (T : V →ₗ[K] V) (U : Submodule K V) : ℕ → Submodule K V
  | 0 => U
  | t + 1 => U ⊔ (grow T U t).map T

theorem le_grow (T : V →ₗ[K] V) (U : Submodule K V) (t : ℕ) :
    U ≤ grow T U t := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_sup_left

theorem grow_mono (T : V →ₗ[K] V) {U U' : Submodule K V}
    (h : U ≤ U') (t : ℕ) : grow T U t ≤ grow T U' t := by
  induction t with
  | zero => exact h
  | succ t ih => exact sup_le_sup h (Submodule.map_mono ih)

variable (T : V →ₗ[K] V) (U : Submodule K V) (E : V →ₗ[K] W) (R : W →ₗ[K] V)
  (stable : ∀ x, E x = 0 → E (T x) = 0)
  (right : ∀ w, E (R w) = w) (inside : ∀ w, R w ∈ U) (shift : ∀ w, T (R w) ∈ U)

include stable right inside shift in
/-- Subtracting the interpolant after any number of shifts leaves a sum of
shifts of vectors already in the kernel. -/
theorem subtract_lift (t : ℕ) {x : V} (hx : x ∈ grow T U t) :
    x - R (E x) ∈ grow T (U ⊓ LinearMap.ker E) t := by
  induction t generalizing x with
  | zero =>
    exact ⟨U.sub_mem hx (inside _), LinearMap.mem_ker.mpr (by rw [map_sub, right, sub_self])⟩
  | succ t ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hv
    have eq : E (T z) = E (T (R (E z))) := by
      have he := stable (z - R (E z)) (by rw [map_sub, right, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero] at he
    refine Submodule.mem_sup.mpr ⟨u + T (R (E z)) - R (E (u + T z)), ?_,
      T (z - R (E z)), Submodule.mem_map.mpr ⟨_, ih hz, rfl⟩, ?_⟩
    · refine ⟨U.sub_mem (U.add_mem hu (shift _)) (inside _), LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub, right, map_add, map_add, eq, sub_self]
    · rw [map_sub]
      abel

include stable right inside shift in
/-- Cutting before or after taking the shift span gives the same subspace. -/
theorem grow_cut (t : ℕ) :
    grow T (U ⊓ LinearMap.ker E) t = grow T U t ⊓ LinearMap.ker E := by
  refine le_antisymm (le_inf (grow_mono T inf_le_left t) ?_) ?_
  · induction t with
    | zero => exact inf_le_right
    | succ t ih =>
      refine sup_le inf_le_right ?_
      rintro _ ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (stable x (LinearMap.mem_ker.mp (ih hx)))
  · intro x hx
    have h := subtract_lift T U E R stable right inside shift t hx.1
    rwa [LinearMap.mem_ker.mp hx.2, map_zero, sub_zero] at h

include stable right inside shift in
/-- All degree bounds lose precisely the dimension of the evaluation space. -/
theorem grow_finrank (t : ℕ) [Module.Finite K (grow T U t)] [Module.Finite K W] :
    Module.finrank K (grow T (U ⊓ LinearMap.ker E) t) + Module.finrank K W =
      Module.finrank K (grow T U t) := by
  let e : grow T U t ≃ₗ[K] (grow T (U ⊓ LinearMap.ker E) t) × W :=
    { toFun := fun x => (⟨x.val - R (E x.val),
        subtract_lift T U E R stable right inside shift t x.property⟩, E x.val)
      invFun := fun y => ⟨y.1.val + R y.2, (grow T U t).add_mem
        (grow_mono T inf_le_left t y.1.property) (le_grow T U t (inside _))⟩
      left_inv := by intro x; exact Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨⟨x, hx⟩, w⟩
        rw [grow_cut T U E R stable right inside shift] at hx
        have eq : E (x + R w) = w := by
          rw [map_add, LinearMap.mem_ker.mp hx.2, right, zero_add]
        exact Prod.ext (Subtype.ext (show x + R w - R (E (x + R w)) = x by
          rw [eq, add_sub_cancel_right])) eq
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change x.val + y.val - R (E (x.val + y.val)) = x.val - R (E x.val) + (y.val - R (E y.val))
          rw [map_add, map_add]
          abel
        · exact map_add E _ _
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          change c • x.val - R (E (c • x.val)) = c • (x.val - R (E x.val))
          rw [map_smul, map_smul, smul_sub]
        · exact map_smul E _ _ }
  let : Module.Finite K ((grow T (U ⊓ LinearMap.ker E) t) × W) :=
    Module.Finite.equiv e
  let : Module.Finite K (grow T (U ⊓ LinearMap.ker E) t) :=
    Module.Finite.of_surjective (LinearMap.fst K _ W) (fun x => ⟨(x, 0), rfl⟩)
  rw [e.finrank_eq, Module.finrank_prod]

#print axioms grow_cut
#print axioms grow_finrank

end ProximityGap.ShiftShortening
