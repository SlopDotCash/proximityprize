/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Prod

/-! # Graph of one cost-one fraction

For the quadratic separant ladder the graph uses t=C₂R/S.
Multiplication by S raises the filtration by one and multiplication
by C₂R by two. Taking the overlap at each step gives an exact
two-term bound without a Hilbert polynomial or a generic deformation.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open Module

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The span of the terms t^i F_{n-i} for i ≤ n. -/
def graph (F : ℕ → Submodule K A) (t : A) : ℕ → Submodule K A
  | 0 => F 0
  | n+1 => F (n+1) ⊔ (graph F t n).map (LinearMap.mulLeft K t)

theorem graph_base (F : ℕ → Submodule K A) (t : A) (n : ℕ) : F n ≤ graph F t n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [graph]; exact le_sup_left

theorem graph_mono (F : ℕ → Submodule K A) (t : A) (hm : Monotone F) :
    Monotone (graph F t) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (hm (Nat.le_succ 0)).trans (graph_base _ _ _)
  | succ n ih =>
    exact sup_le_sup (hm (Nat.le_succ (n+1)))
      (Submodule.map_mono (f := LinearMap.mulLeft K t) ih)

theorem graph_finite (F : ℕ → Submodule K A) (t : A)
    (hf : ∀ n, FiniteDimensional K (F n)) (n : ℕ) :
    FiniteDimensional K (graph F t n) := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    have := hf (n+1)
    rw [graph]
    infer_instance

private theorem addRank (U V : Submodule K A)
    [FiniteDimensional K U] [FiniteDimensional K V] (t : A) :
    finrank K ↥(U ⊔ V.map (LinearMap.mulLeft K t)) +
      finrank K (LinearMap.ker (U.subtype.coprod ((LinearMap.mulLeft K t).domRestrict V))) =
      finrank K U + finrank K V := by
  have h := (U.subtype.coprod ((LinearMap.mulLeft K t).domRestrict V)).finrank_range_add_finrank_ker
  rw [LinearMap.range_coprod, Submodule.range_subtype, LinearMap.range_domRestrict,
    Module.finrank_prod] at h
  exact h

/-- The overlap between terms with a fraction and terms without one
contains t*S*F_n at level n+2. -/
theorem fractionBound (F : ℕ → Submodule K A) (t S : A)
    (hf : ∀ n, FiniteDimensional K (F n)) (hs : Function.Injective (fun a : A => S*a))
    (den : ∀ n a, a ∈ F n → S*a ∈ F (n+1))
    (num : ∀ n a, a ∈ F n → (t*S)*a ∈ F (n+2)) (n : ℕ) :
    finrank K (graph F t (n+1)) ≤ finrank K (F (n+1)) + finrank K (F n) := by
  induction n with
  | zero =>
    have h1 := hf 1
    have h0 := hf 0
    have h := addRank (F 1) (F 0) t
    rw [graph,graph]
    exact (Nat.le_add_right _ _).trans h.le
  | succ n ih =>
    let U := F (n+2)
    let V := graph F t (n+1)
    let f := U.subtype.coprod ((LinearMap.mulLeft K t).domRestrict V)
    let b : F n →ₗ[K] V := ((LinearMap.mulLeft K S).domRestrict (F n)).codRestrict V
      (fun a => graph_base F t _ (den n a.val a.property))
    let a : F n →ₗ[K] U := ((LinearMap.mulLeft K (t*S)).domRestrict (F n)).codRestrict U
      (fun a => num n a.val a.property)
    let m : F n →ₗ[K] LinearMap.ker f := ((-a).prod b).codRestrict _ (by
      intro v
      change -((t*S)*v.val) + t*(S*v.val) = 0
      rw [mul_assoc,neg_add_cancel])
    have inj : Function.Injective m := by
      intro i j he
      apply Subtype.ext
      apply hs
      exact congrArg (fun v : LinearMap.ker f => v.val.2.val) he
    have hU : FiniteDimensional K U := hf _
    have hV : FiniteDimensional K V := graph_finite F t hf _
    have low : finrank K (F n) ≤ finrank K (LinearMap.ker f) :=
      LinearMap.finrank_le_finrank_of_injective inj
    have st : finrank K (graph F t (n+2)) + finrank K (LinearMap.ker f) =
        finrank K (F (n+2)) + finrank K (graph F t (n+1)) := addRank U V t
    change finrank K (graph F t (n+2)) ≤ finrank K (F (n+2)) + finrank K (F (n+1))
    omega

#print axioms fractionBound
end ProximityGap.SectionHilbert
