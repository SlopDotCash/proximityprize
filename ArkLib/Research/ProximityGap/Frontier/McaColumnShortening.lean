/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Shortening a space of polynomial rows at auxiliary points

Testing all the columns at one site costs only the dimension of the image.
A common polynomial factor can be removed unless some image has large rank.
The sites can be chosen away from every agreement site. -/

set_option autoImplicit false

open Polynomial Module

namespace ProximityGap.McaColumnShortening

variable {F ι : Type*} [Field F]
variable (V : Submodule F (ι → F[X])) [FiniteDimensional F V]

/-- Evaluate the coefficients of all columns at one point. -/
noncomputable def atPoint (x : F) : V →ₗ[F] (ι → F) :=
  LinearMap.pi fun i => (leval x).comp ((LinearMap.proj i).comp V.subtype)

/-- The full cost of the zero conditions is bounded by the sum of the
individual ranks. Each column of the resulting member has the same divisor. -/
theorem shorten {J : Type*} [Fintype J] (a : J → F) (ha : Function.Injective a)
    (hdim : ∑ j, finrank F (LinearMap.range (atPoint V (a j))) < finrank F V) :
    ∃ Q : V, Q ≠ 0 ∧ ∀ i, (∏ j, (X - C (a j))) ∣ Q.val i := by
  let test : V →ₗ[F] (∀ j, LinearMap.range (atPoint V (a j))) :=
    LinearMap.pi fun j => (atPoint V (a j)).rangeRestrict
  have h : LinearMap.ker test ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi_fintype]
    exact hdim
  obtain ⟨Q, hq, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨Q, hn, fun i => ?_⟩
  apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C ha)
  intro j
  apply dvd_iff_isRoot.mpr
  have eq : test Q = 0 := hq
  exact congrArg (fun f => (f j).val i) eq

/-- The alternative at a chosen target rank. -/
theorem shorten_or_rank {J : Type*} [Fintype J] (a : J → F) (ha : Function.Injective a)
    (r : ℕ) (hdim : Fintype.card J * r < finrank F V) :
    (∃ Q : V, Q ≠ 0 ∧ ∀ i, (∏ j, (X - C (a j))) ∣ Q.val i) ∨
    ∃ j, r < finrank F (LinearMap.range (atPoint V (a j))) := by
  by_cases h : ∃ j, r < finrank F (LinearMap.range (atPoint V (a j)))
  · exact Or.inr h
  left
  apply shorten V a ha
  apply lt_of_le_of_lt _ hdim
  calc
    _ ≤ ∑ _j : J, r := Finset.sum_le_sum fun j _ =>
      le_of_not_gt fun hj => h ⟨j, hj⟩
    _ = _ := by simp

end ProximityGap.McaColumnShortening
