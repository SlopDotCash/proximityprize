/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering a dyadic quotient from projective evaluation directions

The square of a half-rate subspace is detected by one evaluation
per direction. We also bound the number of points in nontrivial
fibers of a linear series and give the numerical step that forces
a quotient with only group components.
-/

set_option autoImplicit false
namespace ProximityGap.McaEvaluationDirections
open Finset Polynomial

/-- No direction is needed for zero columns. They may use any
representative with multiplier zero. -/
theorem square {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (grid : I → K) (inj : Function.Injective grid)
    (W : Submodule K K[X]) (k : ℕ) (half : 2 * k ≤ Fintype.card I)
    (degree : ∀ f ∈ W, natDegree f < k) (rep : J → K)
    (index : I → J) (weight : I → K)
    (directions : ∀ f ∈ W, ∀ i, eval (grid i) f = weight i * eval (rep (index i)) f) :
    Module.finrank K ↥(W * W) ≤ Fintype.card J := by
  let sample : (W * W : Submodule K K[X]) →ₗ[K] (J → K) :=
    { toFun := fun p j => eval (rep j) p.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [eval_smul] }
  have main : ∀ p ∈ W * W, p.natDegree < Fintype.card I ∧
      ∀ i, eval (grid i) p = weight i ^ 2 * eval (rep (index i)) p := by
    intro p hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro f hf g hg
      constructor
      · refine lt_of_le_of_lt natDegree_mul_le ?_
        have h₁ := degree f hf
        have h₂ := degree g hg
        omega
      · intro i
        rw [eval_mul, directions f hf, directions g hg, eval_mul]
        ring
    · intro f g hf hg
      refine ⟨lt_of_le_of_lt (natDegree_add_le ..) (max_lt hf.1 hg.1), ?_⟩
      intro i
      rw [eval_add, hf.2, hg.2, eval_add, mul_add]
  have vanish (p : ↥(W * W)) (hp : sample p = 0) : p = 0 := by
    obtain ⟨hd, hw⟩ := main _ p.property
    apply Subtype.ext
    change p.val = 0
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p.val inj _ hd
    intro i
    have he : eval (rep (index i)) p.val = 0 := congrFun hp (index i)
    rw [hw, he, mul_zero]
  have hi : Function.Injective sample := by
    intro a b h
    apply sub_eq_zero.mp
    exact vanish _ (by rw [map_sub, h, sub_self])
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The t largest fibers fit into one hyperplane section. If that
section has degree below 2t, all the excess above one is on it. -/
theorem branches {I : Type*} (s : Finset I) (w : I → ℕ) (t h : ℕ)
    (large : t ≤ s.card) (short : h < 2 * t)
    (sectionBound : ∀ u ⊆ s, u.card = t → ∑ i ∈ u, w i ≤ h) :
    (∑ i ∈ s, w i) + t ≤ s.card + h := by
  classical
  let b := s.filter (fun i => 2 ≤ w i)
  have small : b.card ≤ t := by
    by_contra! ht
    obtain ⟨u, hu, hcard⟩ := exists_subset_card_eq ht.le
    have h₂ : ∑ _i ∈ u, 2 ≤ ∑ i ∈ u, w i :=
      sum_le_sum fun i hi => (mem_filter.mp (hu hi)).2
    have h₃ := sectionBound u (hu.trans (filter_subset _ _)) hcard
    simp only [sum_const, smul_eq_mul, hcard] at h₂
    omega
  obtain ⟨u, hu, us, hc⟩ := exists_subsuperset_card_eq (filter_subset _ _) small large
  have rest : ∑ i ∈ s \ u, w i ≤ ∑ _i ∈ s \ u, 1 := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hi
    by_contra! h
    exact hn (hu (mem_filter.mpr ⟨hs, h⟩))
  have hsum := sum_sdiff us (f := w)
  have bound := sectionBound u us hc
  simp only [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset us] at rest
  omega

/-- With t equal to dimension minus one, the recovered degree d
lies in an interval of ratio less than two. The excess E exceeds
the independent-component bound from the grid correspondence. -/
theorem force {k t c h d b a e : ℕ}
    (rank : 65 ≤ t) (few : c + 1 ≤ 3 * t) (height : t ≤ h)
    (pullback : h * d < k) (active : k + 1 + h * d ≤ a)
    (values : b + t ≤ c + h)
    (capacity : a ≤ b * d) (excess : 2 * a ≤ e + b * d) :
    k + t * d < c * d ∧ t * d < k ∧ 4 * k + 70 * d < 5 * e := by
  have h₁ := Nat.mul_le_mul_right d values
  have h₂ := Nat.mul_le_mul_right d rank
  have h₃ := Nat.mul_le_mul_right d height
  have h₄ := Nat.mul_le_mul_right d few
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at h₁ h₂ h₃ h₄
  omega

/-- Every candidate degree is strictly more than half any other
candidate degree. Distinct powers of two cannot both fit. -/
theorem narrow {k t c a b : ℕ}
    (few : c + 1 ≤ 3 * t) (lo : k + t * a < c * a)
    (hi : t * b < k) : b < 2 * a := by
  by_contra! h
  have h₁ := Nat.mul_le_mul_right a few
  have h₂ := Nat.mul_le_mul_left t h
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h₁
  rw [Nat.mul_left_comm] at h₂
  omega

/-- Five choices, each made outside the span of the previous ones
and one forbidden functional, give enough zeros to cover the holes. -/
theorem cover {m u a : ℕ} (large : 4 ≤ m) (holes : u ≤ 2 * m + 1)
    (greedy : 5 * (128 * m + 1) ≤ 256 * a + 5 * u) :
    u ≤ a ∧ 2 * (128 * m - a) ≤ 256 * m - a - u := by
  omega

/-- After five independent restrictions in dimension 91, the
directions still determine the same dyadic degree. -/
theorem punctured {m u h d b a e : ℕ} (holes : u ≤ 2 * m + 1)
    (height : 85 ≤ h) (pullback : h * d < 128 * m)
    (active : 128 * m + 1 + h * d ≤ a + u)
    (values : b + 85 ≤ 251 + h)
    (capacity : a ≤ b * d) (excess : 2 * a ≤ e + b * d) :
    m < 2 * d ∧ d < 2 * m ∧ 512 * m + 70 * d < 5 * e := by
  have h₁ := Nat.mul_le_mul_right d values
  have h₂ := Nat.mul_le_mul_right d height
  simp only [Nat.add_mul, Nat.mul_assoc] at h₁ h₂
  omega

/-- An intersection of dimension at least 81 cannot have ratio
field of index two or more in either of the two quotients. -/
theorem sameIndex {m d j : ℕ} (pullback : 80 * d < 128 * m)
    (factor : d = m * j) (pos : 0 < d) : j = 1 := by
  by_cases h : 2 ≤ j
  · have := Nat.mul_le_mul_left m h
    omega
  · have hn : j ≠ 0 := by
      intro he
      simp [he] at factor
      omega
    omega

end ProximityGap.McaEvaluationDirections

#print axioms ProximityGap.McaEvaluationDirections.square
#print axioms ProximityGap.McaEvaluationDirections.branches
#print axioms ProximityGap.McaEvaluationDirections.force
#print axioms ProximityGap.McaEvaluationDirections.narrow
#print axioms ProximityGap.McaEvaluationDirections.cover
#print axioms ProximityGap.McaEvaluationDirections.punctured
#print axioms ProximityGap.McaEvaluationDirections.sameIndex
