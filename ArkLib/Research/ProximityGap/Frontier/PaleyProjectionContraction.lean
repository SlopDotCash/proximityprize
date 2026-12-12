/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Group.Hom.Basic

/-!
# Contractions in projection moments

The square-zero map d acts on the direct sum of the graded pieces.
A finite composition of homotopies of the identity preserves a
nonzero cohomology class. A local erasure test kills a spanning word.
-/

namespace ProximityGap.PaleyProjectionContraction

section Homotopy

variable {V : Type*} [AddCommGroup V] (d : V →+ V)

/-- The map 1 + d h + h d for a local erasure h. -/
def change (h : V →+ V) (x : V) : V := x + d (h x) + h (d x)

/-- Even after a list of changes the representative differs by a boundary. -/
theorem boundary (dd : ∀ v, d (d v) = 0) (hs : List (V →+ V)) (x : V)
    (hx : d x = 0) :
    ∃ y, hs.foldl (fun v h => change d h v) x = x + d y := by
  induction hs generalizing x with
  | nil => exact ⟨0, by simp⟩
  | cons h hs ih =>
    have he : change d h x = x + d (h x) := by simp [change, hx]
    have hc : d (change d h x) = 0 := by rw [he, map_add, hx, dd, add_zero]
    obtain ⟨y, hy⟩ := ih (change d h x) hc
    exact ⟨h x + y, by rw [List.foldl_cons, hy, he, map_add, add_assoc]⟩

/-- An obstruction to exactness survives the entire composition. -/
theorem survives (dd : ∀ v, d (d v) = 0) (hs : List (V →+ V)) (x : V)
    (hx : d x = 0) (hn : ∀ y, x ≠ d y) :
    hs.foldl (fun v h => change d h v) x ≠ 0 := by
  obtain ⟨y, hy⟩ := boundary d dd hs x hx
  rw [hy]
  intro h
  apply hn (-y)
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left h

/-- At an independent letter, erasing after multiplication recovers
the old word. The coefficient group is killed by two. -/
theorem kills (two : ∀ v : V, v + v = 0) (h : V →+ V) (x : V)
    (hx : h x = 0) (hr : h (d x) = x) : change d h x = 0 := by
  rw [change, hx, map_zero, add_zero, hr, two]

end Homotopy

/-- In top degree each exposing step adds at most D - 1 fresh indices.
This arithmetic comparison absorbs the exceptional term in the moment. -/
theorem covering (D r a : ℕ) (hd : 3 ≤ D) (ha : 1 ≤ a)
    (h : 2*r ≤ D + a*(D-1)) : r-1 ≤ a*(D-2) := by
  have h1 : D - 1 + 1 = D := by omega
  have h2 : D - 2 + 2 = D := by omega
  have he := congrArg (fun n => a*n) h1
  have hf := congrArg (fun n => a*n) h2
  rw [Nat.mul_add, Nat.mul_one] at he
  rw [Nat.mul_add] at hf
  by_cases hD : D = 3
  · subst D
    omega
  by_cases hA : a = 1
  · subst a
    omega
  have hprod : 2*(D-3) ≤ a*(D-3) := Nat.mul_le_mul_right _ (by omega)
  have hg := congrArg (fun n => a*n) (show D-3+3 = D by omega)
  rw [Nat.mul_add] at hg
  omega

#print axioms boundary
#print axioms survives
#print axioms kills
#print axioms covering

end ProximityGap.PaleyProjectionContraction
