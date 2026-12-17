/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Counting the enclosing triangular arrays for section boundaries -/
set_option autoImplicit false
namespace ProximityGap.SectionHilbert
open Finset

abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- Indices satisfy x+y ≤ n and k+c*x+y < S. -/
def pyramid (n S c : ℕ) : Finset Triple :=
  (range (n+1)).sigma fun x =>
    (range (n-x+1)).sigma fun y => range (S-c*x-y)

theorem mem_pyramid (n S c x y k : ℕ) :
    (⟨x,y,k⟩ : Triple) ∈ pyramid n S c ↔ x+y ≤ n ∧ k+c*x+y < S := by
  simp only [pyramid, mem_sigma, mem_range]
  omega

private theorem row (n S : ℕ) (h : n ≤ S) :
    2 * (∑ y ∈ range (n+1), (S-y)) + n*(n+1) = 2*S*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (by omega)
    rw [sum_range_succ]
    have he : S - (n+1) + (n+1) = S := Nat.sub_add_cancel h
    linarith only [prev,he]

private theorem recurrence (n S c : ℕ) :
    (pyramid (n+1) S c).card =
      (∑ y ∈ range (n+1+1), (S-y)) + (pyramid n (S-c) c).card := by
  simp only [pyramid, card_sigma, card_range]
  rw [sum_range_succ', Nat.sub_zero, Nat.mul_zero, Nat.sub_zero, add_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Nat.add_sub_add_right, Nat.mul_succ, Nat.add_comm (c*x), ← Nat.sub_sub]

theorem pyramid_count (n S c : ℕ) (hc : 1 ≤ c) (hs : c*n ≤ S) :
    6 * (pyramid n S c).card + (c+1)*n*(n+1)*(n+2) = 3*S*(n+1)*(n+2) := by
  induction n generalizing S with
  | zero =>
    simp [pyramid, card_sigma]
    ring
  | succ n ih =>
    rw [Nat.mul_succ] at hs
    have prev := ih (S-c) (by omega)
    have le := Nat.mul_le_mul_right n hc
    rw [Nat.one_mul] at le
    have first := row (n+1) S (by omega)
    have he : (S-c)*(n+1)*(n+2) + c*(n+1)*(n+2) = S*(n+1)*(n+2) := by
      rw [← add_mul, ← add_mul, Nat.sub_add_cancel (by omega : c ≤ S)]
    rw [recurrence]
    linarith only [prev,first,he]

#print axioms pyramid_count
end ProximityGap.SectionHilbert
