/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An injective collinear encoding for the six-site estimate

After moving the anchors to infinity and zero, normalize the first
row to one. Let r be the reciprocal of the second row and s,t the
column coordinates. Use a,b for the two reciprocal scaling variables.
This proves the algebraic step common to the two orderings of sites.
-/
set_option autoImplicit false
namespace ProximityGap.PaleyScaledTriples

variable {F : Type*} [Field F]

structure Frame (F : Type*) where
  a : F
  b : F
  r : F
  s : F
  t : F

def valid (x : Frame F) : Prop :=
  x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.r ≠ 0 ∧ x.s ≠ 0 ∧ x.t ≠ 0 ∧ x.s ≠ x.t

structure Triple (F : Type*) where
  a : F
  b : F
  c : F
  d : F
  e : F
  f : F

def encode (x : Frame F) : Triple F :=
  ⟨x.a, x.b, x.a * (1-x.s), x.b * (1-x.r*x.s), x.a * (1-x.t), x.b * (1-x.r*x.t)⟩

def recover (z : Triple F) : Frame F :=
  ⟨z.a, z.b, (1-z.d/z.b)/(1-z.c/z.a), 1-z.c/z.a, 1-z.e/z.a⟩

theorem left_inverse {x : Frame F} (h : valid x) : recover (encode x) = x := by
  obtain ⟨ha,hb,_,hs,_,_⟩ := h
  unfold recover encode
  dsimp
  rw [mul_div_cancel_left₀ _ hb,mul_div_cancel_left₀ _ ha,mul_div_cancel_left₀ _ ha,
      sub_sub_cancel,sub_sub_cancel,sub_sub_cancel,mul_div_cancel_right₀ _ hs]

theorem injective {x y : Frame F} (hx : valid x) (hy : valid y)
    (he : encode x = encode y) : x = y := by
  exact (left_inverse hx).symm.trans ((congrArg recover he).trans (left_inverse hy))

def collinear (z : Triple F) : Prop :=
  (z.c-z.a)*(z.f-z.b) = (z.e-z.a)*(z.d-z.b)

theorem line (x : Frame F) : collinear (encode x) := by
  unfold collinear encode
  dsimp
  ring

def separated (z : Triple F) : Prop :=
  z.a ≠ z.c ∧ z.a ≠ z.e ∧ z.c ≠ z.e ∧ z.b ≠ z.d ∧ z.b ≠ z.f ∧ z.d ≠ z.f

theorem distinct {x : Frame F} (h : valid x) : separated (encode x) := by
  obtain ⟨ha,hb,hr,hs,ht,hst⟩ := h
  have hne (a u : F) (h : a ≠ 0) (hu : u ≠ 0) : a ≠ a * (1-u) := by
    intro e
    have h' := mul_left_cancel₀ h ((mul_one a).trans e)
    exact hu (sub_eq_self.mp h'.symm)
  have hp (a u v : F) (h : a ≠ 0) (hu : u ≠ v) :
      a * (1-u) ≠ a * (1-v) :=
    fun e => hu (sub_right_inj.mp (mul_left_cancel₀ h e))
  exact ⟨hne _ _ ha hs,hne _ _ ha ht,hp _ _ _ ha hst,
    hne _ _ hb (mul_ne_zero hr hs),hne _ _ hb (mul_ne_zero hr ht),
    hp _ _ _ hb (fun he => hst (mul_left_cancel₀ hr he))⟩

#print axioms left_inverse
#print axioms injective
#print axioms line
#print axioms distinct
end ProximityGap.PaleyScaledTriples
