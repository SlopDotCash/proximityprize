/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The quadratic discriminant in a principal-series eigenvalue

The discriminant of an ordered pair with product t and complementary
product u is (1+t-u)^2-4t. Orthogonality kills the two one-sided
quadratic weights. The remaining double sum splits into two Jacobi sums.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyPairJacobi

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

def disc (t u : F) : F := (1+t-u)^2 - 4*t

omit [IsDomain R] in
/-- Invertible sum and difference substitution. -/
theorem rotate (h : (2:F) ≠ 0) (f : F → F → R) :
    (∑ x : F, ∑ y : F, f (x+y) (x-y)) = ∑ x : F, ∑ y : F, f x y := by
  let e : (F × F) ≃ F × F :=
    { toFun := fun z => (z.1+z.2,z.1-z.2)
      invFun := fun z => ((z.1+z.2)/2,(z.1-z.2)/2)
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  have he := e.sum_comp (fun z => f z.1 z.2)
  simp only [Fintype.sum_prod_type] at he
  exact he

def Fibres (χ : MulChar F R) : Prop :=
  ∀ f : F → R, ∑ t : F, (1+χ t)*f t = ∑ x : F, f (x^2)

omit [IsDomain R] in
theorem factor (h : (2:F) ≠ 0) (ν : MulChar F R) (f : F → F) :
    (∑ x : F, ∑ y : F, ν (f (x+y)*f (x-y))) = (∑ x : F, ν (f x))^2 := by
  rw [rotate h (fun s t => ν (f s*f t)),pow_two,sum_mul]
  simp only [mul_sum,map_mul]

omit [IsDomain R] in
theorem shift (ν : MulChar F R) (t : F) :
    ∑ u : F, ν (disc t u) = ∑ x : F, ν (x^2-4*t) :=
  Fintype.sum_equiv (Equiv.subLeft (1+t)) _ _ fun _ => rfl

theorem bare (h : (2:F) ≠ 0) {ν : MulChar F R} (hn : ν ≠ 1) :
    ∑ t : F, ∑ u : F, ν (disc t u) = 0 := by
  simp_rw [shift]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  have h4 : (4:F) ≠ 0 := by
    rw [show (4:F) = 2*2 by ring]
    exact mul_ne_zero h h
  exact (Fintype.sum_equiv ((Equiv.mulLeft₀ (4:F) h4).trans (Equiv.subLeft (x^2)))
    (fun t => ν (x^2-4*t)) (fun z => ν z) (fun _ => rfl)).trans
    (MulChar.sum_eq_zero_of_ne_one hn)

theorem one_side (h : (2:F) ≠ 0) {χ ν : MulChar F R} (hf : Fibres χ) (hn : ν ≠ 1) :
    ∑ t : F, ∑ u : F, χ t*ν (disc t u) = 0 := by
  have aux := hf (fun t => ∑ u : F, ν (disc t u))
  simp only [add_mul,one_mul,sum_add_distrib,bare h hn] at aux
  rw [zero_add] at aux
  simp_rw [← mul_sum]
  rw [aux]
  simp_rw [shift]
  rw [sum_comm]
  calc
    _ = ∑ x : F, ∑ y : F, ν ((x+y)*(x-y)) := by
      refine sum_congr rfl fun x _ => ?_
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (2:F) h) _ _ fun y => ?_
      change ν (x^2-4*y^2) = ν ((x+2*y)*(x-2*y))
      congr 1
      ring
    _ = 0 := by
      rw [factor h ν (fun x => x),MulChar.sum_eq_zero_of_ne_one hn]
      simp

theorem jacobi_square (h : (2:F) ≠ 0) {χ ν : MulChar F R}
    (hf : Fibres χ) (hn : ν ≠ 1) :
    (∑ t : F, ∑ u : F, χ t*(χ u*ν (disc t u))) = jacobiSum χ ν ^ 2 := by
  have other : ∑ t : F, ∑ u : F, χ u*ν (disc t u) = 0 := by
    rw [sum_comm]
    convert one_side h hf hn using 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
    rw [show disc t u = disc u t by unfold disc; ring]
  have twice : (∑ t : F, ∑ u : F, (1+χ t)*((1+χ u)*ν (disc t u))) =
      ∑ x : F, ∑ y : F, ν (disc (x^2) (y^2)) := by
    have h1 (t : F) := hf (fun u => ν (disc t u))
    simp_rw [← mul_sum,h1]
    exact hf (fun t => ∑ y : F, ν (disc t (y^2)))
  have expand (a b c : R) : (1+a)*((1+b)*c) = c+a*c+b*c+a*(b*c) := by ring
  simp only [expand,sum_add_distrib,bare h hn,one_side h hf hn,other,zero_add] at twice
  rw [twice]
  have hj : (∑ x : F, ν (1-x^2)) = jacobiSum χ ν := by
    have ha := hf (fun t => ν (1-t))
    rw [← ha]
    simp only [add_mul,one_mul,sum_add_distrib,jacobiSum]
    have he : (∑ t : F, ν (1-t)) = 0 :=
      (Fintype.sum_equiv (Equiv.subLeft (1:F)) _ (fun z => ν z)
        (fun _ => rfl)).trans (MulChar.sum_eq_zero_of_ne_one hn)
    rw [he,zero_add]
  rw [← hj,← factor h ν (fun x => 1-x^2)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show disc (x^2) (y^2) = (1-(x+y)^2)*(1-(x-y)^2) by unfold disc; ring]

#print axioms jacobi_square
end ProximityGap.PaleyPairJacobi
