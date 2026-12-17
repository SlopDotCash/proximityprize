/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The exceptional fibre of the quadratic pencil

The change of variables Y = (Xx-t)/(x-X) misses the point -x.
When x²=t the whole map degenerates, but the same correction still
holds after summation. This gives an elementary reduction of a square
of a cubic character sum.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleySquarePencil
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F

def invert (F : Type*) [Field F] : F ≃ F :=
  ⟨fun x => x⁻¹, fun x => x⁻¹, inv_inv, inv_inv⟩

theorem fibre (ho : ringChar F ≠ 2) (f : F → ℤ) :
    (∑ x : F, f (x^2)) = ∑ t : F, (1+χ t)*f t := by
  rw [← sum_fiberwise univ (fun x : F => x^2) (fun x => f (x^2))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
  have h := quadraticChar_card_sqrts ho t
  have he : {x : F | x^2 = t}.toFinset = univ.filter (fun x : F => x^2 = t) := by
    ext x
    simp
  rw [he] at h
  rw [h,add_comm (χ t)]

theorem quadratic (ho : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    (∑ x : F, χ ((x-a)*(x-b))) = -1 := by
  let e := (Equiv.subRight a).trans ((invert F).trans
    ((Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr hab)).trans (Equiv.addLeft (1:F))))
  have step (x : F) : χ ((x-a)*(x-b)) = χ (e x) - if x = a then 1 else 0 := by
    change _ = χ (1+(a-b)*(x-a)⁻¹) - _
    by_cases hx : x = a
    · simp [hx]
    have hn := sub_ne_zero.mpr hx
    rw [ite_eq_right hx,sub_zero,show (x-a)*(x-b) = (x-a)^2*(1+(a-b)*(x-a)⁻¹) by
      field_simp; ring,map_mul,quadraticChar_sq_one' hn,one_mul]
  simp_rw [step]
  rw [sum_sub_distrib,e.sum_comp,quadraticChar_sum_zero ho]
  simp

theorem square_sum (ho : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    (∑ x : F, χ (x^2-t)) = -1 := by
  have h := quadratic ho ht.symm
  simp only [sub_zero,map_mul] at h
  rw [fibre ho (fun z => χ (z-t))]
  simp only [add_mul,one_mul,sum_add_distrib,h]
  have hz : (∑ z : F, χ (z-t)) = 0 :=
    (Fintype.sum_equiv (Equiv.subRight t) _ (fun z => χ z)
      (fun _ => rfl)).trans (quadraticChar_sum_zero ho)
  rw [hz,zero_add]

def cubic (t x : F) := (x-1)*(x^2-t)

def pencil (t X x : F) :=
  (X^2-t)*((x-1)*(x-X)*((X-1)*x+X-t))

noncomputable def trace (t : F) : ℤ := ∑ x : F, χ (cubic t x)

set_option maxHeartbeats 800000 in
theorem line (ho : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) (x : F) :
    (∑ X : F, χ (pencil t X x)) + χ (1-x^2) = χ (cubic t x) * trace t := by
  by_cases hx : x^2 = t
  · have step (X : F) : χ (pencil t X x) = χ (X^2-t) * χ (1-t) := by
      by_cases hX : x = X
      · subst X
        simp [pencil,hx]
      rw [show pencil t X x = ((X^2-t)*(1-t))*(x-X)^2 by unfold pencil; rw [← hx]; ring,
        map_mul,quadraticChar_sq_one' (sub_ne_zero.mpr hX),mul_one,map_mul]
    simp_rw [step]
    rw [← sum_mul,square_sum ho ht,hx]
    simp [cubic,hx]
  have hn := sub_ne_zero.mpr hx
  let e := (Equiv.subLeft x).trans ((invert F).trans
    ((Equiv.mulLeft₀ (x^2-t) hn).trans (Equiv.subRight x)))
  have step (X : F) : χ (pencil t X x) + (if X = x then χ (1-x^2) else 0) =
      χ (cubic t x) * χ (cubic t (e X)) := by
    change _ = _ * χ (cubic t ((x^2-t)*(x-X)⁻¹-x))
    rw [← map_mul]
    by_cases hX : X = x
    · subst X
      have hp : cubic t x * cubic t (-x) = (x^2-t)^2*(1-x^2) := by unfold cubic; ring
      simp only [sub_self,inv_zero,mul_zero,zero_sub,hp,map_mul,quadraticChar_sq_one' hn,
        one_mul,ite_true]
      simp [pencil]
    have he := sub_ne_zero.mpr (Ne.symm hX)
    rw [ite_eq_right hX,add_zero]
    have hw : (x^2-t)/(x-X)^2 ≠ 0 := div_ne_zero hn (pow_ne_zero _ he)
    rw [show cubic t x * cubic t ((x^2-t)*(x-X)⁻¹-x) =
        ((x^2-t)/(x-X)^2)^2*pencil t X x by
      unfold cubic pencil
      field_simp
      ring, map_mul,quadraticChar_sq_one' hw,one_mul]
  have hs := sum_congr (s₁ := (univ : Finset F)) rfl (fun X _ => step X)
  rw [sum_add_distrib,← mul_sum,e.sum_comp (fun z => χ (cubic t z))] at hs
  simpa only [sum_ite_eq',mem_univ,ite_true,trace] using hs

theorem square (ho : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) :
    (trace t)^2 = (∑ X : F, ∑ x : F, χ (pencil t X x)) - χ (-1) := by
  have hs := sum_congr (s₁ := (univ : Finset F)) rfl (fun x _ => line ho ht x)
  rw [sum_add_distrib,← sum_mul,sum_comm] at hs
  have hc : (∑ x : F, χ (1-x^2)) = -χ (-1) := by
    simp_rw [show ∀ x : F, 1-x^2 = (-1)*(x^2-1) by intro x; ring, map_mul]
    rw [← mul_sum,square_sum ho one_ne_zero,mul_neg_one]
  rw [hc, ← sub_eq_add_neg] at hs
  rw [pow_two]
  exact hs.symm

#print axioms quadratic
#print axioms line
#print axioms square
end ProximityGap.PaleySquarePencil

/-! ## A quadratic finite-field Clausen identity by two summation orders

Invert the pencil parameter and complete a square. This makes its
multiplicity a quadratic-character weight with just one correction.
The two resulting sums give the constant and the Legendre convolution.
-/
set_option autoImplicit false
open Finset
noncomputable section
namespace ProximityGap.PaleySquarePencil
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F

def poly (s x : F) := x*(x-1)*(x-s)
def leg (s : F) : ℤ := ∑ x : F, χ (poly s x)
def convolution (t : F) : ℤ := ∑ u : F, χ (poly t u)*leg u

theorem plain (ho : ringChar F ≠ 2) : (∑ s : F, χ (1-s)*leg s) = 1 := by
  unfold leg
  simp_rw [mul_sum]
  rw [sum_comm]
  have step (x : F) : (∑ s : F, χ (1-s)*χ (poly s x)) = -χ (x*(x-1)) := by
    by_cases hx : x = 1
    · simp [hx,poly]
    calc
      _ = χ (x*(x-1)) * ∑ s : F, χ ((s-x)*(s-1)) := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [← map_mul, ← map_mul, show (1-s)*poly s x = x*(x-1)*((s-x)*(s-1)) by
          unfold poly; ring]
      _ = _ := by rw [quadratic ho hx,mul_neg_one]
  simp_rw [step]
  have h := quadratic ho (zero_ne_one : (0:F) ≠ 1)
  simp only [sub_zero] at h
  rw [sum_neg_distrib,h,neg_neg]

set_option maxHeartbeats 800000 in
theorem mixed (t : F) :
    (∑ s : F, χ ((1-s)*(1+(t-1)*s))*leg s) = convolution t + leg (0:F) := by
  let e := (invert F).trans (Equiv.subLeft (1:F))
  have step (s : F) : χ ((1-s)*(1+(t-1)*s))*leg s =
      χ (poly t (e s))*leg (e s) + if s = 0 then leg (0:F) else 0 := by
    change _ = χ (poly t (1-s⁻¹))*leg (1-s⁻¹) + _
    by_cases hs : s = 0
    · simp [hs,poly]
    rw [ite_eq_right hs,add_zero]
    unfold leg
    rw [mul_sum,mul_sum]
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ s⁻¹ (inv_ne_zero hs)).trans
      (Equiv.subLeft (1:F))) _ _ fun x => ?_
    change _ = χ (poly t (1-s⁻¹))*χ (poly (1-s⁻¹) (1-s⁻¹*x))
    rw [← map_mul,← map_mul]
    have hn : (s⁻¹)^3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
    rw [show poly t (1-s⁻¹)*poly (1-s⁻¹) (1-s⁻¹*x) =
        ((s⁻¹)^3)^2 * ((1-s)*(1+(t-1)*s)*poly s x) by
      unfold poly
      field_simp
      ring, map_mul χ (((s⁻¹)^3)^2) _,quadraticChar_sq_one' hn,one_mul]
  simp_rw [step]
  rw [sum_add_distrib,e.sum_comp (fun u => χ (poly t u)*leg u)]
  simp [convolution]

def parameter (t X : F) := (((t-1)*(X-1)⁻¹-1)^2-1)/(t-1)

theorem parameter_sum (ho : ringChar F ≠ 2) {t : F} (ht : t ≠ 1) (f : F → ℤ) :
    (∑ X : F, f (parameter t X)) = ∑ s : F, (1+χ (1+(t-1)*s))*f s := by
  have ht' := sub_ne_zero.mpr ht
  let e := (Equiv.subRight (1:F)).trans ((invert F).trans
    ((Equiv.mulLeft₀ (t-1) ht').trans (Equiv.subRight (1:F))))
  calc
    _ = ∑ z : F, f ((z^2-1)/(t-1)) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [fibre ho (fun x => f ((x-1)/(t-1)))]
      symm
      refine Fintype.sum_equiv ((Equiv.mulLeft₀ (t-1) ht').trans
        (Equiv.addLeft (1:F))) _ _ fun s => ?_
      change _ = (1+χ (1+(t-1)*s))*f ((1+(t-1)*s-1)/(t-1))
      rw [show (1+(t-1)*s-1)/(t-1) = s by field_simp; ring]

set_option maxHeartbeats 1200000 in
theorem column {t : F} (ht : t ≠ 1) (X : F) :
    (∑ x : F, χ (pencil t X x)) =
      χ (1-parameter t X)*leg (parameter t X) +
        if X = 1 then (Fintype.card F : ℤ)-1-leg (0:F) else 0 := by
  have ht' := sub_ne_zero.mpr ht.symm
  by_cases hx : X = 1
  · subst X
    have step (x : F) : χ (pencil t 1 x) = 1 - if x = 1 then 1 else 0 := by
      by_cases h : x = 1
      · simp [h,pencil]
      rw [show pencil t 1 x = ((1-t)*(x-1))^2 by unfold pencil; ring,
        quadraticChar_sq_one' (mul_ne_zero ht' (sub_ne_zero.mpr h)),ite_eq_right h,sub_zero]
    simp_rw [step]
    have he : parameter t 1 = 0 := by simp [parameter]
    rw [sum_sub_distrib,he]
    simp
  rw [ite_eq_right hx,add_zero]
  have hx' := sub_ne_zero.mpr hx
  have hp : parameter t X = (t+1-2*X)/(X-1)^2 := by
    unfold parameter
    have hn := sub_ne_zero.mpr ht
    field_simp
    ring
  rw [hp]
  let s := (t+1-2*X)/(X-1)^2
  unfold leg
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft₀ (X-1) hx').trans
    (Equiv.addLeft (1:F))) _ _ fun y => ?_
  change χ (1-s)*χ (poly s y) = χ (pencil t X (1+(X-1)*y))
  rw [← map_mul]
  have hw := pow_ne_zero 3 hx'
  rw [show pencil t X (1+(X-1)*y) = ((X-1)^3)^2*((1-s)*poly s y) by
    unfold s pencil poly
    field_simp
    ring, map_mul χ (((X-1)^3)^2) _,quadraticChar_sq_one' hw,one_mul]

theorem clausen (ho : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) (hne : t ≠ 1) :
    convolution t = (trace t)^2 - Fintype.card F + χ (-1) := by
  have hs : (∑ X : F, χ (1-parameter t X)*leg (parameter t X)) = 1 + (convolution t + leg (0:F)) := by
    rw [parameter_sum ho hne (fun s => χ (1-s)*leg s)]
    simp only [add_mul,one_mul,sum_add_distrib]
    rw [plain ho]
    congr 1
    rw [← mixed t]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul]
    ring
  rw [square ho ht]
  simp_rw [column hne]
  rw [sum_add_distrib,hs]
  simp only [sum_ite_eq',mem_univ,ite_true]
  ring

#print axioms mixed
#print axioms column
#print axioms clausen
end ProximityGap.PaleySquarePencil
