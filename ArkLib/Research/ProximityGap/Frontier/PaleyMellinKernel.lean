/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleySquarePencil

/-! # The elliptic correction as a triple multiplicative convolution

Over every odd finite field, the trace square centered at the field size
is the pointwise product of the shifted quadratic character and its
third convolution power. The exceptional parameter at one contributes
a single term before applying the square identity.
-/
set_option autoImplicit false
open Finset
noncomputable section
namespace ProximityGap.PaleySquarePencil
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F

/-- Convolution on the nonzero elements, expressed as a field sum. -/
def mconv (f g : F → ℤ) (x : F) : ℤ :=
  ∑ u : F, if u = 0 then 0 else f (x/u)*g u

def kernel (u : F) : ℤ := χ (1-u)

theorem kernel_two (u : F) :
    mconv kernel kernel u = χ (-1)*leg u := by
  unfold mconv kernel leg
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · simp [hz,poly]
  rw [ite_eq_right hz,← map_mul,← map_mul]
  rw [show (1-u/z)*(1-z) = (z⁻¹)^2 * (-1*poly u z) by
    unfold poly
    field_simp
    ring, map_mul,quadraticChar_sq_one' (inv_ne_zero hz),one_mul]

theorem leg_one (ho : ringChar F ≠ 2) : leg (1:F) = -1 := by
  have h (x : F) : χ (poly 1 x) = χ x - if x = 1 then 1 else 0 := by
    by_cases hx : x = 1
    · simp [hx,poly]
    rw [ite_eq_right hx,sub_zero,show poly 1 x = x*(x-1)^2 by unfold poly; ring,
      map_mul,quadraticChar_sq_one' (sub_ne_zero.mpr hx),mul_one]
  unfold leg
  simp_rw [h]
  rw [sum_sub_distrib,quadraticChar_sum_zero ho]
  simp

set_option maxHeartbeats 500000 in
theorem leg_flip {u : F} (hu : u ≠ 1) :
    leg (u/(u-1)) = χ (1-u)*leg u := by
  have hn : u-1 ≠ 0 := sub_ne_zero.mpr hu
  unfold leg
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.subLeft u).trans
    (Equiv.mulLeft₀ (u-1)⁻¹ (inv_ne_zero hn))) _ _ fun z => ?_
  change χ (1-u)*χ (poly u z) = χ (poly (u/(u-1)) ((u-1)⁻¹*(u-z)))
  rw [← map_mul,show poly (u/(u-1)) ((u-1)⁻¹*(u-z)) =
      (((u-1)⁻¹)^2)^2*((1-u)*poly u z) by
    unfold poly
    field_simp
    ring, map_mul χ ((((u-1)⁻¹)^2)^2) _,quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hn)),
    one_mul]

def term (x u : F) : ℤ := χ ((x-1)*u*(u-x))*leg u

theorem kernel_three (x : F) :
    kernel x * mconv kernel (mconv kernel kernel) x = ∑ u : F, term x u := by
  unfold mconv
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u = 0
  · simp [hu,term]
  rw [ite_eq_right hu]
  change kernel x * (kernel (x/u)*mconv kernel kernel u) = _
  rw [kernel_two]
  unfold term kernel
  rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,
    show (1-x)*(1-x/u)*(-1) = (u⁻¹)^2*((x-1)*u*(u-x)) by
      field_simp
      ring,map_mul,quadraticChar_sq_one' (inv_ne_zero hu),one_mul]

set_option maxHeartbeats 600000 in
theorem flip_sum (ho : ringChar F ≠ 2) {x : F} (hx : x ≠ 1) :
    convolution (x/(x-1)) = (∑ u : F, term x u) + χ (-1) := by
  let e := (Equiv.subRight (1:F)).trans ((invert F).trans (Equiv.addLeft (1:F)))
  have hn : x-1 ≠ 0 := sub_ne_zero.mpr hx
  have step (u : F) : χ (poly (x/(x-1)) (e u))*leg (e u) =
      term x u + if u = 1 then χ (-1) else 0 := by
    by_cases hu : u = 1
    · subst u
      have he : e 1 = 1 := by change (1:F)+(1-1)⁻¹ = 1; simp
      rw [he,term,leg_one ho,show (x-1)*1*(1-x) = (x-1)^2*(-1) by ring,
        map_mul,quadraticChar_sq_one' hn]
      simp [poly]
    have hm := sub_ne_zero.mpr hu
    have he : e u = u/(u-1) := by
      change 1+(u-1)⁻¹ = _
      field_simp
      ring
    rw [he,leg_flip hu,ite_eq_right hu,add_zero,term,← mul_assoc,← map_mul]
    rw [show poly (x/(x-1)) (u/(u-1))*(1-u) =
        (((u-1)*(x-1))⁻¹)^2*((x-1)*u*(u-x)) by
      unfold poly
      field_simp
      ring,map_mul,quadraticChar_sq_one' (inv_ne_zero (mul_ne_zero hm hn)),one_mul]
  unfold convolution
  rw [← e.sum_comp (fun s => χ (poly (x/(x-1)) s)*leg s)]
  simp_rw [step]
  rw [sum_add_distrib]
  simp

theorem centered_square (ho : ringChar F ≠ 2) {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    (trace (x/(x-1)))^2 - Fintype.card F =
      kernel x * mconv kernel (mconv kernel kernel) x := by
  have hn := sub_ne_zero.mpr h1
  have ht : x/(x-1) ≠ 1 := by
    intro h
    have he := (div_eq_one_iff_eq hn).mp h
    exact one_ne_zero (sub_eq_self.mp he.symm)
  have h := clausen ho (div_ne_zero h0 hn) ht
  rw [flip_sum ho h1] at h
  rw [kernel_three]
  exact (add_right_cancel h).symm

#print axioms kernel_two
#print axioms leg_one
#print axioms leg_flip
#print axioms kernel_three
#print axioms flip_sum
#print axioms centered_square
end ProximityGap.PaleySquarePencil
