/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyPairJacobi
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # Ordered pairs and the principal-series double character sum

Count ordered pairs with given product and complementary product by
a square-root fibre. The principal-series sum is the sum of the squares
of two Jacobi sums, before taking a real part.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyPairJacobi

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem quadratic_fibres [DecidableEq F] (ho : ringChar F ≠ 2) :
    Fibres ((quadraticChar F).ringHomComp (Int.castRingHom R)) := by
  classical
  intro f
  rw [← sum_fiberwise univ (fun x : F => x^2) (fun x => f (x^2))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
  have h := quadraticChar_card_sqrts ho t
  have he : {x : F | x^2 = t}.toFinset = univ.filter (fun x : F => x^2 = t) := by
    ext x
    simp
  rw [he] at h
  change (1+(quadraticChar F t : R))*f t = _
  have hr := congrArg (fun z : ℤ => (z:R)) h
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_one] at hr
  rw [hr,add_comm]

omit [IsDomain R] in
theorem ordered (h : (2:F) ≠ 0) {χ : MulChar F R} (hf : Fibres χ) (H : F → F → R) :
    (∑ x : F, ∑ y : F, H (x*y) ((1-x)*(1-y))) =
      ∑ t : F, ∑ u : F, (1+χ (disc t u))*H t u := by
  have h4 : (4:F) ≠ 0 := by
    rw [show (4:F) = 2*2 by ring]
    exact mul_ne_zero h h
  let P := fun s z : F => H ((s^2-z)/4) (1+(s^2-z)/4-s)
  have hs (s : F) : (∑ r : F, P s (r^2)) =
      ∑ t : F, (1+χ (s^2-4*t))*H t (1+t-s) := by
    rw [← hf (P s)]
    symm
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (4:F) h4).trans (Equiv.subLeft (s^2))) _ _
      fun t => ?_
    change (1+χ (s^2-4*t))*H t (1+t-s) = (1+χ (s^2-4*t))*P s (s^2-4*t)
    unfold P
    rw [show (s^2-(s^2-4*t))/4 = t by field_simp; ring]
  calc
    _ = ∑ x : F, ∑ y : F, P (x+y) ((x-y)^2) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      unfold P
      rw [show ((x+y)^2-(x-y)^2)/4 = x*y by field_simp; ring,
        show 1+x*y-(x+y) = (1-x)*(1-y) by ring]
    _ = ∑ s : F, ∑ r : F, P s (r^2) := rotate h (fun s r => P s (r^2))
    _ = _ := by
      simp_rw [hs]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      refine Fintype.sum_equiv (Equiv.subLeft (1+t)) _ _ fun s => ?_
      change (1+χ (s^2-4*t))*H t (1+t-s) = (1+χ (disc t (1+t-s)))*H t (1+t-s)
      rw [disc,sub_sub_cancel]

theorem double_sum (h : (2:F) ≠ 0) {χ ν : MulChar F R} (hf : Fibres χ)
    (hn : ν ≠ 1) (hm : ν*χ ≠ 1) :
    (∑ x : F, ∑ y : F, χ (x*y)*χ ((1-x)*(1-y))*ν (x-y)^2) =
      jacobiSum χ ν ^ 2 + jacobiSum χ (ν*χ) ^ 2 := by
  let H := fun t u => χ t*χ u*ν (disc t u)
  calc
    _ = ∑ x : F, ∑ y : F, H (x*y) ((1-x)*(1-y)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      unfold H
      rw [show disc (x*y) ((1-x)*(1-y)) = (x-y)^2 by unfold disc; ring, map_pow]
    _ = _ := by
      rw [ordered h hf H,← jacobi_square h hf hn,← jacobi_square h hf hm,← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      unfold H
      rw [MulChar.mul_apply]
      ring

#print axioms quadratic_fibres
#print axioms ordered
#print axioms double_sum
end ProximityGap.PaleyPairJacobi
