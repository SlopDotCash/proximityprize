/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # Exact covariance of the masked row away from both square classes

A test has zero sum on every scaled square fibre, with the input
multiplicity retained. The second moment has no contribution from two
different partner inputs. All sums are unnormalized and the terms with
zero multiplier or identically zero mask vanish.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyCubicMoment

variable {F R : Type*} [Field F] [Fintype F] [CommRing R]

/-- Off-diagonal cancellation. This is the affine change of coordinates
used in PaleyAffineSecondMoment, applied to two different test functions. -/
theorem off_diag (f g : F → R) (hg : ∑ v, g v = 0) {b c : F} (hne : b ≠ c) :
    ∑ s : F, ∑ t : F, f (s*b+t) * g (s*c+t) = 0 := by
  have shift (s : F) : ∑ t : F, f (s*b+t) * g (s*c+t) =
      ∑ v : F, f v * g ((c-b)*s+v) := by
    refine Fintype.sum_equiv (Equiv.addLeft (s*b)) _ _ fun t => ?_
    change f (s*b+t) * g (s*c+t) = f (s*b+t) * g ((c-b)*s + (s*b+t))
    rw [show (c-b)*s + (s*b+t) = s*c+t by ring]
  simp_rw [shift]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  rw [← mul_sum]
  have hv : ∑ s : F, g ((c-b)*s+v) = ∑ s : F, g s :=
    Fintype.sum_equiv ((Equiv.mulLeft₀ (c-b) (sub_ne_zero.mpr hne.symm)).trans
      (Equiv.addRight v)) _ _ (fun _ => rfl)
  rw [hv,hg,mul_zero]

theorem square_row (B : Finset F) (P : F → F) (w : F → R)
    (hw : ∀ z : F, ∑ t : F, w (z*t^2) = 0) (r : F) :
    ∑ s : F, ∑ t : F, (∑ b ∈ B, w ((r*P b)*(s*b+t)^2))^2 =
      ∑ b ∈ B, (Fintype.card F : R) * ∑ t : F, (w ((r*P b)*t^2))^2 := by
  classical
  let f (b v : F) := w ((r*P b)*(v*v))
  have swap (g : F → F → F → R) :
      (∑ s : F, ∑ t : F, ∑ b ∈ B, g s t b) = ∑ b ∈ B, ∑ s : F, ∑ t : F, g s t b := by
    simp_rw [show ∀ s, (∑ t : F, ∑ b ∈ B, g s t b) = ∑ b ∈ B, ∑ t : F, g s t b
      from fun _ => sum_comm]
    exact sum_comm
  simp only [pow_two, sum_mul_sum]
  rw [swap]
  apply sum_congr rfl
  intro b hb
  rw [swap, sum_eq_single_of_mem b hb]
  · have h (s : F) : ∑ t : F, f b (s*b+t) * f b (s*b+t) =
        ∑ t : F, f b t * f b t :=
      Fintype.sum_equiv (Equiv.addLeft (s*b)) _ _ (fun _ => rfl)
    change (∑ s : F, ∑ t : F, f b (s*b+t) * f b (s*b+t)) = _
    simp_rw [h]
    rw [sum_const,card_univ,nsmul_eq_mul]
  · intro c _ hne
    exact off_diag (f b) (f c) (by simpa only [f,pow_two] using hw (r*P c)) hne.symm

theorem covariance (B : Finset F) (P : F → F) (hp : ∀ b ∈ B, P b ≠ 0)
    (w : F → R) (h0 : w 0 = 0) (hw : ∀ z : F, ∑ t : F, w (z*t^2) = 0) :
    ∑ r : F, ∑ s : F, ∑ t : F, (∑ b ∈ B, w ((r*P b)*(s*b+t)^2))^2 =
      (B.card : R) * (Fintype.card F : R) * ((Fintype.card F : R)-1) *
        ∑ x : F, (w x)^2 := by
  classical
  simp_rw [square_row B P w hw]
  rw [sum_comm, mul_assoc, mul_assoc]
  refine Eq.trans ?_ (show (∑ _b ∈ B, (Fintype.card F : R) *
    (((Fintype.card F : R)-1) * ∑ x : F, (w x)^2)) = _ from by rw [sum_const,nsmul_eq_mul])
  apply sum_congr rfl
  intro b hb
  rw [← mul_sum,sum_comm]
  congr 1
  have hz (t : F) (ht : t ≠ 0) :
      ∑ r : F, w (r * P b * t^2)^2 = ∑ x : F, (w x)^2 :=
    Fintype.sum_equiv ((Equiv.mulRight₀ (P b) (hp b hb)).trans
      (Equiv.mulRight₀ (t^2) (pow_ne_zero 2 ht))) _ _ fun _ => rfl
  rw [← add_sum_erase _ _ (mem_univ (0:F))]
  simp only [ne_eq, not_false_eq_true, zero_pow, OfNat.ofNat_ne_zero, mul_zero,h0,sum_const_zero,
    zero_add]
  rw [sum_congr rfl (fun t ht => hz t (mem_erase.mp ht).1),sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ (0:F)),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]

#print axioms covariance
end ProximityGap.PaleyCubicMoment
