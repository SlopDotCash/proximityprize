/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sixth moment without a logarithmic loss

Here f is the square root of the ratio distribution. A finite weak
estimate and total mass one suffice for the convolution bound.
The [incidence estimate and character expansion](../../../../docs/research/proximity-gap/paley-product-upper.md)
are separate inputs to the application.
-/

set_option autoImplicit false

namespace ProximityGap.PaleyRatioSixth
open Finset

variable {G : Type*} (f : G → ℝ) {c : ℝ}

/-- Discrete integration of the large values. -/
theorem tail (weak : ∀ S : Finset G, (∑ i ∈ S, f i ^ 2)^2 ≤ c^2 * S.card)
    (S : Finset G) (t : ℝ) (ht : 0 < t) (lo : ∀ x ∈ S, t ≤ f x) :
    t * ∑ x ∈ S, f x ^ 2 * (f x - t) ≤ c^2 := by
  classical
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hs
    · simpa [he] using sq_nonneg c
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hs
    have hu : 0 < f a := ht.trans_le (lo a ha)
    have hsmall := ih (S.erase a) (erase_ssubset ha) (f a) hu
      (fun x hx => hmin x (mem_of_mem_erase hx))
    have hrest : f a * ∑ x ∈ S, f x ^ 2 * (f x - f a) ≤ c^2 := by
      rw [← add_sum_erase S _ ha, sub_self, mul_zero, zero_add]
      exact hsmall
    have hm : (S.card : ℝ) * (f a)^2 ≤ ∑ x ∈ S, f x ^ 2 := by
      have h := sum_le_sum (s := S) (f := fun _ => (f a)^2) (g := fun x => f x ^ 2)
        (fun x hx => by simpa only [sq] using mul_self_le_mul_self hu.le (hmin x hx))
      simpa only [sum_const, nsmul_eq_mul] using h
    have hw : (f a)^2 * (∑ x ∈ S, f x ^ 2) ≤ c^2 := by
      have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
      apply le_of_mul_le_mul_left _ hc
      rw [← mul_assoc, mul_comm (S.card : ℝ) (c^2)]
      exact (mul_le_mul_of_nonneg_right hm
        (sum_nonneg fun _ _ => sq_nonneg _)).trans (by rw [← sq]; exact weak S)
    have he : (∑ x ∈ S, f x ^ 2 * (f x - t)) =
        (∑ x ∈ S, f x ^ 2 * (f x - f a)) + (f a - t) * ∑ x ∈ S, f x ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    apply le_of_mul_le_mul_left _ (mul_pos hu hu)
    linarith only [mul_le_mul_of_nonneg_left hrest (mul_pos ht hu).le,
      mul_le_mul_of_nonneg_left hw (mul_nonneg ht.le (sub_nonneg.mpr (lo a ha))),
      mul_nonneg (sq_nonneg (f a - t)) (sq_nonneg c)]

variable [Fintype G]

theorem three_halves (hc : 0 < c) (total : ∑ x, f x ^ 2 = 1)
    (weak : ∀ S : Finset G, (∑ i ∈ S, f i ^ 2)^2 ≤ c^2 * S.card) :
    ∑ x, f x ^ 3 ≤ 2*c := by
  classical
  let S := univ.filter fun x => c ≤ f x
  have hh := tail f weak S c hc (fun _ hx => (mem_filter.mp hx).2)
  have cap : ∑ x ∈ S, f x ^ 2 * (f x - c) ≤ c :=
    le_of_mul_le_mul_left (by rw [← sq]; exact hh) hc
  have hx : (∑ x, f x ^ 3) ≤
      c * (∑ x, f x ^ 2) + ∑ x ∈ S, f x ^ 2 * (f x - c) := by
    unfold S
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_of_eq (by ring)
    · next h => linarith only [mul_nonneg (sq_nonneg (f x)) (sub_nonneg.mpr (le_of_not_ge h))]
  rw [total] at hx
  linarith

private theorem amgm (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    3 * (a^2 * b^2 * d^2) ≤ a^3 * b^3 + a^3 * d^3 + b^3 * d^3 := by
  have h := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg ha hb)
    (mul_nonneg ha hd)) (mul_nonneg hb hd))
    (add_nonneg (add_nonneg (sq_nonneg (a*b - a*d)) (sq_nonneg (a*b - b*d)))
      (sq_nonneg (a*d - b*d)))
  linarith only [h]

variable [Group G]

/-- A finite version of the triple convolution inequality with the
weak estimate as its sole distributional input. -/
theorem sixth (hc : 0 < c) (hn : ∀ x, 0 ≤ f x) (total : ∑ x, f x ^ 2 = 1)
    (weak : ∀ S : Finset G, (∑ i ∈ S, f i ^ 2)^2 ≤ c^2 * S.card) :
    ∑ x, ∑ y, f x ^ 2 * f y ^ 2 * f (x*y) ^ 2 ≤ 4*c^2 := by
  have aux := sum_le_sum (s := (univ : Finset G)) fun x _ =>
    sum_le_sum (s := (univ : Finset G)) fun y _ =>
      amgm (f x) (f y) (f (x*y)) (hn x) (hn y) (hn (x*y))
  have left (x : G) : ∑ y, f (x*y)^3 = ∑ y, f y^3 :=
    Equiv.sum_comp (Equiv.mulLeft x) (fun y => f y^3)
  have right (y : G) : ∑ x, f (x*y)^3 = ∑ x, f x^3 :=
    Equiv.sum_comp (Equiv.mulRight y) (fun x => f x^3)
  have last : (∑ x, ∑ y, f y ^ 3 * f (x*y) ^ 3) = (∑ x, f x ^ 3)^2 := by
    rw [sum_comm]
    simp_rw [← mul_sum, right, ← sum_mul, sq]
  simp only [sum_add_distrib, ← mul_sum] at aux
  rw [last] at aux
  simp_rw [left, ← sum_mul] at aux
  have h₁ : 0 ≤ ∑ x, f x^3 := sum_nonneg fun x _ => pow_nonneg (hn x) _
  linarith only [aux, mul_self_le_mul_self h₁ (three_halves f hc total weak)]

#print axioms tail
#print axioms three_halves
#print axioms sixth

end ProximityGap.PaleyRatioSixth
