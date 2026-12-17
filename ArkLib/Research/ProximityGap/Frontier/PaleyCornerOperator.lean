/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The four-entry product matrix is controlled by the fourth trace

All sums are unnormalized. The row Gram entries are squares and their
row sums are bounded by the fourth trace of the original matrix.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyCornerOperator

variable {I J : Type*}

theorem schur (A : Finset I) (f : I → ℝ) (K : I → I → ℝ) (L : ℝ)
    (hs : ∀ i j, K i j = K j i)
    (hn : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i ∈ A, (∑ j ∈ A, K i j) ≤ L) :
    (∑ i ∈ A, ∑ j ∈ A, (f i * f j) * K i j) ≤ L * ∑ i ∈ A, f i ^ 2 := by
  have flip : (∑ i ∈ A, ∑ j ∈ A, (f j) ^ 2 * K i j) =
      ∑ i ∈ A, ∑ j ∈ A, (f i) ^ 2 * K i j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  have bound : (∑ i ∈ A, ∑ j ∈ A, (f i) ^ 2 * K i j) ≤ L * ∑ i ∈ A, f i ^ 2 := by
    rw [mul_comm L, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have pt (i j : I) : 2 * ((f i * f j) * K i j) ≤
      (f i) ^ 2 * K i j + (f j) ^ 2 * K i j := by
    have h := mul_nonneg (sq_nonneg (f i - f j)) (hn i j)
    linarith
  have h := sum_le_sum (s := A) fun i _ => sum_le_sum (s := A) fun j _ => pt i j
  simp only [sum_add_distrib] at h
  rw [flip] at h
  simp only [← mul_sum] at h bound
  linarith

theorem gram_bound (A : Finset I) (C : Finset J) (f : I → ℝ) (H : I → J → ℝ)
    (L : ℝ) (hn : ∀ i j, 0 ≤ ∑ z ∈ C, H i z * H j z)
    (hr : ∀ i ∈ A, (∑ j ∈ A, ∑ z ∈ C, H i z * H j z) ≤ L) :
    (∑ z ∈ C, (∑ i ∈ A, f i * H i z) ^ 2) ≤ L * ∑ i ∈ A, f i ^ 2 := by
  have hs (i j : I) : (∑ z ∈ C, H i z * H j z) = ∑ z ∈ C, H j z * H i z :=
    sum_congr rfl fun _ _ => mul_comm _ _
  refine le_trans (le_of_eq ?_) (schur A f _ L hs hn hr)
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem fourEntry (A : Finset I) (C : Finset J) (h : I → J → ℝ) (f : I → I → ℝ)
    (hb : ∀ a ∈ A, ∀ b ∈ C, |h a b| ≤ 1) :
    (∑ b ∈ C, ∑ s ∈ C, (∑ a ∈ A, ∑ r ∈ A,
      f a r * (h a b * h a s * h r b * h r s)) ^ 2) ≤
    (∑ b ∈ C, ∑ s ∈ C, (∑ a ∈ A, h a b * h a s) ^ 2) *
      ∑ a ∈ A, ∑ r ∈ A, (f a r) ^ 2 := by
  let H : I × I → J × J → ℝ := fun x z =>
    h x.1 z.1 * h x.1 z.2 * h x.2 z.1 * h x.2 z.2
  have hn (x y : I × I) : 0 ≤ ∑ z ∈ C ×ˢ C, H x z * H y z := by
    let g : J → ℝ := fun b => h x.1 b * h x.2 b * h y.1 b * h y.2 b
    have he : (∑ z ∈ C ×ˢ C, H x z * H y z) = (∑ b ∈ C, g b) ^ 2 := by
      rw [sum_product, sq, sum_mul_sum]
      refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
      dsimp only [H, g]
      ring
    rw [he]
    exact sq_nonneg _
  have col (z : J × J) : (∑ y ∈ A ×ˢ A, H y z) =
      (∑ a ∈ A, h a z.1 * h a z.2) ^ 2 := by
    rw [sum_product, sq, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
    dsimp only [H]
    ring
  have hr (x : I × I) (hx : x ∈ A ×ˢ A) :
      (∑ y ∈ A ×ˢ A, ∑ z ∈ C ×ˢ C, H x z * H y z) ≤
      ∑ z ∈ C ×ˢ C, (∑ a ∈ A, h a z.1 * h a z.2) ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun z hz => ?_
    rw [← mul_sum, col]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    have hx' := mem_product.mp hx
    have hz' := mem_product.mp hz
    refine (le_abs_self _).trans ?_
    simp only [H, abs_mul]
    have mul1 {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u| * |v| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
    have h1 := mul1 (hb _ hx'.1 _ hz'.1) (hb _ hx'.1 _ hz'.2)
    have h2 := mul1 (hb _ hx'.2 _ hz'.1) (hb _ hx'.2 _ hz'.2)
    rw [mul_assoc (|h x.1 z.1| * |h x.1 z.2|)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h2).trans h1
  have result := gram_bound (A ×ˢ A) (C ×ˢ C) (fun x => f x.1 x.2) H _ hn hr
  simpa only [sum_product, H] using result

#print axioms fourEntry
end ProximityGap.PaleyCornerOperator
