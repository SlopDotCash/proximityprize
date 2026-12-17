/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # The area of the high-probability part of a signed rectangle

The input from the prime-field determinant argument is an explicit
one-parameter second-moment inequality. First pass from a product of
probability weights to two level sets. A square completion then bounds
their area including the cost of rounding the determinant size.
-/

set_option autoImplicit false
namespace ProximityGap.PaleyCoreArea
open Finset

variable {X Y : Type*}

noncomputable def heavy (U : Finset X) (μ : X → ℝ) (r : ℝ) :=
  U.filter fun x => r ≤ μ x

/-- The mass lost in passing to the level set, without normalization. -/
theorem discarded [DecidableEq X] (U : Finset X) (μ : X → ℝ)
    (r : ℝ) (hr : 0 ≤ r) :
    ∑ x ∈ U \ heavy U μ r, μ x ≤ U.card * r := by
  calc
    _ ≤ ∑ _x ∈ U \ heavy U μ r, r := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨h, ne⟩ := mem_sdiff.mp hx
      exact le_of_not_ge fun ge => ne (mem_filter.mpr ⟨h,ge⟩)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hr

/-- Signed deficit on high-probability labels. No independence of the
original tuple is required once its two marginals are supplied. -/
theorem truncate (U : Finset X) (V : Finset Y) (μ : X → ℝ) (ν : Y → ℝ)
    (K : X → Y → ℝ) (r : ℝ) (hr : 0 ≤ r) (hm : ∀ x, 0 ≤ μ x)
    (hn : ∀ y, 0 ≤ ν y) (hk : ∀ x y, K x y ≤ 1) :
    r^2 * (∑ x ∈ heavy U μ r, ∑ y ∈ heavy V ν r, (1 - K x y)) ≤
      ∑ x ∈ U, ∑ y ∈ V, μ x * ν y * (1 - K x y) := by
  have pos (x : X) (y : Y) : 0 ≤ μ x * ν y * (1 - K x y) :=
    mul_nonneg (mul_nonneg (hm x) (hn y)) (sub_nonneg.mpr (hk x y))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := heavy U μ r) (f := fun x => ∑ y ∈ V, μ x * ν y * (1 - K x y))
    (filter_subset _ U) (fun x _ _ => sum_nonneg (fun y _ => pos x y)))
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := heavy V ν r) (f := fun y => μ x * ν y * (1 - K x y))
    (filter_subset _ V) (fun y _ _ => pos x y))
  refine sum_le_sum fun y hy => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mem_filter.mp hx).2 (mem_filter.mp hy).2 hr (hm x))
    (sub_nonneg.mpr (hk x y))

/-- The hypothesis on S is the Cauchy bound arising from the signed row
estimate with d = (p-1)/2. The argument tolerates a rounding error of
2b in twice the number of columns times the chosen determinant size x. -/
theorem area {a b d x r D S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (round : 0 ≤ a*b-d-a-2*b*x) (upper : a*b-d-a-2*b*x ≤ 2*b)
    (row : S^2 ≤ b^2*(a-2*x)^2 + 4*b*x*(d+a-2*x))
    (loss : r^2 * (a*b-S) ≤ D) :
    r^2 * (a*b-d-a)^2 ≤ 2*a*b*D + (2*b*r)^2 := by
  have rem := mul_self_le_mul_self round upper
  have key : (a*b-d-a)^2 ≤ 2*a*b*(a*b-S) + (2*b)^2 := by
    linarith only [row, rem, sq_nonneg (a*b-S), mul_nonneg hb (sq_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_left key (sq_nonneg r),
    mul_le_mul_of_nonneg_left loss (mul_nonneg ha hb)]

#print axioms discarded
#print axioms truncate
#print axioms area
end ProximityGap.PaleyCoreArea
