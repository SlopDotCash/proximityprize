/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Mixed contact areas of the two-block jet determinant

The polygon has vertices (i(i+a), (r-i)(r-i+b)). Compute twice the
complementary area by trapezoids. Sum the answer over quadratic forms
given the complete second and fourth moments and the endpoint corrections.
-/

namespace ProximityGap.PaleyJetArea

open Finset

/-- Sum of the two heights on the strip from i to i+1, counted from the right. -/
def heights (b i : ℤ) : ℤ := i * (i + b) + (i + 1) * (i + 1 + b)

/-- Twice the area below the polygon. -/
def area (a b : ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ range r, (2 * ((r : ℤ) - i) - 1 + a) * heights b i

theorem sum_heights (b : ℤ) (r : ℕ) :
    3 * ∑ i ∈ range r, heights b i = 2 * (r : ℤ) ^ 3 + r + 3 * b * r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ, heights]
    ring

theorem area_step (a b : ℤ) (r : ℕ) :
    area a b (r + 1) =
      area a b r + 2 * ∑ i ∈ range r, heights b i + (1 + a) * heights b r := by
  unfold area
  rw [sum_range_succ, Nat.cast_add, Nat.cast_one, mul_sum, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    ring
  · ring

/-- The endpoint flags are zero or one. The imbalance at these vertices is 2r+a+b. -/
theorem area_formula (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (r : ℕ) :
    48 * area a b r = (2 * (r : ℤ) + a + b) ^ 4 +
      (8 - 6 * (a + b)) * (2 * (r : ℤ) + a + b) ^ 2 - 3 * (a + b) * (2 - (a + b)) := by
  induction r with
  | zero =>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [area]
  | succ r ih =>
    rw [area_step, Nat.cast_succ, mul_add, mul_add, ih]
    have hh : 48 * (2 * ∑ i ∈ range r, heights b i) =
        32 * (2 * (r : ℤ) ^ 3 + r + 3 * b * r ^ 2) := by
      rw [← sum_heights]
      ring
    rw [hh, heights]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ring

/-- Global area from the four scalar moment inputs. Here p = 2d+1, n = p+1, a = 2h.
The fourth moment is cleared of its centering denominators. -/
theorem total_area {ι : Type*} (s : Finset ι) (u z e : ι → ℤ)
    (p n a d h : ℤ) (hp : p = 2 * d + 1) (hn : n = p + 1) (ha : a = 2 * h)
    (hnz : n ≠ 0)
    (he : ∀ i ∈ s, 48 * e i =
      u i ^ 4 + (8 - 6 * z i) * u i ^ 2 - 3 * z i * (2 - z i))
    (hfour : n ^ 2 * ∑ i ∈ s, u i ^ 4 =
      3 * p ^ 2 * (a * n - a ^ 2) ^ 2 -
        (2 * p + 1) * (a * n ^ 3 - 4 * a ^ 2 * n ^ 2 + 6 * a ^ 3 * n - 3 * a ^ 4))
    (htwo : ∑ i ∈ s, u i ^ 2 = (p - 1) * a * (n - a))
    (hweighted : ∑ i ∈ s, z i * u i ^ 2 =
      (p - 1) * a * (n - a) + a * (a - 1) * (n - a))
    (hodd : ∑ i ∈ s, z i * (2 - z i) = a * (n - a)) :
    ∑ i ∈ s, e i = h * (d - h) * (h * (d - h) + h) := by
  have hsum : 48 * ∑ i ∈ s, e i =
      (∑ i ∈ s, u i ^ 4) + (8 * (∑ i ∈ s, u i ^ 2) - 6 * ∑ i ∈ s, z i * u i ^ 2) -
        3 * ∑ i ∈ s, z i * (2 - z i) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [he i hi]
    ring
  rw [htwo, hweighted, hodd] at hsum
  apply mul_left_cancel₀ (mul_ne_zero (show (48 : ℤ) ≠ 0 by decide) (pow_ne_zero 2 hnz))
  subst n p a
  linear_combination (2 * d + 1 + 1) ^ 2 * hsum + hfour

/-- In the odd case the two sets of vertices interleave, with each width
appearing twice. The last strip of height zero may be included. -/
def oddArea (r : ℕ) : ℤ :=
  ∑ i ∈ range r, ((r : ℤ) - i) * (2 * (i : ℤ) + 1) ^ 2

theorem odd_area_formula (r : ℕ) :
    48 * oddArea r = (2 * (r : ℤ) + 1) ^ 4 - 4 * (2 * (r : ℤ) + 1) ^ 2 + 3 := by
  have hs (n : ℕ) : 3 * ∑ i ∈ range n, (2 * (i : ℤ) + 1) ^ 2 =
      4 * (n : ℤ) ^ 3 - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  induction r with
  | zero => simp [oddArea]
  | succ r ih =>
    have h : oddArea (r + 1) = oddArea r + ∑ i ∈ range (r + 1), (2 * (i : ℤ) + 1) ^ 2 := by
      unfold oddArea
      rw [sum_range_succ, sum_range_succ, ← add_assoc, ← sum_add_distrib, Nat.cast_add,
        Nat.cast_one]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        ring
      · ring
    rw [h, mul_add, ih]
    have hh := hs (r + 1)
    rw [Nat.cast_add, Nat.cast_one] at hh ⊢
    linear_combination 16 * hh

/-- The local lower bounds spend the entire intersection degree for a source and
its complement, given the uncentered moment counts over squarefree forms. -/
theorem complementary_total {ι : Type*} (s : Finset ι) (u odd e : ι → ℤ)
    (p n a d h : ℤ) (hp : p = 2 * d + 1) (hn : n = p + 1) (ha : a = 2 * h)
    (he : ∀ i ∈ s, 48 * e i = u i ^ 4 - 4 * u i ^ 2 + 3 * odd i)
    (hfour : ∑ i ∈ s, u i ^ 4 = a * p ^ 2 + 3 * a * (a - 1) * p * (p - 1) +
      a * (a - 1) * (a - 2) * (a - 3) * p - (n - a) * a ^ 4 - a * (a - 1) ^ 4)
    (htwo : ∑ i ∈ s, u i ^ 2 = (p - 1) * a * (n - a))
    (hodd : ∑ i ∈ s, odd i = a * (n - a)) :
    ∑ i ∈ s, e i = h * (d - h) * ((d + 1 - h) * (h - 1)) := by
  apply mul_left_cancel₀ (show (48 : ℤ) ≠ 0 by decide)
  rw [mul_sum, sum_congr rfl he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hfour, htwo, hodd]
  subst n p a
  ring

#print axioms odd_area_formula
#print axioms complementary_total
#print axioms area_formula
#print axioms total_area

end ProximityGap.PaleyJetArea
