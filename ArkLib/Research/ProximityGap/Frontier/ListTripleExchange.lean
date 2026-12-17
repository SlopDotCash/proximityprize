/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Three-site exchanges and a ratio from two witnesses

A fixed 30-set of a selector leaves a linear triple system. The adjacency
matrix of its shadow has entries at most one. This gives a lower bound on
disjoint pairs even if the vertex degrees are very uneven. A second lemma
recovers the ratio of two exterior discrepancies from two exchanges.
-/

set_option autoImplicit false
namespace ProximityGap.ListTripleExchange

open Finset

variable {ι κ : Type*}

/-- Sum a degree estimate over directed edges. The row and column sums
are twice the vertex degrees because each incident triple contributes two
neighbors. The upper bound on entries uses linearity of the triple system. -/
theorem shadow_moment (V : Finset ι) (d : ι → ℝ) (a : ι → ι → ℝ) (m h : ℝ)
    (hd : ∀ i ∈ V, 0 ≤ d i ∧ d i ≤ h)
    (ha : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ a i j ∧ a i j ≤ 1)
    (row : ∀ i ∈ V, ∑ j ∈ V, a i j = 2 * d i)
    (col : ∀ j ∈ V, ∑ i ∈ V, a i j = 2 * d j)
    (mass : ∑ i ∈ V, d i = 3 * m) :
    4 * h * (∑ i ∈ V, d i ^ 2) ≤ 6 * h ^ 2 * m + 9 * m ^ 2 := by
  have point (i : ι) (hi : i ∈ V) (j : ι) (hj : j ∈ V) :
      h * (a i j * d i) + h * (a i j * d j) ≤
        h ^ 2 * a i j + d i * d j := by
    have hh := mul_nonneg (ha i hi j hj).1
      (mul_nonneg (sub_nonneg.mpr (hd i hi).2) (sub_nonneg.mpr (hd j hj).2))
    have hp := mul_le_of_le_one_left (mul_nonneg (hd i hi).1 (hd j hj).1) (ha i hi j hj).2
    linarith
  have one := sum_le_sum (s := V) fun i hi =>
    sum_le_sum (s := V) fun j hj => point i hi j hj
  have left : (∑ i ∈ V, ∑ j ∈ V, a i j * d i) = 2 * ∑ i ∈ V, d i ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_mul, row i hi]
    ring
  have right : (∑ i ∈ V, ∑ j ∈ V, a i j * d j) = 2 * ∑ j ∈ V, d j ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_mul, col j hj]
    ring
  have edges : (∑ i ∈ V, ∑ j ∈ V, a i j) = 2 * (3 * m) := by
    rw [← mass, mul_sum]
    exact sum_congr rfl row
  simp only [sum_add_distrib, ← mul_sum] at one
  rw [left, right, edges, mass, ← sum_mul, mass] at one
  linarith

/-- Subtract intersecting pairs of distinct triples, using the preceding
estimate with maximum degree 111. -/
theorem core_cut (m moment₂ disjoint : ℝ)
    (moment : 4 * 111 * moment₂ ≤ 6 * 111 ^ 2 * m + 9 * m ^ 2)
    (count : disjoint = m * (m - 1) - (moment₂ - 3 * m)) :
    435 * m ^ 2 ≤ 444 * disjoint + 73038 * m := by
  linarith

/-- The constant 5456 counts triples in a selector, and 1774630 counts
exterior triples. The number of cores is 254 choose 30. -/
theorem mean_cut (C : Finset κ) (m r : κ → ℝ) (M : ℝ)
    (population : (154095187621958656428822154526901524485 : ℝ) ≤ M)
    (cores : (C.card : ℝ) = 885089419071643852529309384035601062575)
    (inc : ∑ c ∈ C, m c = 5456 * M)
    (cut : ∀ c ∈ C, 435 * m c ^ 2 ≤ 444 * r c + 73038 * m c) :
    23554 * (1774630 * M) < 10000 * ∑ c ∈ C, r c := by
  have sq := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) m
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at sq
  rw [cores, inc] at sq
  have total := sum_le_sum cut
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, inc] at total
  have size : 0 < M := by linarith
  have large := mul_le_mul_of_nonneg_right population size.le
  linarith

section Algebra
variable {K : Type*} [Field K]

/-- A clean exchange leaves an affine polynomial on the three new sites. -/
def aligned (x y z a b c : K) : Prop :=
  (y - z) * a + (z - x) * b + (x - y) * c = 0

theorem affine_aligned (x y z m c : K) :
    aligned x y z (m * x + c) (m * y + c) (m * z + c) := by
  unfold aligned
  ring

/-- A value of the symmetric divided difference of two locators. -/
noncomputable def bez (x z qx qz rx rz : K) : K :=
  (qx * rz - rx * qz) / (x - z)

/-- Two exchanges on the same three new sites recover a two-site ratio.
The third discrepancy disappears. No division by it is needed. -/
theorem predicted (x y z u v w qx qy qz rx ry rz : K)
    (hx : x ≠ z) (hy : y ≠ z)
    (q : aligned x y z (u * qx) (v * qy) (w * qz))
    (r : aligned x y z (u * rx) (v * ry) (w * rz)) :
    u * bez x z qx qz rx rz = v * bez y z qy qz ry rz := by
  unfold aligned at q r
  unfold bez
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy]
  linear_combination rz * q - qz * r

/-- If both divided differences vanish, the ratios of the two
locators coincide at all three new sites. -/
theorem pencil (x y z qx qy qz rx ry rz : K)
    (hx : x ≠ z) (hy : y ≠ z) (hr : rz ≠ 0)
    (bx : bez x z qx qz rx rz = 0) (by' : bez y z qy qz ry rz = 0) :
    qx = (qz / rz) * rx ∧ qy = (qz / rz) * ry := by
  have a := (div_eq_zero_iff.mp bx).resolve_right (sub_ne_zero.mpr hx)
  have b := (div_eq_zero_iff.mp by').resolve_right (sub_ne_zero.mpr hy)
  constructor
  · field_simp
    linear_combination a
  · field_simp
    linear_combination b

/-- Equal predictions at two extensions give a cross product
identity even without dividing the second discrepancy. -/
theorem consistent (u v a b c d : K) (hu : u ≠ 0)
    (eq₁ : u * a = v * b) (eq₂ : u * c = v * d) : a * d = c * b := by
  apply mul_left_cancel₀ hu
  linear_combination d * eq₁ - b * eq₂

end Algebra

#print axioms shadow_moment
#print axioms core_cut
#print axioms mean_cut
#print axioms affine_aligned
#print axioms predicted
#print axioms pencil
#print axioms consistent

end ProximityGap.ListTripleExchange
