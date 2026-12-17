/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Sign separation and weighted averaging for compressed chord products

Fixing the unsigned folded support means that a change in signs
exchanges two reciprocal root sets. The query equations then hold
also on the reflected queries. For the norm calculation we use the
same sampling probabilities before and after the factorial split.
-/

set_option autoImplicit false
namespace ProximityGap.ListCompressedChords
open Finset Polynomial

variable {K : Type*} [Field K]

/-- A product on an inverse set is the reciprocal polynomial up to scale. -/
theorem reciprocal (a : Finset K) (z : K)
    (ha : ∀ x ∈ a, x ≠ 0) (hz : z ≠ 0) :
    (∏ x ∈ a, (z⁻¹ - x)) =
      ((-z⁻¹) ^ a.card * ∏ x ∈ a, x) * ∏ x ∈ a, (z - x⁻¹) := by
  rw [← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro x hx
  have := ha x hx
  field_simp
  ring

/-- The degree cost of reflecting a set of query sites. The two remaining
locators have the same constant term after cancelling their intersection. -/
theorem sign_distance [DecidableEq K] {k : ℕ} (p q : K[X])
    (hp : p.IsMonicOfDegree k) (hq : q.IsMonicOfDegree k)
    (hk : k ≠ 0) (diff : p ≠ q) (s : Finset K) (noZero : 0 ∉ s)
    (origin : p.eval 0 = q.eval 0)
    (queries : ∀ x ∈ s, p.eval x = q.eval x)
    (reflect : ∀ x ∈ s, ∃ a : K,
      p.eval x⁻¹ = a * q.eval x ∧ q.eval x⁻¹ = a * p.eval x) :
    (s ∪ s.image (fun x => x⁻¹)).card + 2 ≤ k := by
  let t := s ∪ s.image (fun x => x⁻¹)
  have no : 0 ∉ t := by simp [t, noZero]
  have he : ∀ x ∈ insert 0 t, (p - q).eval x = 0 := by
    intro x hx
    rw [eval_sub, sub_eq_zero]
    rcases mem_insert.mp hx with rfl | h
    · exact origin
    rcases mem_union.mp h with h | h
    · exact queries x h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    obtain ⟨a, ha, hb⟩ := reflect z hz
    rw [ha, hb, queries z hz]
  have card : (insert 0 t).card ≤ (p - q).natDegree := by
    by_contra! h
    exact diff (sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ he h))
  rw [card_insert_of_notMem no] at card
  change t.card + 2 ≤ k
  have := IsMonicOfDegree.natDegree_sub_lt hk hp hq
  omega

/-- The binomial number of occurrence samples cancels the factorial
weight on a node, leaving one factorial for each part. -/
theorem factorial_split (n u : ℕ) (le : u ≤ n) :
    n.choose u * (u.factorial * (n - u).factorial) = n.factorial := by
  rw [← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial le

/-- The shrinkage coefficient eliminates the unknown squared mean. -/
theorem shrink (r v w : ℝ) (hr : 0 ≤ r) :
    (1 - 1 / (1 + r)) ^ 2 * v + (1 / (1 + r)) ^ 2 * r ^ 2 * (w - v) =
    (r / (1 + r)) ^ 2 * w := by
  have hr' : 0 < 1 + r := by linarith
  field_simp
  ring

/-- Apply Cauchy to all layers together. Groups are replicated according
to their rational layer widths, after clearing a common denominator. -/
theorem layers {ι : Type*} (s : Finset ι) (m x y : ι → ℝ) (a b z : ℝ)
    (nonneg : 0 ≤ z) (mass : ∀ i ∈ s, x i ^ 2 = m i)
    (err : ∑ i ∈ s, y i ^ 2 ≤ z ^ 2 * ∑ i ∈ s, m i)
    (each : ∀ i ∈ s, 2.76 * (m i - 1) ≤ a + b * m i + x i * y i) :
    (2.76 - b - z) * (∑ i ∈ s, m i) ≤ (2.76 + a) * s.card := by
  have mx : (∑ i ∈ s, x i ^ 2) = ∑ i ∈ s, m i := sum_congr rfl mass
  have pos : 0 ≤ ∑ i ∈ s, m i := by rw [← mx]; positivity
  have cs := sum_mul_sq_le_sq_mul_sq s x y
  rw [mx] at cs
  have sq : (∑ i ∈ s, x i * y i) ^ 2 ≤ (z * ∑ i ∈ s, m i) ^ 2 := by
    refine cs.trans ?_
    convert mul_le_mul_of_nonneg_left err pos using 1
    ring
  have bound : (∑ i ∈ s, x i * y i) ≤ z * ∑ i ∈ s, m i :=
    le_of_sq_le_sq sq (mul_nonneg nonneg pos)
  have total := sum_le_sum each
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at total
  linarith

#print axioms reciprocal
#print axioms sign_distance
#print axioms factorial_split
#print axioms shrink
#print axioms layers

end ProximityGap.ListCompressedChords
