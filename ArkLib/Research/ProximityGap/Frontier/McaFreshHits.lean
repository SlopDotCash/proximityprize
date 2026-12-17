/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Fresh hits outside rich cores

A label on a core of size at most t - 2 must hit at least two other sites.
Double counting first all fresh hits and then just those assigned to the
other heads saves half the uncovered population per deficient head.
See [the moving-center proof](../../../../docs/research/proximity-gap/mca-moving-center.md).
-/

set_option autoImplicit false

namespace ProximityGap.McaFreshHits
open Finset

variable {X A B : Type*}

/-- Count incidences of each label over the two site classes. -/
theorem demand (c u : Finset X) (s : Finset A) (w : A → X → ℕ) (k : ℕ)
    (h : ∀ a ∈ s, k ≤ (∑ x ∈ c, w a x) + ∑ x ∈ u, w a x) :
    s.card * k ≤ (∑ x ∈ c, ∑ a ∈ s, w a x) + ∑ x ∈ u, ∑ a ∈ s, w a x := by
  have hs := sum_le_sum h
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, sum_comm,
    sum_comm (s := s) (t := u)] at hs
  exact hs

/-- The total count and the count excluding deficient heads give two
independent bounds. The uncovered sites can be charged for at most
one fresh hit per head. -/
theorem two_counts (c u : Finset X) (s : Finset A) (t : Finset B)
    (w : A → X → ℕ) (v : B → X → ℕ) (j m : ℕ)
    (hs : ∀ a ∈ s, 2 ≤ (∑ x ∈ c, w a x) + ∑ x ∈ u, w a x)
    (ht : ∀ b ∈ t, 1 ≤ (∑ x ∈ c, v b x) + ∑ x ∈ u, v b x)
    (hc : ∀ x ∈ c, (∑ a ∈ s, w a x) + (∑ b ∈ t, v b x) ≤ 1)
    (hu : ∀ x ∈ u, (∑ a ∈ s, w a x) + (∑ b ∈ t, v b x) ≤ j)
    (hm : ∀ x ∈ u, (∑ b ∈ t, v b x) + m ≤ j) :
    s.card * 2 + t.card ≤ c.card + u.card * j ∧
    t.card + u.card * m ≤ c.card + u.card * j := by
  have hd := demand c u s w 2 hs
  have he := demand c u t v 1 ht
  have hf := sum_le_sum hc
  have hg := sum_le_sum hu
  have hh := sum_le_sum hm
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at hf
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at hg
  rw [sum_add_distrib, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at hh
  rw [Nat.mul_one] at he
  constructor <;> omega

/-- Allow an upper estimate O for the actual number o of uncovered sites.
For m deficient heads this saves the ceiling of m * O / 2. -/
theorem saving {a b n j o O m : ℕ} (hj : 2 + m ≤ 2 * j) (ho : o ≤ O)
    (h₁ : a * 2 + b + o ≤ n + o * j) (h₂ : b + o * m + o ≤ n + o * j) :
    a + b + (O * m + 1) / 2 ≤ n + O * (j - 1) := by
  have step := Nat.mul_le_mul_left (O - o) hj
  rw [Nat.mul_add, Nat.mul_left_comm (O - o) 2 j,
    Nat.sub_mul, Nat.sub_mul, Nat.sub_mul] at step
  have := Nat.mul_le_mul_right m ho
  have := Nat.mul_le_mul_right j ho
  have := Nat.le_mul_of_pos_right O (show 0 < j by omega)
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- With one deficient head, even odd O saves the rounded-up half. -/
theorem one_deficient (c u : Finset X) (s : Finset A) (t : Finset B)
    (w : A → X → ℕ) (v : B → X → ℕ) (j O : ℕ) (hj : 2 ≤ j) (ho : u.card ≤ O)
    (hs : ∀ a ∈ s, 2 ≤ (∑ x ∈ c, w a x) + ∑ x ∈ u, w a x)
    (ht : ∀ b ∈ t, 1 ≤ (∑ x ∈ c, v b x) + ∑ x ∈ u, v b x)
    (hc : ∀ x ∈ c, (∑ a ∈ s, w a x) + (∑ b ∈ t, v b x) ≤ 1)
    (hu : ∀ x ∈ u, (∑ a ∈ s, w a x) + (∑ b ∈ t, v b x) ≤ j)
    (hm : ∀ x ∈ u, (∑ b ∈ t, v b x) + 1 ≤ j) :
    s.card + t.card + (O + 1) / 2 ≤ c.card + u.card + O * (j - 1) := by
  obtain ⟨ha, hb⟩ := two_counts c u s t w v j 1 hs ht hc hu hm
  simpa only [Nat.mul_one] using saving (a := s.card) (b := t.card)
    (n := c.card + u.card) (j := j) (m := 1) (by omega) ho (by omega) (by omega)

#print axioms one_deficient

end ProximityGap.McaFreshHits
