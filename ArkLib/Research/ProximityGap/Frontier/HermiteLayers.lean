/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Degree layers for polynomial equations with free contact

A shifted basis vector of degree δ contributes M - δ scalar coefficients
under the strict cutoff M. Count them at successively lower cutoffs.
The geometric input to the last bound is an upper bound on the rank
in each layer from directional derivatives modulo a fixed divisor.
-/

namespace ProximityGap.HermiteLayers

open Finset

variable {ι : Type*}

/-- Number of shifted basis columns below an integral threshold. -/
def below (S : Finset ι) (δ : ι → ℕ) (M : ℕ) : ℕ :=
  (S.filter fun i => δ i < M).card

/-- Lowering the degree cutoff by g drops at most g coefficients per
column which was below the original cutoff. -/
theorem one_step (S : Finset ι) (δ : ι → ℕ) (M g : ℕ) :
    (∑ i ∈ S, (M - δ i)) ≤
      g * below S δ M + ∑ i ∈ S, (M - g - δ i) := by
  have count : g * below S δ M = ∑ i ∈ S, if δ i < M then g else 0 := by
    rw [← sum_filter]
    simp [below, Nat.mul_comm]
  rw [count, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split <;> omega

/-- Count all K strips, retaining the uncharged degree at the bottom. -/
theorem layers (S : Finset ι) (δ : ι → ℕ) (M g K : ℕ) :
    (∑ i ∈ S, (M - δ i)) ≤
      g * (∑ j ∈ range K, below S δ (M - j * g)) +
      ∑ i ∈ S, (M - K * g - δ i) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add, Nat.add_assoc, Nat.succ_mul, ← Nat.sub_sub]
    exact le_trans ih (Nat.add_le_add_left (one_step S δ (M - k * g) g) _)

/-- Combine the strips with a rank bound b_j ≤ z_j + w_j p.
The quantities z_j count possible multiples and w_j count derivative blocks. -/
theorem projected (S : Finset ι) (δ : ι → ℕ) (M g K p : ℕ) (z w : ℕ → ℕ)
    (rank : ∀ j ≤ K, below S δ (M - j * g) ≤ z j + w j * p) :
    (∑ i ∈ S, (M - δ i)) ≤
      g * (∑ j ∈ range K, z j) + (M - K * g) * z K +
      (g * (∑ j ∈ range K, w j) + (M - K * g) * w K) * p := by
  have strips := sum_le_sum (s := range K)
    (fun i hi => rank i (Nat.le_of_lt (mem_range.mp hi)))
  have bottom := one_step S δ (M - K * g) (M - K * g)
  simp only [Nat.sub_self, Nat.zero_sub, sum_const_zero, Nat.add_zero] at bottom
  have key := le_trans (layers S δ M g K)
    (Nat.add_le_add (Nat.mul_le_mul_left g strips)
      (le_trans bottom (Nat.mul_le_mul_left _ (rank K le_rfl))))
  rw [sum_add_distrib, ← sum_mul] at key
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at key ⊢
  omega

/-- A lower bound on free coefficients and a strict test at p₀
force more than p₀ independent classes. -/
theorem lower {T C W p p₀ : ℕ} (height : T ≤ C + W * p)
    (test : C + W * p₀ < T) : p₀ < p := by
  by_contra! bad
  exact (not_lt_of_ge (le_trans height (Nat.add_le_add_left (Nat.mul_le_mul_left W bad) C))) test

/-- An initial shorter interval can have a different bound. Apply
this when the determinant has imposed multiplicity on the list before
the remaining free-contact argument begins. -/
theorem bonus (S : Finset ι) (δ : ι → ℕ) (M g K p a : ℕ) (z w : ℕ → ℕ)
    (top : below S δ (M + a) ≤ z 0 + p)
    (rank : ∀ j ≤ K, below S δ (M - j * g) ≤ z j + w j * p) :
    (∑ i ∈ S, (M + a - δ i)) ≤
      a * z 0 + g * (∑ j ∈ range K, z j) + (M - K * g) * z K +
      (a + g * (∑ j ∈ range K, w j) + (M - K * g) * w K) * p := by
  have first := one_step S δ (M + a) a
  rw [Nat.add_sub_cancel] at first
  have key := le_trans first (Nat.add_le_add (Nat.mul_le_mul_left a top)
    (projected S δ M g K p z w rank))
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at key ⊢
  omega

/-- The three degree tests for common squarefree factors to power 40,
given the lower determinant budget and the strip bounds after aggregation.
The three z-sums and initial counts come from the shifted supports. -/
theorem half (T d w q : ℕ)
    (lo : 90834015852885212596530261 + T ≥ 1787406879477 * 50822371600969)
    (deg : T ≤ 1210944104 * 2966966512692 + 186299093 * 10150784710890 +
      3573416515757 * d)
    (wt : T ≤ 1210944104 * 2416297972317 + 186299093 * 17756233276706 +
      3573416515757 * w)
    (last : T ≤ 1210944104 * 1321634053128 + 186299093 * 7378647652124 +
      3573416515757 * q) :
    211804426 ≤ d ∧ 1904644 ≤ w ∧ 913892260 ≤ q := by
  omega

#print axioms bonus
#print axioms half
#print axioms one_step
#print axioms layers
#print axioms projected
#print axioms lower

end ProximityGap.HermiteLayers
