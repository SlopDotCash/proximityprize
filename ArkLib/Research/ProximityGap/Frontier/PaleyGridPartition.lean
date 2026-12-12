/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite bounds for partitioning a locator grid

We record the incidence and conditioning inequalities used to split a
random support into independent products, and the loss on recombination.
-/

namespace ProximityGap.PaleyGridPartition

open Finset

/-- Optimizing the incidence surplus after scaling the line variable. -/
theorem surplus (u : ℝ) (hu : 0 ≤ u) : 3*u^2 - u^3 ≤ 4 := by
  linarith [mul_nonneg (sq_nonneg (u-2)) (show 0 ≤ u+1 by linarith)]

/-- Cap the number of partners per anchor and charge the excess to the line. -/
theorem clipped (i j t : ℝ) : 4*i*(j-t) ≤ (i+j-t)^2 := by
  nlinarith [sq_nonneg (i-j+t)]

/-- Remove occupancies below the integration cutoff using ordered pairs. -/
theorem cubic (k : ℝ) (hk : 2 ≤ k) :
    k^3 ≤ 18*k*(k-1) + (max (k-3) 0)^3 := by
  rcases le_total 3 k with h | h
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg (k-2)]
  · rw [max_eq_right (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg k)
    nlinarith [sq_nonneg (k-2)]

/-- If all but exceptional partitions give a product event with probability
at most a times the baseline, its conditional bad mass has two terms. -/
theorem conditioning (b r u a q m : ℝ) (hq : 0 < q) (hm : 0 < m)
    (hb : 0 ≤ b) (h : b*q ≤ a*r/m + u) (hl : 0.999/m ≤ q) :
    0.999*b ≤ a*r + m*u := by
  have h1 := (div_le_iff₀ hm).mp hl
  have h2 := (le_div_iff₀ hm).mp (show b*q-u ≤ a*r/m by linarith)
  linarith [mul_le_mul_of_nonneg_left h1 hb]

/-- Apply the block operator bound inside each mixture component. Here u is
the product of the two conditional input lengths, k is the signed output,
and d bounds the conditional norm. -/
theorem mixture {ι : Type*} [Fintype ι] (w u k d : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, k i ^ 2 ≤ d i ^ 2 * u i ^ 2)
    (hu : ∑ i, w i * u i ^ 2 ≤ 1) :
    (∑ i, w i * k i)^2 ≤ ∑ i, w i * d i ^ 2 := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i => w i * k i) (f := fun i => w i * d i ^ 2) (g := fun i => w i * u i ^ 2)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg (w i))).trans_eq (by ring))
  exact h.trans (mul_le_of_le_one_right
    (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) hu)

/-- Two independent choices of partition, each costing at most one percent. -/
theorem recombination : (0.73 : ℝ)^2 + 2 * 0.01 < (3 / 4 : ℝ)^2 := by
  norm_num

/-- Uniform distinct-label count in the exact period case. -/
theorem full_coset (n : ℕ) (h : (2^30-1)^2+1 ≤ n) :
    1152921502459363330 ≤ n := by
  omega

#print axioms surplus
#print axioms clipped
#print axioms cubic
#print axioms conditioning
#print axioms mixture
#print axioms recombination
#print axioms full_coset

end ProximityGap.PaleyGridPartition
