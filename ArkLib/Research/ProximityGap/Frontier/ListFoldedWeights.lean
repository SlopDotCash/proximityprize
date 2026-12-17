/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Weighted degree prefixes for a rotation of short order

For an affine family of messages, the leading degrees of its differences
can repeat modulo the rotation order. The least degree in each residue
can pay for all later occurrences. This file formalizes the count from
prefix ranks, including the allowance for erasures and the density step.
-/

set_option autoImplicit false
namespace ProximityGap.ListFoldedWeights
open Finset

/-- The s-column determinant is impossible when enough windows succeed.
The same erasure allowance occurs in the score and in the row count. -/
theorem rank_cap (n k s t b : ℚ) (hb : 0 ≤ b)
    (gap : n - t < s * (t - k + 1))
    (det : (s + 1) * (t + b) - n - s * b ≤ s * (k - 1)) : False := by
  nlinarith

/-- A single price pays the first term and every possible later term for
this residue. Here a is the largest degree in this block. -/
theorem one_residue (n t b a d w tail actual : ℚ)
    (hw : 0 ≤ w) (hd : d ≤ a) (hb : b ≤ n - t) (h : 0 ≤ b)
    (cost : actual ≤ w + tail) (pos : 0 ≤ 1 + tail)
    (price : (t - a) * w = (n - t) * (1 + tail)) :
    (n - t - b) * (1 + actual) ≤ w * (n - b - d) := by
  nlinarith only [price, mul_nonneg h pos, mul_nonneg hw (sub_nonneg.mpr hd),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr cost)]

/-- Adjacent prices are increasing when one moves toward the low degrees. -/
theorem weight_order (n t a h w v tail : ℚ) (ht : a < t)
    (room : t + h ≤ n) (hv : 0 ≤ v)
    (high : (t - (a + h)) * v = (n - t) * (1 + tail))
    (low : (t - a) * w = (n - t) * (1 + v + tail)) : v ≤ w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  nlinarith only [high, low, mul_nonneg hv (sub_nonneg.mpr room)]

/-- The sum of the block prices telescopes to a product. -/
theorem price_step (n t a w tail : ℚ) (ht : a < t)
    (price : (t - a) * w = (n - t) * (1 + tail)) :
    1 + w + tail = (n - a) / (t - a) * (1 + tail) := by
  field_simp [ne_of_gt (sub_pos.mpr ht)]
  linarith

variable {ι ρ : Type*} [Fintype ι]

/-- Sum the prefix inequalities with the successive price differences.
The function before counts pivots, after counts pivots left in each
matching sublist. A representative contributes from its first block on. -/
theorem weighted_drop (layers : Finset ℕ) (reps : Finset ρ)
    (price before : ℕ → ℚ) (after : ι → ℕ → ℚ) (block : ρ → ℕ)
    (weight credit : ρ → ℚ)
    (nonneg : ∀ j ∈ layers, 0 ≤ price j)
    (tel : ∀ p ∈ reps, ∑ j ∈ layers, (if block p ≤ j then price j else 0) = weight p)
    (rank_bound : ∀ j ∈ layers,
      ∑ p ∈ reps, (if block p ≤ j then credit p else 0) ≤
        ∑ x, (before j - after x j)) :
    ∑ p ∈ reps, weight p * credit p ≤
      ∑ x, ((∑ j ∈ layers, price j * before j) -
        ∑ j ∈ layers, price j * after x j) := by
  calc
    _ = ∑ j ∈ layers, price j * ∑ p ∈ reps, (if block p ≤ j then credit p else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm (s := layers)]
      apply sum_congr rfl
      intro p hp
      rw [← tel p hp, sum_mul]
      apply sum_congr rfl
      intro j _
      split <;> simp
    _ ≤ ∑ j ∈ layers, price j * ∑ x, (before j - after x j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (rank_bound j hj) (nonneg j hj)
    _ = _ := by
      simp_rw [mul_sum, mul_sub]
      rw [sum_comm (s := layers)]
      simp_rw [sum_sub_distrib]

/-- Combining over the occupied residues charges the constant just once. -/
theorem total_charge (reps : Finset ρ) (w credit cost : ρ → ℚ) (rate : ℚ)
    (ne : reps.Nonempty) (pos : 0 ≤ rate)
    (each : ∀ p ∈ reps, rate * (1 + cost p) ≤ w p * credit p) :
    rate * (1 + ∑ p ∈ reps, cost p) ≤ ∑ p ∈ reps, w p * credit p := by
  have one : (1 : ℚ) ≤ reps.card := by exact_mod_cast (show 1 ≤ reps.card from card_pos.mpr ne)
  refine le_trans ?_ (sum_le_sum each)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (by linarith) pos

omit [Fintype ι] in
/-- In an inclusion-minimal sublist of maximal density above one, at
least one matching sublist is proper. Its density inequality is strict. -/
theorem density (a : Finset ι) (n t b m c ratio : ℚ)
    (count cap : ι → ℚ) (size : (a.card : ℚ) = n) (pos : 0 < ratio)
    (scale : m = ratio * c)
    (score : (t + b) * m ≤ ∑ x ∈ a, count x)
    (drop : (n - t - b) * c ≤ ∑ x ∈ a, (c - cap x))
    (maximal : ∀ x ∈ a, count x ≤ ratio * cap x)
    (proper : ∃ x ∈ a, count x < ratio * cap x) : False := by
  have strict := sum_lt_sum maximal proper
  rw [← mul_sum] at strict
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, size] at drop
  rw [scale] at score
  nlinarith only [strict, score, mul_le_mul_of_nonneg_left drop pos.le]

#print axioms rank_cap
#print axioms one_residue
#print axioms weight_order
#print axioms price_step
#print axioms weighted_drop
#print axioms total_charge
#print axioms density
end ProximityGap.ListFoldedWeights
