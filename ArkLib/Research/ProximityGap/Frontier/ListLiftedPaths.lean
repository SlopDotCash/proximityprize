/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Packing paths with common endpoints

Real-coordinate estimates for a graph with an antisymmetric vector on
each edge. The graph here is the multigraph on nonzero residual values.
Only the walk counts, energy inequalities and final arithmetic below are
formalized. The local number field and sampling arguments are separate.
-/

set_option autoImplicit false
namespace ProximityGap.ListLiftedPaths
open Finset

variable {ι κ : Type*}

/-- Convert a bound for the logarithm of twice the hyperbolic cosine
and the mean absolute shift into a squared distance. -/
theorem separate (x m : ℝ)
    (p : 2.76 ≤ 1.172 + 0.0539 * x + |m| / 2) :
    25 < x + 4.9*m^2 := by
  nlinarith [sq_nonneg (|m|-0.95), sq_abs m, sq_nonneg m]

/-- Dispersion of all differences from a single center, in one coordinate. -/
theorem differences (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (x i-x j)^2 ≤
      2 * s.card * ∑ i ∈ s, (x i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  nlinarith [sq_nonneg (∑ i ∈ s, x i)]

/-- The second moment over two oriented edges incident at a common vertex. -/
theorem pairs (s : Finset ι) (t : Finset κ) (x : ι → κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (x i k-x j k)^2 ≤
      2 * s.card * ∑ i ∈ s, ∑ k ∈ t, (x i k)^2 := by
  have h := sum_le_sum (s := t) (fun k _ => differences s (fun i => x i k))
  rw [← mul_sum, sum_comm, sum_comm (s := t)] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- Distinct lifts in a common endpoint cell force energy proportional
to the number of walks after the first one. -/
theorem pack (s : Finset ι) (t : Finset κ) (x : ι → κ → ℝ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 25 ≤ ∑ k ∈ t, (x i k - x j k) ^ 2) :
    25 * ((s.card : ℝ)-1) ≤ 2 * ∑ i ∈ s, ∑ k ∈ t, (x i k)^2 := by
  classical
  rcases s.eq_empty_or_nonempty with h|h
  · norm_num [h]
  have hs : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr h
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((25 : ℝ) - if i = j then 25 else 0) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq]
      rw [sum_congr rfl (g := fun _ => (25 : ℝ)) (fun i hi => ite_eq_left hi)]
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ t, (x i k-x j k)^2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using sep i hi j hj hij
    _ ≤ _ := by linarith [pairs s t x]

/-- A vertex can be counted with incident edge weights in place of
degree. Each squared weight pays for a normalized edge energy. -/
theorem weighted_degree (s : Finset ι) (w cost : ι → ℝ)
    (hw : ∀ i ∈ s, w i ^ 2 = 1 - 4 * cost i / 25) :
    (∑ i ∈ s, w i)^2 ≤ (s.card : ℝ)^2 -
      (4/25) * s.card * ∑ i ∈ s, cost i := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) w
  rw [sum_congr rfl hw, sum_sub_distrib] at h
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← sum_div,
    ← mul_sum] at h
  linarith

/-- Linearizing the square at 13 gives a uniform price for the number
of regions, with a small correction per edge. -/
theorem path_total (s : Finset ι) (t : ι → ℝ) (D W : ℝ)
    (mass : ∑ i ∈ s, t i = 2 * W)
    (bound : ∑ i ∈ s, (t i) ^ 2 ≤ (s.card : ℝ) * (s.card - 1) + D) :
    W - D/52 ≤ 13/4 * (s.card : ℝ) + s.card*(s.card-1 : ℝ)/52 := by
  have h := sum_le_sum (s := s)
    (fun i _ => show 26*t i ≤ (t i)^2+169 by nlinarith [sq_nonneg (t i-13)])
  rw [← mul_sum, mass, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  linarith

/-- The comparisons in both directions and the estimates on retained
levels imply a surplus of exact lifted cycles. -/
theorem cycles (N tail C W D removed : ℝ)
    (lo : 1888 < N + tail + W - D / 48)
    (levels : N + C < 1755) (excess : tail < 66)
    (edges : 0 ≤ D) (graph : W - D / 52 ≤ C + removed) :
    67 < removed := by
  linarith

#print axioms separate
#print axioms differences
#print axioms pairs
#print axioms pack
#print axioms weighted_degree
#print axioms path_total
#print axioms cycles

end ProximityGap.ListLiftedPaths
