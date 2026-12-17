/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListOctetMoments

/-!
# Distinct predictions from six freely moving odd labels

Bound the number of field coincidences by total energy. The estimate
is applied after discarding repeated complex products. It requires no
pointwise upper bound on the energy of a product.
-/

set_option autoImplicit false
namespace ProximityGap.ListSixChords
open Finset

variable {ι α : Type*}

/-- Sum of squared energies required within one group of distinct lifts. -/
theorem bin_energy (s : Finset α) (t : Finset ι) (a : α → ι → ℤ)
    (ne : s.Nonempty)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 244 < ∑ i ∈ t, (a x i - a y i) ^ 2) :
    122 * ((s.card : ℤ) - 1) ≤ ∑ x ∈ s, ∑ i ∈ t, a x i ^ 2 := by
  classical
  have pos : 0 < (s.card : ℤ) := by exact_mod_cast card_pos.mpr ne
  have comp : (s.card : ℤ) * ((s.card : ℤ) * 244 - 244) ≤
      2 * s.card * (∑ x ∈ s, ∑ i ∈ t, a x i ^ 2) := by
    calc
      _ = ∑ _x ∈ s, ((s.card : ℤ) * 244 - 244) := by simp [mul_sub]
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ t, (a x i - a y i) ^ 2 := by
        apply sum_le_sum
        intro x hx
        calc
          _ = ∑ y ∈ s, (244 - if y = x then (244 : ℤ) else 0) := by
            simp [sum_sub_distrib, hx]
          _ ≤ _ := by
            apply sum_le_sum
            intro y hy
            by_cases e : y = x
            · simp [e]
            · simpa [e] using (sep x hx y hy (Ne.symm e)).le
      _ = ∑ i ∈ t, ∑ x ∈ s, ∑ y ∈ s, (a x i - a y i) ^ 2 := by
        rw [sum_comm (s := t)]
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ ≤ ∑ i ∈ t, 2 * (s.card : ℤ) * ∑ x ∈ s, a x i ^ 2 :=
        sum_le_sum fun i _ => ListOctetMoments.centroid s (fun x => a x i)
      _ = _ := by rw [← mul_sum, sum_comm]
  apply le_of_mul_le_mul_left _ pos
  nlinarith

/-- Removing duplicates costs at most half the number of ordered collisions. -/
theorem deduplicate (s : Finset α) (mult : α → ℤ)
    (pos : ∀ i ∈ s, 1 ≤ mult i)
    (few : 13 * (∑ i ∈ s, mult i * (mult i - 1)) ≤ 2 * ∑ i ∈ s, mult i) :
    12 * (∑ i ∈ s, mult i) ≤ 13 * s.card := by
  have step (i : α) (hi : i ∈ s) : 2 * (mult i - 1) ≤ mult i * (mult i - 1) := by
    have := pos i hi
    by_cases e : mult i = 1
    · simp [e]
    · exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have both := sum_le_sum step
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at both
  linarith

/-- The counts of six-label selections and potential nonempty flip sets. -/
theorem choice_count :
    Nat.choose 31 6 * 4 ^ 6 = 3015806976 ∧
    ((Nat.choose 6 4 + Nat.choose 6 6) * 13 = 2 * ((31 - 5) * 4)) := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 6 ≤ 31)]
  decide +kernel

/-- The energy comparison forces more than twice the number of sites in
one query fibre, for some one of the 128 possible exponent sums. -/
theorem many_predictions (s : Finset α) (mult cost : α → ℤ)
    (reps : 12 * (3015806976 : ℤ) ≤ 13 * ∑ i ∈ s, mult i)
    (energy : ∑ i ∈ s, cost i ≤ 64 * 3015806976)
    (separated : ∀ i ∈ s, 122 * (mult i - 1) ≤ cost i)
    (price : ℤ) (maximum : (s.card : ℤ) ≤ 128 * price) :
    9388744 ≤ price := by
  have total := sum_le_sum separated
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at total
  omega

/-- Reflecting two of three entries in their prescribed sum forces the
third to represent a forbidden label. -/
theorem two_reflections (a b c D : ℤ) (total : (a + b + c - D) % 256 = 0)
    (same : (D - a + (D - b) + c - D) % 256 = 0) :
    c % 128 = 0 := by
  omega

/-- If the sum is odd, reflecting one entry or all three changes parity. -/
theorem odd_reflections (a b c D : ℤ) (total : (a + b + c - D) % 256 = 0)
    (odd : D % 2 = 1) :
    (D - a + b + c - D) % 256 ≠ 0 ∧
    (D - a + (D - b) + (D - c) - D) % 256 ≠ 0 := by
  omega

/-- Numerical margins for the triangular construction. The first bound
allows a fresh triple to be chosen after changing one core orientation. -/
theorem exchange_count :
    194 * (194 - 62 - 2 - 2 - 4) > (6 * 221 : ℕ) ∧
    12 ^ 2 < (244 : ℕ) ∧ 75 + 60 ≥ (127 : ℕ) ∧
    191 + 30 = (221 : ℕ) := by
  decide

#print axioms bin_energy
#print axioms deduplicate
#print axioms choice_count
#print axioms many_predictions
#print axioms two_reflections
#print axioms odd_reflections
#print axioms exchange_count
end ProximityGap.ListSixChords
