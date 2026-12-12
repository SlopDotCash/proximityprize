/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Number of low-degree Hermite equations from determinant degree bounds

Given the sum of discounted degrees of the kernel basis and the total
derivative charge, count the basis vectors below a rational cutoff.
The integer numerator may equal the rational Hermite bound after scaling.
See `hermite-trajectory-rank.md` for the algebraic hypotheses.
-/

namespace ProximityGap.HermiteBudget

open Finset

variable {ι : Type*}

/-- A rank loss of r contributes r copies of the cutoff to the degree budget. -/
theorem affordable (S : Finset ι) (δ : ι → ℕ) {r Z C c L : ℕ} (size : S.card + r = Z)
    (cost : c * (∑ i ∈ S, δ i) + L * r ≤ c * C) (pos : 0 < L) :
    Z - c * C / L ≤ (S.filter fun i => c * δ i < L).card := by
  let T := S.filter fun i => ¬ c * δ i < L
  have high : T.card * L ≤ c * (∑ i ∈ S, δ i) := by
    calc
      _ = ∑ _i ∈ T, L := by simp
      _ ≤ ∑ i ∈ T, c * δ i := sum_le_sum fun i hi =>
        le_of_not_gt (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ S, c * δ i := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := (mul_sum ..).symm
  have bound : T.card + r ≤ c * C / L := by
    rw [Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.mul_comm r]
    exact le_trans (Nat.add_le_add_right high _) cost
  have split : (S.filter fun i => c * δ i < L).card + T.card = S.card :=
    card_filter_add_card_filter_not ..
  omega

/-- Combine the complementary minor and local degree estimates, then
use the weighted derivative bound. All costs are natural numbers. -/
theorem combine {U V M P W E A H D C r c b L : ℕ}
    (complement : V + W = P + M)
    (leading : U ≤ V + E)
    (columns : P + M + E + D ≤ C)
    (orders : A * r ≤ W + H)
    (charge : c * H ≤ c * D + b * r)
    (cutoff : L + b ≤ c * A) :
    c * U + L * r ≤ c * C := by
  have lower : U + A * r + D ≤ C + H := by omega
  have scaled := Nat.mul_le_mul_left c lower
  have upper := Nat.mul_le_mul_right r cutoff
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at scaled upper
  omega

/-- Count basis members for a production profile after supplying the determinant
estimate and the slot-weighted order bound. -/
theorem four (S : Finset ι) (δ : ι → ℕ) {r Z C H m A g h L : ℕ}
    (size : S.card + r = Z)
    (det : (∑ i ∈ S, δ i) + m * A * r ≤ C + H)
    (charge : 6 * H ≤ 5 * (g + 2) * h * r)
    (cutoff : L + 5 * (g + 2) * h ≤ 6 * (m * A)) (pos : 0 < L) :
    Z - 6 * C / L ≤ (S.filter fun i => 6 * δ i < L).card := by
  refine affordable S δ size ?_ pos
  have scaled := Nat.mul_le_mul_left 6 det
  have upper := Nat.mul_le_mul_right r cutoff
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at scaled upper charge
  omega

/-- Rate 1/2, at least 1024410860 small columns for the stated weighted budget. -/
theorem half (S : Finset ι) (δ : ι → ℕ) {r H : ℕ}
    (size : S.card + r = 50822371600969)
    (det : (∑ i ∈ S, δ i) + 2480 * 723197989 * r ≤
      90834015852885212596530261 + H)
    (charge : 6 * H ≤ 5 * (186327078 + 2) * 40 * r) :
    1024410860 ≤ (S.filter fun i => 6 * δ i < 10723920660320).card := by
  have key := four S δ size det charge (L := 10723920660320) (by decide) (by decide)
  exact le_trans (by decide) key

/-- Rate 1/4, at least 5851389339 small columns for the stated weighted budget. -/
theorem quarter (S : Finset ι) (δ : ι → ℕ) {r H : ℕ}
    (size : S.card + r = 157758196461799)
    (det : (∑ i ∈ S, δ i) + 2360 * 474144200 * r ≤
      175602322252747423756581875 + H)
    (charge : 6 * H ≤ 5 * (205708745 + 2) * 34 * r) :
    5851389339 ≤ (S.filter fun i => 6 * δ i < 6678911385010).card := by
  have key := four S δ size det charge (L := 6678911385010) (by decide) (by decide)
  exact le_trans (by decide) key

/-- Rate 1/8, at least 985013304 small columns for the stated weighted budget. -/
theorem eighth (S : Finset ι) (δ : ι → ℕ) {r H : ℕ}
    (size : S.card + r = 532475406081945)
    (det : (∑ i ∈ S, δ i) + 2420 * 310672580 * r ≤
      397980046850288704960276676 + H)
    (charge : 6 * H ≤ 5 * (176454853 + 2) * 30 * r) :
    985013304 ≤ (S.filter fun i => 6 * δ i < 4484497633350).card := by
  have key := four S δ size det charge (L := 4484497633350) (by decide) (by decide)
  exact le_trans (by decide) key

/-- Rate 1/16, at least 33538058277 small columns for the stated weighted budget. -/
theorem sixteenth (S : Finset ι) (δ : ι → ℕ) {r H : ℕ}
    (size : S.card + r = 506988366862941)
    (det : (∑ i ∈ S, δ i) + 1962 * 204297571 * r ≤
      202218363818977021340087957 + H)
    (charge : 6 * H ≤ 5 * (137188708 + 2) * 17 * r) :
    33538058277 ≤ (S.filter fun i => 6 * δ i < 2393329965462).card := by
  have key := four S δ size det charge (L := 2393329965462) (by decide) (by decide)
  exact le_trans (by decide) key

#print axioms affordable
#print axioms combine
#print axioms four
#print axioms half
#print axioms quarter
#print axioms eighth
#print axioms sixteenth

end ProximityGap.HermiteBudget
