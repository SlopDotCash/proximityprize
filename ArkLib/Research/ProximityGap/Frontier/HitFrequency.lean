/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Concentration on sites of high contact

The incidence columns record chosen agreements. A bound on pair intersections
gives a second moment. Centering the columns at half the population controls
the excess of hits over misses on an arbitrary fixed subset of the sites.
All inequalities use integer counts, without rounding frequencies.
-/

namespace ProximityGap.HitFrequency

open Finset

variable {α β : Type*}

/-- Pair intersections cost at most D, with an additional allowance on the diagonal. -/
theorem col_moment [DecidableEq α] (words : Finset α) (sites : Finset β)
    (v : α → β → ℤ) (D gap : ℤ)
    (bound : ∀ a ∈ words, ∀ b ∈ words,
      ∑ i ∈ sites, v a i * v b i ≤ D + if b = a then gap else 0) :
    ∑ i ∈ sites, (∑ a ∈ words, v a i) ^ 2 ≤
      (words.card : ℤ) * ((words.card : ℤ) * D + gap) := by
  calc
    _ = ∑ a ∈ words, ∑ b ∈ words, ∑ i ∈ sites, v a i * v b i := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ a ∈ words, ∑ b ∈ words, (D + if b = a then gap else 0) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => bound a ha b hb
    _ = ∑ _a ∈ words, ((words.card : ℤ) * D + gap) := by
      refine sum_congr rfl fun a ha => ?_
      simp [sum_add_distrib, ha]
    _ = _ := by simp

/-- A site in the specified set contributes once for each hit and
minus once for each miss. Other sites contribute zero. -/
def excess (high : β → Bool) (c : β → ℤ) (L : ℤ) (i : β) : ℤ :=
  if high i then 2 * c i - L else 0

/-- Sharp centered second-moment inequality for any selected sites. -/
theorem centered (sites : Finset β) (high : β → Bool) (c : β → ℤ) (L : ℤ) :
    (2 * (∑ i ∈ sites, excess high c L i) - 2 * (∑ i ∈ sites, c i) +
      (sites.card : ℤ) * L) ^ 2 ≤
    (sites.card : ℤ) * (4 * (∑ i ∈ sites, c i ^ 2) -
      4 * L * (∑ i ∈ sites, c i) + (sites.card : ℤ) * L ^ 2) := by
  let g := fun i => 2 * excess high c L i - 2 * c i + L
  have hs : ∑ i ∈ sites, g i =
      2 * (∑ i ∈ sites, excess high c L i) - 2 * (∑ i ∈ sites, c i) +
        (sites.card : ℤ) * L := by
    simp [g, sum_add_distrib, sum_sub_distrib, mul_sum]
  have hq : ∑ i ∈ sites, g i ^ 2 =
      4 * (∑ i ∈ sites, c i ^ 2) - 4 * L * (∑ i ∈ sites, c i) +
        (sites.card : ℤ) * L ^ 2 := by
    calc
      _ = ∑ i ∈ sites, (4 * c i ^ 2 - 4 * L * c i + L ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        unfold g excess
        split <;> ring
      _ = _ := by simp [sum_add_distrib, sum_sub_distrib, mul_sum]
  rw [← hs, ← hq]
  exact sq_sum_le_card_mul_sum_sq

#print axioms col_moment
#print axioms centered

end ProximityGap.HitFrequency
