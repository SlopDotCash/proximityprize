/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-site cross-ratios and a signed Hasse gap

The first estimate reduces simultaneous cross-ratio constraints to ordinary
point-line incidences. The second sums the rich-projectivity tail at the fifth
falling moment. The projectivity estimate and the external incidence and trace
bounds are inputs to the written argument.
-/

namespace ProximityGap.PaleyFiveSiteGap

open Finset

section
variable {F : Type*} [Field F] [DecidableEq F]

/-- Allowed fifth coordinates after the first three sites go to infinity, zero
and one, and the fourth goes to x. -/
def neighbors (H : Finset F) (x : F) : Finset F :=
  H.filter fun y => y / x ∈ H ∧ (1 - y) / (1 - x) ∈ H

/-- The line parameters are y and z, so that the equation is
y u + (1 - z) v = 1. -/
def incidences (H : Finset F) : Finset ((F × F) × (F × F)) :=
  let R := H.image fun a => a⁻¹
  ((R ×ˢ R) ×ˢ (H ×ˢ H)).filter fun t =>
    t.2.1 * t.1.1 + (1 - t.2.2) * t.1.2 = 1

private def encode (t : Σ _x : F, F × F) : (F × F) × (F × F) :=
  ((t.1 / t.2.1, (1 - t.1) / (1 - t.2.2)), t.2)

/-- Every ordered pair of neighbors supplies a different incidence,
including for pairs based at different fourth coordinates. -/
theorem neighbor_sq (H : Finset F) (h0 : (0 : F) ∉ H) (h1 : (1 : F) ∉ H) :
    ∑ x ∈ H, (neighbors H x).card ^ 2 ≤ (incidences H).card := by
  let S : Finset (Σ _x : F, F × F) := H.sigma fun x => neighbors H x ×ˢ neighbors H x
  have hmap : Set.MapsTo (encode (F := F)) (↑S) (↑(incidences H)) := by
    rintro ⟨x, y, z⟩ ht
    change (⟨x, (y, z)⟩ : Σ _x : F, F × F) ∈ S at ht
    simp only [S, mem_sigma, mem_product, neighbors, mem_filter] at ht
    rcases ht with ⟨_, ⟨hy, hyx, _⟩, hz, _, hzx⟩
    have hy0 : y ≠ 0 := by rintro rfl; exact h0 hy
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact h1 hz)
    change encode ⟨x, (y, z)⟩ ∈ incidences H
    simp only [encode, incidences, mem_filter, mem_product]
    refine ⟨⟨⟨mem_image.mpr ⟨_, hyx, inv_div _ _⟩,
      mem_image.mpr ⟨_, hzx, inv_div _ _⟩⟩, hy, hz⟩, ?_⟩
    rw [mul_div_cancel₀ _ hy0, mul_div_cancel₀ _ hz1]
    ring
  have hinj : Set.InjOn (encode (F := F)) (↑S) := by
    rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ _ he
    change (⟨x, (y, z)⟩ : Σ _x : F, F × F) ∈ S at ht
    have hy : y ∈ H :=
      (mem_filter.mp (mem_product.mp (mem_sigma.mp ht).2).1).1
    have hy0 : y ≠ 0 := by rintro rfl; exact h0 hy
    simp only [encode, Prod.mk.injEq] at he
    rcases he with ⟨⟨hx, _⟩, rfl, rfl⟩
    have hxx : x = x' := (div_left_inj₀ hy0).mp hx
    subst x'
    rfl
  have hc := card_le_card_of_injOn (encode (F := F)) hmap hinj
  simpa only [S, card_sigma, card_product, sq] using hc

theorem pairs_sq (H : Finset F) (h0 : (0 : F) ∉ H) (h1 : (1 : F) ∉ H) :
    (∑ x ∈ H, ((neighbors H x).card : ℝ)) ^ 2 ≤
      (H.card : ℝ) * (incidences H).card := by
  refine (sq_sum_le_card_mul_sum_sq (s := H)
    (f := fun x => ((neighbors H x).card : ℝ))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast neighbor_sq H h0 h1

end

section
variable {ι : Type*} [Fintype ι]

private theorem low (k : ℕ) :
    (min k 140).descFactorial 5 ≤ 19600 * k.descFactorial 3 := by
  let j := min k 140
  have h : j ≤ 140 := min_le_right _ _
  rw [Nat.descFactorial_succ _ 4, Nat.descFactorial_succ _ 3, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul (show j - 4 ≤ 140 by omega)
      (show j - 3 ≤ 140 by omega)).trans (by decide))
    (Nat.descFactorial_le 3 (min_le_left k 140))

private theorem increment (j k : ℕ) :
    ((min k (j + 1)).descFactorial 5 : ℝ) ≤
      ((min k j).descFactorial 5 : ℝ) +
      (if j < k then 5 * ((j : ℝ) + 1) ^ 4 else 0) := by
  by_cases h : j < k
  · rw [ite_eq_left h, min_eq_right h, min_eq_right h.le]
    have ht : (j + 1).descFactorial 5 ≤ j.descFactorial 5 + 5 * (j + 1) ^ 4 := by
      rw [Nat.succ_descFactorial_succ j 4, Nat.descFactorial_succ j 4]
      calc
        _ ≤ (j - 4 + 5) * j.descFactorial 4 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add le_rfl
            (Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow j 4).trans
              (Nat.pow_le_pow_left (Nat.le_succ j) 4)))
    exact_mod_cast ht
  · have hk := le_of_not_gt h
    rw [ite_eq_right h, min_eq_left hk, min_eq_left (hk.trans (Nat.le_succ _)), add_zero]

/-- Fifth factorial moment, with the logarithmic cost left as a harmonic sum. -/
theorem fifth_tail (m : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ m)
    (ht : ∑ i, ((k i).descFactorial 3 : ℝ) ≤ (m : ℝ) ^ 6)
    (hl : ∀ j : ℕ, 140 ≤ j → j < m →
      ((j : ℝ) + 1) ^ 5 * (univ.filter fun i => j < k i).card ≤
        4375 * (m : ℝ) ^ 6) :
    ∑ i, ((k i).descFactorial 5 : ℝ) ≤
      19600 * (m : ℝ) ^ 6 + 21875 * (m : ℝ) ^ 6 *
        ∑ j ∈ range m, 1 / ((j : ℝ) + 1) := by
  have base : ∑ i, ((min (k i) 140).descFactorial 5 : ℝ) ≤ 19600 * (m : ℝ) ^ 6 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 19600))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact_mod_cast low (k i)
  by_cases hm : m ≤ 140
  · simp_rw [min_eq_left ((hk _).trans hm)] at base
    exact base.trans (le_add_of_nonneg_right (by positivity))
  have partial_sum (j : ℕ) (hj : 140 ≤ j) (hj' : j ≤ m) :
      ∑ i, ((min (k i) j).descFactorial 5 : ℝ) ≤
        19600 * (m : ℝ) ^ 6 + 21875 * (m : ℝ) ^ 6 *
          ∑ t ∈ range j, 1 / ((t : ℝ) + 1) := by
    induction j, hj using Nat.le_induction with
    | base => exact base.trans (le_add_of_nonneg_right (by positivity))
    | succ j hj ih =>
      have h : 5 * ((j : ℝ) + 1) ^ 4 * (univ.filter fun i => j < k i).card ≤
          21875 * (m : ℝ) ^ 6 * (1 / ((j : ℝ) + 1)) := by
        have hjp : 0 < (j : ℝ) + 1 := by positivity
        field_simp
        linarith only [hl j hj hj']
      have hi := sum_le_sum (s := (univ : Finset ι)) fun i _ => increment j (k i)
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (5 * _)] at hi
      rw [sum_range_succ, mul_add, ← add_assoc]
      exact hi.trans (add_le_add (ih (by omega)) h)
  have h := partial_sum m (by omega) le_rfl
  simp_rw [min_eq_left (hk _)] at h
  exact h

end

#print axioms neighbor_sq
#print axioms pairs_sq
#print axioms fifth_tail

end ProximityGap.PaleyFiveSiteGap
