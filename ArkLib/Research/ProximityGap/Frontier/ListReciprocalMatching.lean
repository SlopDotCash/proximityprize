/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Charging shared cores and sampling disjoint exchanges

A selector pays the reciprocal multiplicity of each core. In an ordered
matching of deleted pairs the cost can be tested by a product of weights.
The upper bound needs only a bound on the number of completions of the
matching for a fixed residual. This file proves the counting inequalities.
The rational-function hypotheses giving these inputs are separate.
-/

set_option autoImplicit false

namespace ProximityGap.ListReciprocalMatching

open Finset

variable {A Q I : Type*}

/-- Every nonempty fibre pays exactly one unit when charged at reciprocal
multiplicity. The source indexes selector and deleted-pair incidences. -/
theorem reciprocal_charge [DecidableEq I] (S : Finset A) (U : Finset I) (core : A → I)
    (into : ∀ a ∈ S, core a ∈ U) :
    (∑ a ∈ S, ((S.filter (fun b => core b = core a)).card : ℝ)⁻¹) ≤ U.card := by
  rw [← sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ _i ∈ U, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      let P := S.filter fun a => core a = i
      calc
        _ = ∑ _a ∈ P, (P.card : ℝ)⁻¹ := by
          apply sum_congr rfl
          intro a ha
          rw [(mem_filter.mp ha).2]
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul]
          by_cases h : P.card = 0
          · simp [h]
          · exact le_of_eq (mul_inv_cancel₀ (by exact_mod_cast h))
    _ = _ := by simp

/-- Discarding the disjointness restriction only increases the mass. Each
ordered tuple has at most C preimages among the marked selectors. -/
theorem tuple_mass [DecidableEq Q] {m : ℕ} (S : Finset A) (U : Finset Q)
    (pair : A → Fin m → Q) (w : Q → ℝ) (C : ℕ)
    (into : ∀ a ∈ S, ∀ i, pair a i ∈ U)
    (nonneg : ∀ q ∈ U, 0 ≤ w q)
    (cap : ∀ p : Fin m → Q, (S.filter fun a => pair a = p).card ≤ C) :
    (∑ a ∈ S, ∏ i, w (pair a i)) ≤ C * (∑ q ∈ U, w q) ^ m := by
  have hm : ∀ a ∈ S, pair a ∈ Fintype.piFinset (fun _i : Fin m => U) := by
    intro a ha
    exact Fintype.mem_piFinset.mpr (into a ha)
  rw [← sum_fiberwise_of_maps_to hm, sum_pow', mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' : ∀ i, p i ∈ U := Fintype.mem_piFinset.mp hp
  calc
    _ = ∑ _a ∈ S.filter (fun a => pair a = p), ∏ i, w (p i) := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap p)
        (prod_nonneg fun i _ => nonneg _ (hp' i))

/-- The tangent to the exponential yields a linear credit in the total
cost, with no uniformity assumption about individual markings. -/
theorem matching_credit [DecidableEq Q] {m : ℕ} (S : Finset A) (U : Finset Q)
    (pair : A → Fin m → Q) (cost : A → Fin m → ℝ) (w : Q → ℝ)
    (C : ℕ) (t u : ℝ)
    (into : ∀ a ∈ S, ∀ i, pair a i ∈ U)
    (nonneg : ∀ q ∈ U, 0 ≤ w q)
    (cap : ∀ p : Fin m → Q, (S.filter fun a => pair a = p).card ≤ C)
    (local_bound : ∀ a ∈ S, ∀ i, Real.exp (-t * cost a i) ≤ w (pair a i)) :
    (S.card : ℝ) * (1 + m * t * u) - t * (∑ a ∈ S, ∑ i, cost a i) ≤
      Real.exp (m * t * u) * (C * (∑ q ∈ U, w q) ^ m) := by
  calc
    _ = ∑ a ∈ S, ((m * t * u + ∑ i, -t * cost a i) + 1) := by
      simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ a ∈ S, Real.exp (m * t * u) * ∏ i, w (pair a i) := by
      refine sum_le_sum fun a ha => ?_
      refine (Real.add_one_le_exp _).trans ?_
      rw [Real.exp_add, Real.exp_sum]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => local_bound a ha i))
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tuple_mass S U pair w C into nonneg cap)
        (Real.exp_pos _).le

#print axioms reciprocal_charge
#print axioms tuple_mass
#print axioms matching_credit

end ProximityGap.ListReciprocalMatching
