/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Reciprocal charges for arbitrary blocks

The paired direction inequality, simultaneous incidence constraint,
orthogonality of the supports at higher levels and final tangent bound.
The combinatorial projections and numerical certificate are in the
accompanying note.
-/

set_option autoImplicit false
namespace ProximityGap.ListBlockPencils
open Finset

/-- Pairing two different classes cannot save more than the
individual reciprocal allowances. -/
theorem paired_charge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a/(1+a) + b/(1+b) ≤ a/(1+b) + b/(1+a) := by
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < 1+b := by linarith
  field_simp
  nlinarith [sq_nonneg (a-b)]

/-- The two expressions for the weighted incidence mass, at the
parameter where the sum of the line weights equals the parameter. -/
theorem weighted_mass {ι : Type*} (lines : Finset ι) (b w : ι → ℝ) (c : ℝ)
    (weight : ∀ i ∈ lines, (b i - 1) * w i = max (b i - c) 0)
    (large : ∀ i ∈ lines, 1 < b i) (total : ∑ i ∈ lines, w i = c) :
    ∑ i ∈ lines, b i*w i = c^2 + ∑ i ∈ lines, (b i-1)*w i^2 := by
  have eqn (i : ι) (hi : i ∈ lines) :
      b i*w i = c*w i + (b i-1)*w i^2 := by
    have h := weight i hi
    rcases le_total c (b i) with h' | h'
    · rw [max_eq_left (by linarith)] at h
      linear_combination -(w i) * h
    · rw [max_eq_right (by linarith)] at h
      have zero := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (large i hi).ne')
      simp [zero]
  calc
    _ = ∑ i ∈ lines, (c*w i + (b i-1)*w i^2) := sum_congr rfl eqn
    _ = _ := by rw [sum_add_distrib, ← mul_sum, total, sq]

/-- Pairwise intersection at most one and Cauchy give a single
constraint on all the pencil sizes. -/
theorem incidence_cap (n c v mass : ℝ)
    (hn : 0 ≤ n) (eqn : mass = c ^ 2 + v)
    (cauchy : mass ^ 2 ≤ n * (c ^ 2 + v)) : c^2+v ≤ n := by
  by_contra! h
  nlinarith [mul_pos (show 0 < mass by linarith) (show 0 < mass-n by linarith)]

/-- Distinct lines cannot share an observation at any level above one. -/
theorem higher_level {ι : Type*} [DecidableEq ι] (l m j : Finset ι)
    (inter : (l ∩ m).card ≤ 1) (high : 2 ≤ j.card)
    (sub : j ⊆ l) : ¬ j ⊆ m := by
  intro sub'
  have h := card_le_card (subset_inter sub sub')
  omega

/-- The uniform conditional mean estimate after averaging the
two geometric inequalities. -/
theorem tangent_cap (mean variance bound actual t : ℝ) (ht : 0 < t)
    (var : variance ≤ bound) (loss : (actual - mean) ^ 2 ≤ 7.765 * variance)
    (cert : mean + (t + 7.765 * bound / t) / 2 ≤ 1699) : actual ≤ 1699 := by
  have aux : 2*(actual-mean) ≤ t+7.765*bound/t := by
    have h : 2*(actual-mean)-t ≤ 7.765*bound/t := by
      rw [le_div_iff₀ ht]
      nlinarith [sq_nonneg (actual-mean-t)]
    linarith
  linarith

/-- Population of the family is already impossible at the exact
minimum production budget. -/
theorem population_cap (size : ℝ)
    (ineq : (33 * 221 / 2 + 1 - 1699) * size ≤ Nat.choose 254 33) :
    size < 154095187621958656428822154526901524485 := by
  have h : Nat.choose 254 33 < 1948 * 154095187621958656428822154526901524485 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have h' : (Nat.choose 254 33 : ℝ) < 1948 * 154095187621958656428822154526901524485 := by
    exact_mod_cast h
  linarith

#print axioms paired_charge
#print axioms weighted_mass
#print axioms incidence_cap
#print axioms higher_level
#print axioms tangent_cap
#print axioms population_cap
end ProximityGap.ListBlockPencils
