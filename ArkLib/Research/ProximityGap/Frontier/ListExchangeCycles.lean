/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# From a product multiplicity bound to cross-level exchanges

The product moment controls the total square-root weight of the product
classes. Weighting each deleted pair by the reciprocal square root of its
class size then charges all exchanges with the same gained pair together.
These inequalities are independent of the proof of the exterior level bounds.
-/

set_option autoImplicit false
namespace ProximityGap.ListExchangeCycles
open Finset

variable {ι : Type*}

/-- Two applications of Cauchy give interpolation at exponent one. -/
theorem root_moment (S : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i) :
    (∑ i ∈ S, t i) ^ 3 ≤
      (∑ i ∈ S, Real.sqrt (t i)) ^ 2 * ∑ i ∈ S, t i ^ 2 := by
  let a (i : ι) := Real.sqrt (t i)
  have ha : ∀ i ∈ S, 0 ≤ a i := fun _ _ => Real.sqrt_nonneg _
  have hb : ∀ i ∈ S, 0 ≤ a i * t i := fun i hi => mul_nonneg (ha i hi) (ht i hi)
  have e (i : ι) (hi : i ∈ S) : a i ^ 2 = t i := Real.sq_sqrt (ht i hi)
  have h₁ := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := t) ha hb (by
    intro i hi
    rw [← mul_assoc, ← sq, e i hi, sq])
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun i => a i * t i)
    ht (fun i _ => sq_nonneg (t i)) (by
      intro i hi
      rw [mul_pow, e i hi])
  rcases (sum_nonneg ht).eq_or_lt with h | h
  · rw [← h]
    simp only [zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ h
  change _ ≤ _ * ((∑ i ∈ S, a i) ^ 2 * ∑ i ∈ S, t i ^ 2)
  calc
    _ = ((∑ i ∈ S, t i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ S, a i) * ∑ i ∈ S, a i * t i) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = (∑ i ∈ S, a i) ^ 2 * (∑ i ∈ S, a i * t i) ^ 2 := mul_pow ..
    _ ≤ _ := by
      rw [mul_left_comm (∑ i ∈ S, t i)]
      exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

/-- Weighted reciprocal cost for the nonantipodal deleted pairs. -/
theorem reciprocal_product (S : Finset ι) (t m : ι → ℝ)
    (ht : ∀ i ∈ S, 0 < t i) (hm : ∀ i ∈ S, 0 < m i) :
    (∑ i ∈ S, (Real.sqrt (t i))⁻¹) ^ 2 ≤
      (∑ i ∈ S, (m i)⁻¹) * ∑ i ∈ S, m i / t i := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i hi => (inv_pos.mpr (hm i hi)).le)
    (fun i hi => (div_pos (hm i hi) (ht i hi)).le) ?_
  intro i hi
  rw [inv_pow, Real.sq_sqrt (ht i hi).le, ← mul_div_assoc, inv_mul_cancel₀ (hm i hi).ne',
    one_div]

/-- Every equal-level edge in a given product class costs at most one unit
in total. The other incidences are individually priced at most one. -/
theorem class_cost (S : Finset ι) (p o : ι → ℝ) (t N : ℝ)
    (ht : 1 ≤ t) (hc : (S.card : ℝ) ≤ t) (hN : 0 ≤ N)
    (hp : ∀ i ∈ S, p i ≤ N) (ho : ∀ i ∈ S, 0 ≤ o i) :
    (∑ i ∈ S, (1 + p i + o i) / t) ≤ 1 + N + ∑ i ∈ S, o i := by
  have pos : 0 < t := by linarith
  calc
    _ ≤ ∑ i ∈ S, ((1 + N) / t + o i) := by
      apply sum_le_sum
      intro i hi
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right (add_le_add_right (hp i hi) _) pos.le)
        (div_le_self (ho i hi) ht)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_div_assoc]
      exact add_le_add_left ((div_le_iff₀ pos).mpr (by nlinarith)) _

/-- Numerical assembly with extensive quantities. The shadow and level
estimates are separate inputs. -/
theorem ordinary_total (M A C P D : ℝ) (hm : 0 < M)
    (weight : 295.6 * M ≤ A) (cost : C ≤ 41.504 * M) (_hc : 0 ≤ C)
    (price : P ≤ 256 * M + 1040 * M + D) (hp : 0 ≤ P)
    (cs : A ^ 2 ≤ C * P) : 809 * M < D := by
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by positivity) weight 2
  have h₂ := mul_le_mul cost (price.trans (add_le_add_right h _)) hp (by positivity)
  nlinarith [sq_pos_of_pos hm]

#print axioms root_moment
#print axioms reciprocal_product
#print axioms class_cost
#print axioms ordinary_total
end ProximityGap.ListExchangeCycles
