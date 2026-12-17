/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Charges for samples from selectors of fixed product

Weighted intersection bounds for sets of different sizes, conditioning
on the omission of a product class, and the numerical conclusions from
the directed exchange count. The character moments are computed in the
companion arithmetic certificate.
-/

set_option autoImplicit false
namespace ProximityGap.ListProductSamples
open Finset

/-- Expand a second moment using excess above an intersection bound.
In the application g i x is the indicator of membership in set i,
and w i is the inverse of its size minus u. -/
theorem incidence {ι α : Type*} (s : Finset ι) (d : Finset α)
    (g : ι → α → ℝ) (w : ι → ℝ) (u : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (diag : ∀ i ∈ s, w i * ((∑ x ∈ d, g i x * g i x) - u) = 1)
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x ∈ d, g i x * g j x ≤ u) :
    (∑ i ∈ s, w i * ∑ x ∈ d, g i x)^2 ≤
      (d.card : ℝ) * (u * (∑ i ∈ s, w i)^2 + ∑ i ∈ s, w i) := by
  classical
  let F := fun x => ∑ i ∈ s, w i * g i x
  have hsum : (∑ i ∈ s, w i * ∑ x ∈ d, g i x) = ∑ x ∈ d, F x := by
    simp only [F, mul_sum]
    rw [sum_comm]
  have hsq : ∑ x ∈ d, F x ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ∑ x ∈ d, g i x * g j x := by
    simp only [F, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x _
    ring
  have cs := sum_mul_sq_le_sq_mul_sq d (fun _ => (1 : ℝ)) F
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [hsum]
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hsq]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (w i * w j * u + if i = j then w i else 0) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases eqn : i = j
      · subst j
        rw [ite_eq_left rfl]
        exact le_of_eq (by linear_combination w i * diag i hi)
      · rw [ite_eq_right eqn, add_zero]
        exact mul_le_mul_of_nonneg_left (cross i hi j hj eqn) (mul_nonneg (hw i hi) (hw j hj))
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
      simp [sq, mul_comm]

/-- A tangent at a common lower bound on residual sizes allows
different sizes to enter the same normalized count. -/
theorem tangent (v u a A W : ℝ) (hW : 0 < W)
    (cs : A ^ 2 ≤ v * (u * W ^ 2 + W)) :
    2*a*A - (a^2+v*u)*W ≤ v := by
  apply le_of_mul_le_mul_right _ hW
  nlinarith [sq_nonneg (A-a*W)]

/-- Summed form of the conditional charge, normalized only after summing. -/
theorem interval_charge {ι α : Type*} (s : Finset ι) (d : Finset α)
    (g : ι → α → ℝ) (w : ι → ℝ) (u a : ℝ)
    (hw : ∀ i ∈ s, 0 < w i)
    (diag : ∀ i ∈ s, w i * ((∑ x ∈ d, g i x * g i x) - u) = 1)
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x ∈ d, g i x * g j x ≤ u) :
    ∑ i ∈ s, w i * (2*a*(∑ x ∈ d, g i x) - a^2 - d.card*u) ≤ (d.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he]
  have h := tangent _ _ a _ _ (sum_pos hw hn)
    (incidence s d g w u (fun i hi => (hw i hi).le) diag cross)
  convert h using 1
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Conditional sampling can delete one forbidden product even after
the selected core is specified. -/
theorem omit_product (p good bad d : ℝ) (hd : 0 < d)
    (total : p = good + bad) (cost : (d + 1) * bad ≤ p) :
    p ≤ (d+1)/d*good := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith [congrArg (fun t => d*t) total]

/-- A surplus above the common baseline is quadratic in the
character error and can be charged to its second moment. -/
theorem small_sample (b g z : ℝ) (gap : g < b) :
    g*(1+z) ≤ b + g^2*z^2/(4*(b-g)) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith : 0 < 4*(b-g))]
  nlinarith [sq_nonneg (g*z-2*(b-g))]

/-- Solving the Cauchy bound on normalized directed exchanges. -/
theorem residual (x u d y : ℝ) (_hu : 0 ≤ u)
    (cs : (528 * x) ^ 2 ≤ u * (528 * x + d))
    (gap : u * (528 * y + d) < (528 * y) ^ 2) (slope : u < 2 * 528 * y) : x < y := by
  by_contra! lo
  nlinarith [mul_nonneg (show 0 ≤ 528*x-528*y by linarith)
    (show 0 ≤ 528*x+528*y-u by linarith)]

/-- Numerical bound on the residual population at 254 labels. -/
theorem residual_254 (x : ℝ) (cs : (528 * x) ^ 2 ≤ 41.504 * (528 * x + 4560)) :
    x < 0.87 := by
  exact residual x 41.504 4560 0.87 (by norm_num) cs (by norm_num) (by norm_num)

/-- Numerical bound on the residual population at 255 labels. -/
theorem residual_255 (x : ℝ) (cs : (528 * x) ^ 2 ≤ 47.248 * (528 * x + 5155)) :
    x < 0.987 := by
  exact residual x 47.248 5155 0.987 (by norm_num) cs (by norm_num) (by norm_num)

#print axioms incidence
#print axioms tangent
#print axioms interval_charge
#print axioms omit_product
#print axioms small_sample
#print axioms residual
#print axioms residual_254
#print axioms residual_255

end ProximityGap.ListProductSamples
