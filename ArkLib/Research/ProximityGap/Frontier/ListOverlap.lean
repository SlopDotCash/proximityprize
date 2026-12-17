/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Simultaneous modal predictions

Two exponential chords bound the clock generating function by the
mass of predictions above half a unit. The determinant identities
isolate the common rational point.
-/

set_option autoImplicit false
namespace ProximityGap.ListOverlap
open Finset Real

/-- Interpolate the clock weight at zero, a half and one. -/
theorem clock_chord (x b : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp (b*x)-1 ≤ 2*x*(exp (b/2)-1) + max (2*x-1) 0 * (exp (b/2)-1)^2 := by
  rcases le_total (2*x) 1 with h | h
  · have hc := convexOn_exp.2 (Set.mem_univ (b/2)) (Set.mem_univ 0)
      (show 0 ≤ 2*x by linarith) (show 0 ≤ 1-2*x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
    rw [show 2*x*(b/2) = b*x by ring] at hc
    rw [max_eq_right (by linarith)]
    linarith
  · have hc := convexOn_exp.2 (Set.mem_univ b) (Set.mem_univ (b/2))
      (show 0 ≤ 2*x-1 by linarith) (show 0 ≤ 2-2*x by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (2*x-1)*b+(2-2*x)*(b/2) = b*x by ring] at hc
    have he : exp b = exp (b/2)^2 := by
      rw [sq, ← Real.exp_add, show b/2+b/2 = b by ring]
    rw [he] at hc
    rw [max_eq_left (by linarith)]
    linarith

/-- Summation can use individual prediction atoms, even on a single fibre. -/
theorem prediction_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (b c : ℝ)
    (hb : 0 ≤ b) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (mass : ∑ i ∈ s, x i ≤ 256)
    (excess : ∑ i ∈ s, max (2 * x i - 1) 0 ≤ c) :
    ∑ i ∈ s, (exp (b*x i)-1) ≤ 512*(exp (b/2)-1) + c*(exp (b/2)-1)^2 := by
  have h := sum_le_sum (s := s) fun i hi => clock_chord (x i) b (hx i hi).1 (hx i hi).2
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum] at h
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right excess (sq_nonneg _)))
  exact mul_le_mul_of_nonneg_right (by linarith)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))

/-- The independent simultaneous sites suffice for uniqueness and descent. -/
theorem overlap_margin (h d k m : ℕ) (_pos : 0 < h)
    (exceptional : d ≤ 2 * h) (joint : 160 * h < k + d)
    (sheets : 2 * k ≤ m * h) : 158*h < k ∧ 512 + 72 < 2*m := by
  have hh : 158*h < k := by omega
  have hm : 316 < m := by
    by_contra! he
    have := Nat.mul_le_mul_right h he
    omega
  omega

/-- A pair of independent physical evaluations specifies both coefficients. -/
theorem solve_pair {K : Type*} [Field K] (a b c d x y p q : K)
    (h : a * d - b * c ≠ 0) (fst : a * x + b * y = p) (snd : c * x + d * y = q) :
    x = (p*d-b*q)/(a*d-b*c) ∧ y = (a*q-p*c)/(a*d-b*c) := by
  subst p q
  constructor <;> rw [eq_div_iff h] <;> ring

/-- Uniqueness makes a solution invariant under the shift to the next
pair of rows when the two overlapping systems both hold. -/
theorem shift_invariant {K : Type*} [Field K] (σ : K →+* K)
    (a b p x y : K) (ind : a * σ b - b * σ a ≠ 0)
    (h₀ : a * x + b * y = p) (h₁ : σ a * x + σ b * y = σ p)
    (h₂ : σ (σ a) * x + σ (σ b) * y = σ (σ p)) :
    σ x = x ∧ σ y = y := by
  have ind' : σ a*σ (σ b)-σ b*σ (σ a) ≠ 0 := by
    simpa only [map_sub, map_mul, map_zero] using σ.injective.ne ind
  have k₀ : σ a*σ x+σ b*σ y = σ p := by simpa using congrArg σ h₀
  have k₁ : σ (σ a)*σ x+σ (σ b)*σ y = σ (σ p) := by simpa using congrArg σ h₁
  have l := solve_pair _ _ _ _ _ _ _ _ ind' k₀ k₁
  have r := solve_pair _ _ _ _ _ _ _ _ ind' h₁ h₂
  exact ⟨l.1.trans r.1.symm, l.2.trans r.2.symm⟩

#print axioms clock_chord
#print axioms prediction_sum
#print axioms overlap_margin
#print axioms solve_pair
#print axioms shift_invariant
end ProximityGap.ListOverlap
