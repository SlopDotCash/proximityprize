/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Fourth-power Cauchy for a complex edge test

Apply to the common mask and a single character. This is the
unnormalized inequality before averaging over the frequencies.
-/
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
namespace ProximityGap.PaleyComplexBox

variable {I J : Type*}

theorem square (s : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * conj (f j)).re := by
  have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ s, f i))
  simp only [map_sum, sum_mul_sum, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  exact h.symm

theorem cauchy (s : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans cs

theorem box (A : Finset I) (C : Finset J) (F : I → J → ℂ) :
    ‖∑ v ∈ C, ∑ q ∈ A, F q v‖ ^ 4 ≤
      (C.card : ℝ) ^ 2 * ((A.card : ℝ) ^ 2 *
        ∑ q ∈ A, ∑ r ∈ A, ∑ v ∈ C, ∑ w ∈ C,
          (F q v * F r w * conj (F q w * F r v)).re) := by
  let T := fun q r => ∑ v ∈ C, F q v * conj (F r v)
  have e1 : (∑ v ∈ C, ‖∑ q ∈ A, F q v‖ ^ 2) =
      (∑ p ∈ A ×ˢ A, T p.1 p.2).re := by
    rw [sum_product]
    simp only [T, square, Complex.re_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have e2 (q r : I) : ‖T q r‖ ^ 2 =
      ∑ v ∈ C, ∑ w ∈ C, (F q v * F r w * conj (F q w * F r v)).re := by
    unfold T
    rw [square]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    simp only [map_mul, starRingEnd_self_apply]
    congr 1
    ring
  have h := cauchy C (fun v => ∑ q ∈ A, F q v)
  rw [e1] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
    (Nat.cast_nonneg _))
  have hc := cauchy (A ×ˢ A) (fun p => T p.1 p.2)
  rw [card_product, Nat.cast_mul] at hc
  simp only [sum_product, e2, ← sq] at hc
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h' 2
  rw [← pow_mul, mul_pow, sum_product] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

variable {G : Type*}

theorem weightedSquare (s : Finset G) (w x : G → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * (x i) ^ 2 := by
  have hn : ∀ i ∈ s, 0 ≤ w i * (x i) ^ 2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  calc
    _ ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i) ^ 2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw hn ?_
      exact fun i _ => le_of_eq (by ring)
    _ ≤ _ := mul_le_of_le_one_left (sum_nonneg hn) hs

theorem weightedFourth (s : Finset G) (c x : G → ℂ)
    (hs : ∑ i ∈ s, ‖c i‖ ≤ 1) :
    ‖∑ i ∈ s, c i * x i‖ ^ 4 ≤ ∑ i ∈ s, ‖c i‖ * ‖x i‖ ^ 4 := by
  have h := norm_sum_le s (fun i => c i * x i)
  simp only [Complex.norm_mul] at h
  have h1 := weightedSquare s (fun i => ‖c i‖) (fun i => ‖x i‖)
    (fun _ _ => norm_nonneg _) hs
  have h2 := weightedSquare s (fun i => ‖c i‖) (fun i => ‖x i‖ ^ 2)
    (fun _ _ => norm_nonneg _) hs
  have h3 := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans h1
  have h4 := (pow_le_pow_left₀ (sq_nonneg _) h3 2).trans h2
  simp only [← pow_mul] at h4
  exact h4

theorem weightedBox (s : Finset G) (A : Finset I) (C : Finset J)
    (c : G → ℂ) (F : G → I → J → ℂ)
    (hs : ∑ i ∈ s, ‖c i‖ ≤ 1) :
    ‖∑ i ∈ s, c i * ∑ v ∈ C, ∑ q ∈ A, F i q v‖ ^ 4 ≤
      ∑ i ∈ s, ‖c i‖ * ((C.card : ℝ) ^ 2 * ((A.card : ℝ) ^ 2 *
        ∑ q ∈ A, ∑ r ∈ A, ∑ v ∈ C, ∑ w ∈ C,
          (F i q v * F i r w * conj (F i q w * F i r v)).re)) := by
  refine (weightedFourth s c (fun i => ∑ v ∈ C, ∑ q ∈ A, F i q v) hs).trans ?_
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (box A C (F i)) (norm_nonneg _)

#print axioms box
#print axioms weightedBox
end ProximityGap.PaleyComplexBox
