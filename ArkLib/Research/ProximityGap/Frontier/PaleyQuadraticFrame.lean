/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Fourth moment of squarefree binary quadratic forms

Contract the four-site correlation tensor against a centered real vector.
The projective evaluation calculation supplying the tensor is in the parity-check note.
-/

namespace ProximityGap.PaleyQuadraticFrame

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Indicator of a coincident pair. -/
def d (i j : α) : ℝ := if i = j then 1 else 0

/-- The correlation of four evaluations, with unordered pairs, triples and matchings. -/
def kernel (p : ℝ) (i j k l : α) : ℝ :=
  3 - (d i j + d i k + d i l + d j k + d j l + d k l) * (p + 1) +
    (d i j * d j k + d i j * d j l + d i k * d k l + d j k * d k l) * (2 * p + 1) +
    (d i j * d k l + d i k * d j l + d i l * d j k) * p ^ 2 -
    d i j * d j k * d k l * ((p + 1) * (2 * p + 1))

/-- Weighted fourth moment with the four-site calculation as the only family input. -/
theorem fourth [Fintype ι] (p : ℝ) (c : ι → α → ℝ) (v : α → ℝ) (hv : ∑ i, v i = 0)
    (hc : ∀ i j k l, ∑ Q, c Q i * c Q j * c Q k * c Q l = kernel p i j k l) :
    ∑ Q, (∑ i, v i * c Q i) ^ 4 =
      3 * p ^ 2 * (∑ i, v i ^ 2) ^ 2 - (p + 1) * (2 * p + 1) * ∑ i, v i ^ 4 := by
  let L (Q : ι) := ∑ i, v i * c Q i
  let E := ∑ i, v i ^ 2
  have expand (f : ι → ℝ) :
      ∑ Q, L Q * f Q = ∑ i, v i * ∑ Q, c Q i * f Q := by
    unfold L
    simp only [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have h₃ (j k l : α) :
      ∑ Q, L Q * (c Q j * c Q k * c Q l) =
      -(v j + v k + v l) * (p + 1) +
      (v j * d j k + v j * d j l + v k * d k l) * (2 * p + 1) +
      (v j * d k l + v k * d j l + v l * d j k) * p ^ 2 -
      v j * d j k * d k l * ((p + 1) * (2 * p + 1)) := by
    rw [expand]
    simp_rw [← mul_assoc, hc]
    simp only [kernel, mul_sub, mul_add, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, hv]
    simp only [d, mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true, ite_self]
    ring
  have h₂ (k l : α) :
      ∑ Q, L Q ^ 2 * (c Q k * c Q l) =
      -E * (p + 1) + (v k ^ 2 + v l ^ 2) * (2 * p + 1) +
      (E * d k l + v k * v l * 2) * p ^ 2 -
      v k ^ 2 * d k l * ((p + 1) * (2 * p + 1)) := by
    calc
      _ = ∑ j, v j * ∑ Q, L Q * (c Q j * c Q k * c Q l) := by
        rw [← show (∑ Q, L Q * (L Q * (c Q k * c Q l))) =
            ∑ Q, L Q ^ 2 * (c Q k * c Q l) from sum_congr rfl fun _ _ => by ring, expand]
        refine sum_congr rfl fun j _ => congrArg (v j * ·) ?_
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp_rw [h₃]
        simp only [mul_sub, mul_add, mul_neg, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
          sum_neg_distrib, ← sum_mul, hv, ← sq]
        simp only [d, mul_ite, mul_zero, zero_mul, mul_one, sum_ite_eq', mem_univ,
          ite_true, ite_self]
        unfold E
        ring
  have h₁ (l : α) :
      ∑ Q, L Q ^ 3 * c Q l =
      (∑ k, v k ^ 3) * (2 * p + 1) + v l * E * 3 * p ^ 2 -
      v l ^ 3 * ((p + 1) * (2 * p + 1)) := by
    calc
      _ = ∑ k, v k * ∑ Q, L Q ^ 2 * (c Q k * c Q l) := by
        rw [← show (∑ Q, L Q * (L Q ^ 2 * c Q l)) =
            ∑ Q, L Q ^ 3 * c Q l from sum_congr rfl fun _ _ => by ring, expand]
        refine sum_congr rfl fun k _ => congrArg (v k * ·) ?_
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp_rw [h₂]
        simp only [mul_sub, mul_add, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
          ← sum_mul, hv, ← sq, show ∀ x : ℝ, x * x ^ 2 = x ^ 3 from fun x => by ring]
        simp only [d, mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true]
        unfold E
        ring
  change ∑ Q, L Q ^ 4 = _
  calc
    _ = ∑ l, v l * ∑ Q, L Q ^ 3 * c Q l := by
      simp_rw [show ∀ x : ℝ, x ^ 4 = x * x ^ 3 from fun x => by ring]
      rw [expand]
      refine sum_congr rfl fun l _ => congrArg (v l * ·) ?_
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp_rw [h₁]
      simp only [mul_sub, mul_add, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
        ← sum_mul, hv, ← sq, show ∀ x : ℝ, x * x ^ 3 = x ^ 4 from fun x => by ring]
      unfold E
      ring

#print axioms fourth

end ProximityGap.PaleyQuadraticFrame
