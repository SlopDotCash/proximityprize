/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Signed variance for lines through a random point of the pair plane

The point matrix and direction matrix can be filled by the affine incidences
and the parallel classes of the chosen lines. The inputs to the variance
identity are just counts of points and pairwise intersections.
-/

namespace ProximityGap.PaleyPencilVariance

open Finset

/-- The same square class occurs on both edges in a pencil, including
the case of a vertical line. At either endpoint one square vanishes. -/
theorem pencil_products {R : Type*} [CommRing R] (a b c d u : R) :
    let s := (1-u)*(a+b)+u*(c+d)
    let t := (1-u)*(a*b)+u*(c*d)
    let Q := fun x : R => x^2-s*x+t
    let e := (c-a)*(d-a)*(c-b)*(d-b)
    Q a * Q b = u^2 * e ∧ Q c * Q d = (1-u)^2 * e := by
  dsimp
  constructor <;> ring

variable {P L S : Type*}

private theorem expand_energy (X : Finset P) (E : Finset L) (I : P → L → ℝ)
    (w : L → ℝ) :
    ∑ x ∈ X, (∑ i ∈ E, w i * I x i)^2 =
      ∑ i ∈ E, ∑ j ∈ E, w i * w j * ∑ x ∈ X, I x i * I x j := by
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- Affine variance plus the nonnegative energy at infinity. Each column
has p finite points. Two distinct lines meet once after adjoining directions,
and a line meets itself in p+1 points. The weights may have either sign. -/
theorem variance_identity [DecidableEq L] (X : Finset P) (E : Finset L)
    (U : Finset S) (I : P → L → ℝ) (D : S → L → ℝ) (w : L → ℝ) (p : ℝ)
    (hX : (X.card : ℝ) = p^2)
    (hc : ∀ i ∈ E, ∑ x ∈ X, I x i = p)
    (hp : ∀ i ∈ E, ∀ j ∈ E, (∑ x ∈ X, I x i * I x j) +
      (∑ d ∈ U, D d i * D d j) = 1 + if i = j then p else 0) :
    (∑ x ∈ X, (∑ i ∈ E, w i * (p * I x i - 1))^2) +
      p^2 * (∑ d ∈ U, (∑ i ∈ E, w i * D d i)^2) =
      p^3 * ∑ i ∈ E, (w i)^2 := by
  have hpair (i : L) (hi : i ∈ E) (j : L) (hj : j ∈ E) :
      (∑ x ∈ X, (p * I x i - 1) * (p * I x j - 1)) +
          p^2 * (∑ d ∈ U, D d i * D d j) = if i = j then p^3 else 0 := by
    have hex (x : P) : (p * I x i - 1) * (p * I x j - 1) =
        p^2 * (I x i * I x j) - p * I x i - p * I x j + 1 := by ring
    simp only [hex, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc i hi, hc j hj,
      sum_const, nsmul_eq_mul, mul_one, hX]
    rw [show (∑ x ∈ X, I x i * I x j) =
      (1 + if i = j then p else 0) - (∑ d ∈ U, D d i * D d j) from
        eq_sub_of_add_eq (hp i hi j hj)]
    split <;> ring
  rw [expand_energy X E (fun x i => p * I x i - 1) w, expand_energy U E D w,
    mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ j ∈ E, (if i = j then p^3 * (w i)^2 else 0) := by
      refine sum_congr rfl fun j hj => ?_
      calc
        _ = w i * w j * ((∑ x ∈ X, (p * I x i - 1) * (p * I x j - 1)) +
            p^2 * (∑ d ∈ U, D d i * D d j)) := by ring
        _ = _ := by
          rw [hpair i hi j hj]
          by_cases h : i = j
          · subst j
            simp only [ite_true]
            ring
          · simp [h]
    _ = _ := by simp [hi]

/-- Weighted second moment over finite pencil centers. -/
theorem variance_bound [DecidableEq L] (X : Finset P) (E : Finset L)
    (U : Finset S) (I : P → L → ℝ) (D : S → L → ℝ) (w : L → ℝ) (p : ℝ)
    (hX : (X.card : ℝ) = p^2)
    (hc : ∀ i ∈ E, ∑ x ∈ X, I x i = p)
    (hp : ∀ i ∈ E, ∀ j ∈ E, (∑ x ∈ X, I x i * I x j) +
      (∑ d ∈ U, D d i * D d j) = 1 + if i = j then p else 0) :
    (∑ x ∈ X, (∑ i ∈ E, w i * (p * I x i - 1))^2) ≤
      p^3 * ∑ i ∈ E, (w i)^2 := by
  rw [← variance_identity X E U I D w p hX hc hp]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _))

#print axioms pencil_products
#print axioms variance_identity
#print axioms variance_bound

end ProximityGap.PaleyPencilVariance
