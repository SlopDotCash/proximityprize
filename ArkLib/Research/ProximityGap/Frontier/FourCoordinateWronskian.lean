/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orders and support sizes for the four-coordinate Wronskian

These are the finite inequalities in the
[four-coordinate argument](../../../../docs/research/proximity-gap/four-error-curve-wronskian.md).
The curve, existence of the differentials, and their local order bounds
are geometric inputs. All sums over places here are finite.
-/

set_option autoImplicit false

namespace ProximityGap.FourCoordinateWronskian
open Finset

variable {P I : Type*}

/-- A minimal dependence lets us omit any one column without changing
the Wronskian orders. Omitting either i or j at each place pays the
pole height of their quotient, using the product formula for each term. -/
theorem quotient_height (Z : Finset P) (T : Finset I) (v : P → I → ℤ) (W : P → ℤ)
    (q κ : ℤ) (hprod : ∀ i ∈ T, ∑ z ∈ Z, v z i = 0)
    (hdrop : ∀ z ∈ Z, ∀ i ∈ T, (∑ a ∈ T, v z a) - v z i - q ≤ W z)
    (hdeg : (∑ z ∈ Z, W z) ≤ q * κ)
    {i j : I} (hi : i ∈ T) (hj : j ∈ T) :
    ∑ z ∈ Z, max (v z j - v z i) 0 ≤ q * (κ + Z.card) := by
  have hall : (∑ z ∈ Z, ∑ a ∈ T, v z a) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero hprod
  have hs := sum_le_sum (s := Z) (f := fun z => max (v z j - v z i) 0)
    (g := fun z => W z + q + v z j - ∑ a ∈ T, v z a)
    (fun z hz => max_le (by linarith only [hdrop z hz i hi])
      (by linarith only [hdrop z hz j hj]))
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    hprod j hj, hall] at hs
  linarith only [hs, hdeg]

/-- On a four-dimensional exponent box the common zero divisor costs
at most 4*n*h*e, even for a different maximizing exponent at each place. -/
theorem box_zeros (Z : Finset P) (v : P → Fin 4 → ℤ) (m : P → Fin 4 → ℤ)
    (n h e : ℤ) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hm : ∀ z ∈ Z, ∀ i, 0 ≤ m z i ∧ m z i ≤ h)
    (he : ∀ i, ∑ z ∈ Z, max (v z i) 0 ≤ e) :
    ∑ z ∈ Z, n * (∑ i, m z i * v z i) ≤ 4 * n * h * e := by
  calc
    _ ≤ ∑ z ∈ Z, n * (∑ i, h * max (v z i) 0) := by
      refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (sum_le_sum ?_) hn
      intro i _
      exact (mul_le_mul_of_nonneg_left (le_max_left (v z i) 0) (hm z hz i).1).trans
        (mul_le_mul_of_nonneg_right (hm z hz i).2 (le_max_right _ _))
    _ = n * ∑ i, h * (∑ z ∈ Z, max (v z i) 0) := by
      rw [← mul_sum, sum_comm]
      exact congrArg (n * ·) (sum_congr rfl fun _ _ => (mul_sum _ _ _).symm)
    _ ≤ n * ∑ _i : Fin 4, h * e :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) hh) hn
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Collecting the codimension-one Wronskian orders. At each place
of Z, loss is bounded by the maximum coordinate order plus q. -/
theorem count (Z : Finset P) (loss W : P → ℤ) (q κ m n h e hits : ℤ)
    (hplace : ∀ z ∈ Z, -(loss z) - q ≤ W z)
    (hloss : (∑ z ∈ Z, loss z) ≤ 4 * n * h * e)
    (hdeg : m * hits + (∑ z ∈ Z, W z) ≤ q * κ) :
    m * hits ≤ 4 * n * h * e + q * (κ + Z.card) := by
  have hs := sum_le_sum hplace
  rw [sum_sub_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul] at hs
  linarith only [hs, hloss, hdeg]

/-- Height and support estimates force the seventh power of the box
side, including when the dependence has very few columns. -/
theorem dependence {n t h e H K C : ℕ} (hh : 1 ≤ h) (hH : 0 < H)
    (low : e ≤ K*h*H) (high : H ≤ 4*h*e)
    (spread : t*e ≤ (h+1)^3 * (e+4*H))
    (height : n*H ≤ C*t^2*e^2) :
    n ≤ 64*C*(K+72)*h^7*e := by
  have h₁ : t*e ≤ (2*h)^3 * (e+4*H) :=
    spread.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  have h₂ : (e+4*H)^2 ≤ (K+72)*h*e*H := by
    have h₃ := Nat.mul_le_mul_left e low
    have h₄ := Nat.mul_le_mul_left H high
    have h₅ := Nat.mul_le_mul_right (e*H) hh
    linarith only [h₃, h₄, h₅]
  apply le_of_mul_le_mul_right _ hH
  calc
    n*H ≤ C*(t*e)^2 := by rw [mul_pow, ← mul_assoc]; exact height
    _ ≤ C*((2*h)^3 * (e+4*H))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ = C*((2*h)^6 * (e+4*H)^2) := by ring
    _ ≤ C*((2*h)^6 * ((K+72)*h*e*H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
    _ = _ := by ring

#print axioms quotient_height
#print axioms box_zeros
#print axioms count
#print axioms dependence

end ProximityGap.FourCoordinateWronskian
