/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Even
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moments for rational Paley templates of unrestricted height

The input for the diagonal is a count of tuples with square product.
The separate input off the diagonal is a bound for a weighted sum over
characters. The conclusion allows an arbitrary even moment, with all
ordered tuples, including repetitions.
-/

set_option autoImplicit false
namespace ProximityGap.PaleySquareProductMoment
open Finset

variable {I J : Type*} [Fintype J] (S : Finset I)
  (w : I → ℝ) (χ : I → ℤ →*₀ ℝ) (d : J → ℤ)

/-- Integer argument of the character for one term of the expansion. -/
def arg {n : ℕ} (t : Fin n → J) : ℤ := ∏ k, d (t k)

/-- Expand before separating the principal and nonprincipal terms. -/
theorem expand (n : ℕ) :
    ∑ i ∈ S, w i * (∑ j, χ i (d j))^n =
      ∑ t : Fin n → J, ∑ i ∈ S, w i * χ i (arg d t) := by
  classical
  rw [sum_comm (s := (univ : Finset (Fin n → J)))]
  apply sum_congr rfl
  intro i _
  simp_rw [arg, map_prod, ← mul_sum]
  have h := Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ j => χ i (d j))
  simpa using congrArg (fun z : ℝ => w i * z) h

open Classical in
/-- Zero arguments cost nothing, even if some entries vanish identically.
Both estimates only need to hold on products occurring in this expansion. -/
theorem bound (r : ℕ) {C U V : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : ∀ i ∈ S, 0 ≤ w i)
    (mass : ∑ i ∈ S, w i ≤ U)
    (hχ : ∀ i ∈ S, ∀ z : ℤ, χ i z ≤ 1)
    (squares : ((univ.filter fun t : Fin (2*r) → J =>
      arg d t ≠ 0 ∧ IsSquare (arg d t)).card : ℝ) ≤ C * (Fintype.card J : ℝ)^r)
    (cancel : ∀ t : Fin (2*r) → J, ¬ IsSquare (arg d t) →
      ∑ i ∈ S, w i * χ i (arg d t) ≤ V) :
    ∑ i ∈ S, w i * (∑ j, χ i (d j))^(2*r) ≤
      C * (Fintype.card J : ℝ)^r * U + (Fintype.card J : ℝ)^(2*r) * V := by
  let good := fun t : Fin (2*r) → J => arg d t ≠ 0 ∧ IsSquare (arg d t)
  rw [expand]
  calc
    _ ≤ ∑ t : Fin (2*r) → J, ((if good t then U else 0) + V) := by
      refine sum_le_sum fun t _ => ?_
      by_cases g : good t
      · rw [ite_eq_left g]
        refine (le_add_of_le_of_nonneg ?_ hv)
        exact le_trans (sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi)
          (hχ i hi _)) mass
      rw [ite_eq_right g, zero_add]
      by_cases hz : arg d t = 0
      · simpa [hz] using hv
      exact cancel _ (fun he => g ⟨hz, he⟩)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
        sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow]
      exact add_le_add (mul_le_mul_of_nonneg_right squares hu) le_rfl

#print axioms expand
#print axioms bound

end ProximityGap.PaleySquareProductMoment
