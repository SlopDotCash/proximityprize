/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correction budgets for products of rational determinants

Amplification on a full Cartesian grid, private-prime accounting, and
the cost of colliding products in one height interval. The truncated
height inequality and the counting of admissible lifts are external.
-/

namespace ProximityGap.PaleyCorrectionBudget

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform expectation. -/
noncomputable def avg (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

private theorem swap (f : ι → κ → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

private theorem jensen (n : ℕ) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    avg f ^ (n + 1) ≤ avg (fun i => f i ^ (n + 1)) := by
  have h := pow_sum_div_card_le_sum_pow (s := univ) (f := f) (fun i _ => hf i) n
  rw [card_univ] at h
  unfold avg
  rw [div_pow, pow_succ (Fintype.card ι : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Product sampling expands a power without excluding repetitions. -/
theorem replicate (n : ℕ) (f : ι → ℝ) :
    avg f ^ n = avg (fun x : Fin n → ι => ∏ i, f (x i)) := by
  classical
  unfold avg
  rw [div_pow, Fintype.sum_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- A dense event on pairs of tuples gives many grids on which every
subrectangle succeeds. The application takes f to be an indicator. -/
theorem grid (r s : ℕ) (f : ι → κ → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    avg (fun i => avg (f i)) ^ ((s + 1) * (r + 1)) ≤
      avg (fun y : Fin (s + 1) → κ =>
        avg (fun x : Fin (r + 1) → ι => ∏ i, ∏ j, f (x i) (y j))) := by
  have h0 (i : ι) : 0 ≤ avg (f i) :=
    div_nonneg (sum_nonneg fun j _ => hf i j) (by positivity)
  have h := jensen s _ h0
  simp_rw [replicate (s + 1) (f _)] at h
  let g (i : ι) (y : Fin (s + 1) → κ) := ∏ j, f i (y j)
  have h' : avg (fun i => avg (f i)) ^ (s + 1) ≤ avg (fun y => avg (fun i => g i y)) :=
    h.trans_eq (swap g)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg
    (div_nonneg (sum_nonneg fun i _ => h0 i) (by positivity)) _) h' _).trans ?_
  have hj := jensen r (fun y => avg (fun i => g i y)) (fun y =>
    div_nonneg (sum_nonneg fun i _ => prod_nonneg fun j _ => hf i (y j)) (by positivity))
  simp_rw [replicate (r + 1) (fun i => g i _)] at hj
  exact hj

/-- The repeated part of a private prime can pay for at most twice its
excess multiplicity. -/
theorem odd_charge (n : ℕ) (h : 0 < n) : n ≤ n % 2 + 2 * (n - 1) := by omega

/-- Compare total private valuation, excess, and odd correction costs. -/
theorem cost (mass excess odd budget A L η err : ℝ)
    (hm : (1 - η) * L ^ 2 ≤ mass) (he : excess ≤ 6 * A * L + err)
    (ho : mass ≤ odd + 2 * excess) (hc : odd ≤ budget) :
    (1 - η) * L ^ 2 - 12 * A * L ≤ budget + 2 * err := by
  linarith

/-- Collision probability for the distribution of a product of classes. -/
theorem collision (w : ι → ℝ) (h : ∑ i, w i = 1) :
    1 ≤ Fintype.card ι * ∑ i, w i ^ 2 := by
  have h' := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) w
  simpa [h] using h'

/-- For a dependence in one dyadic range a minimum fraction must have
been rejected by the exceptional-polynomial test. -/
theorem rejected (a b R S T err : ℝ) (ht : 0 < T)
    (h : a * R * T ≤ b * S * T + err * T) :
    a * (R + S) ≤ (a + b) * S + err := by
  apply le_of_mul_le_mul_right _ ht
  linarith only [h]

#print axioms replicate
#print axioms grid
#print axioms odd_charge
#print axioms cost
#print axioms collision
#print axioms rejected

end ProximityGap.PaleyCorrectionBudget
