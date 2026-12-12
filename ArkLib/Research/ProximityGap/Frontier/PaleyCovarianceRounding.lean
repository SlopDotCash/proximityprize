/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Deterministic rounding of weighted rectangular Gram matrices

Round inclusion probabilities while tracking the squared size error and
the full weighted sum of squared errors in the column Gram matrix.
-/

namespace ProximityGap.PaleyCovarianceRounding

open Finset

variable {I J : Type*} [Fintype J]

private theorem square_step (t x y : ℝ) :
    (1-t)*(x-t*y)^2 + t*(x+(1-t)*y)^2 = x^2 + (t*(1-t))*y^2 := by ring

private theorem step (t d : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (c z w : J → ℝ)
    (hc : ∑ j, c j * w j ^ 2 ≤ 1) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      (d+(b-t))^2 + (∑ j, c j*(z j+(b-t)*w j)^2) ≤
        d^2 + (∑ j, c j*z j^2) + 2*t*(1-t) := by
  let f (b : ℝ) := (d+(b-t))^2 + ∑ j, c j*(z j+(b-t)*w j)^2
  have e : (1-t)*f 0 + t*f 1 = d^2 + (∑ j, c j * z j^2) +
      t*(1-t) * (1 + ∑ j, c j*w j^2) := by
    unfold f
    rw [mul_add, mul_add, add_add_add_comm, mul_add (t*(1-t)), mul_one,
      add_add_add_comm (d^2)]
    congr 1
    · simpa [sub_eq_add_neg] using square_step t d 1
    · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
  have h : (1-t)*f 0 + t*f 1 ≤ d^2 + (∑ j, c j*z j^2) + 2*t*(1-t) := by
    rw [e]
    have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg ht (sub_nonneg.mpr ht'))
    linarith
  by_cases hle : f 0 ≤ f 1
  · refine ⟨0,Or.inl rfl,?_⟩
    change f 0 ≤ _
    linarith [mul_le_mul_of_nonneg_left hle ht]
  · refine ⟨1,Or.inr rfl,?_⟩
    change f 1 ≤ _
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hle) (sub_nonneg.mpr ht')]

private theorem round_aux (S : Finset I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i ≤ 1) (w : I → J → ℝ) (c : J → ℝ)
    (hc : ∀ i, ∑ j, c j * w i j ^ 2 ≤ 1) (d : ℝ) (z : J → ℝ) :
    ∃ U ⊆ S, (d + U.card - ∑ i ∈ S, q i)^2 +
      (∑ j, c j * (z j + (∑ i ∈ U, w i j) - ∑ i ∈ S, q i*w i j)^2) ≤
        d^2 + (∑ j, c j*z j^2) + ∑ i ∈ S, 2*q i*(1-q i) := by
  classical
  induction S using Finset.induction_on generalizing d z with
  | empty => exact ⟨∅, Subset.rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨b,hb,he⟩ := step (q i) d (hq i) (hq' i) c z (w i) (hc i)
    obtain ⟨U,hU,h⟩ := ih (d+(b-q i)) (fun j => z j+(b-q i)*w i j)
    have hh := h.trans (add_le_add_left he _)
    have hiu : i ∉ U := fun hx => hi (hU hx)
    rcases hb with rfl|rfl
    · refine ⟨U, hU.trans (subset_insert ..), ?_⟩
      simp only [sum_insert hi]
      convert hh using 1
      · congr 1
        · ring
        · exact sum_congr rfl fun j _ => by ring
      · ring
    · refine ⟨insert i U, insert_subset_insert i hU, ?_⟩
      simp only [sum_insert hi, sum_insert hiu, card_insert_of_notMem hiu, Nat.cast_add, Nat.cast_one]
      convert hh using 1
      · congr 1
        · ring
        · exact sum_congr rfl fun j _ => by ring
      · ring

/-- Weighted squared discrepancy for a collection of simultaneous tests.
The right hand side retains the exact sum of Bernoulli variances. -/
theorem round_vectors (S : Finset I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i ≤ 1) (w : I → J → ℝ) (c : J → ℝ)
    (hc : ∀ i, ∑ j, c j * w i j ^ 2 ≤ 1) :
    ∃ U ⊆ S, ((U.card : ℝ) - ∑ i ∈ S, q i)^2 +
      (∑ j, c j * ((∑ i ∈ U, w i j) - ∑ i ∈ S, q i*w i j)^2) ≤
        ∑ i ∈ S, 2*q i*(1-q i) := by
  simpa using round_aux S q hq hq' w c hc 0 0

/-- Select an actual subset with small simultaneous error in size and all
column pairs. No assumptions on the signs or the placement of the rows. -/
theorem round_gram (S : Finset I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i ≤ 1) (K : I → J → ℝ) (hK : ∀ i j, |K i j| ≤ 1)
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) :
    ∃ U ⊆ S, ((U.card : ℝ) - ∑ i ∈ S, q i)^2 +
      (∑ j, ∑ k, c j * c k * ((∑ i ∈ U, K i j*K i k) -
        ∑ i ∈ S, q i*(K i j*K i k))^2) ≤ 2 * ∑ i ∈ S, q i := by
  let w (i : I) (a : J × J) := K i a.1 * K i a.2
  let r (a : J × J) := c a.1 * c a.2
  have hw (i : I) : ∑ a, r a * w i a ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ a, r a := by
        refine sum_le_sum fun a _ => mul_le_of_le_one_right (mul_nonneg (hc _) (hc _)) ?_
        have h : |w i a| ≤ 1 := by
          rw [show w i a = _ from rfl, abs_mul]
          simpa using mul_le_mul (hK i a.1) (hK i a.2) (abs_nonneg _) zero_le_one
        simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 1 := by simp only [r, Fintype.sum_prod_type, ← mul_sum, hs, mul_one]
  obtain ⟨U,hU,hu⟩ := round_vectors S q hq hq' w r hw
  refine ⟨U,hU,?_⟩
  simp only [w,r,Fintype.sum_prod_type] at hu
  apply hu.trans
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (by have := hq i; positivity)
    (sub_le_self _ (hq i))

#print axioms round_vectors
#print axioms round_gram

end ProximityGap.PaleyCovarianceRounding
