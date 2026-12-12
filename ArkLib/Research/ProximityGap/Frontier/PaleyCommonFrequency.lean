/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling progression blocks at a common frequency

Arithmetic of the residues, pointwise weighted sums, localization,
and the choice between the two slope estimates. The Mellin and
complete character estimates are separate analytic inputs.
-/

namespace ProximityGap.PaleyCommonFrequency

open Finset

/-- The two index steps become one step after partitioning the indices. -/
theorem block (v a b c r s i j : ℤ) :
    c + v * a * (r + b * i) - v * b * (s + a * j) =
      c + v * a * r - v * b * s + v * a * b * (i - j) := by ring

private theorem small (i j b t : ℤ) (hi : 0 ≤ i) (hi' : i < b)
    (hj : 0 ≤ j) (hj' : j < b) (h : i - j = b * t) : i = j := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show 0 ≤ b by omega)
    linarith
  · simp [ht] at h
    exact sub_eq_zero.mp h
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ b by omega)
    linarith

/-- With a Bezout identity the blocks have distinct residues modulo vab. -/
theorem residues (a b c v r s x y u w k : ℤ)
    (hc : a * u + b * w = 1) (hv : v ≠ 0)
    (hr : 0 ≤ r) (hr' : r < b) (hs : 0 ≤ s) (hs' : s < a)
    (hx : 0 ≤ x) (hx' : x < b) (hy : 0 ≤ y) (hy' : y < a)
    (h : c + v * a * r - v * b * s = c + v * a * x - v * b * y + v * a * b * k) :
    r = x ∧ s = y := by
  have he : a * (r - x) = b * (s - y) + a * b * k := by
    apply mul_left_cancel₀ hv
    linarith only [h]
  constructor
  · apply small r x b (u * (s - y + a * k) + w * (r - x)) hr hr' hx hx'
    linarith only [congrArg (fun z => z * (r - x)) hc, congrArg (fun z => u * z) he]
  · apply small s y a (u * (s - y) + w * (r - x - b * k)) hs hs' hy hy'
    linarith only [congrArg (fun z => z * (s - y)) hc, congrArg (fun z => w * z) he]

/-- Entrywise absolute values may be used for the common symbol and vectors. -/
theorem symbol {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (f : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, f i j * (u i * v j)) ^ 2 ≤
      (∑ i ∈ I, ∑ j ∈ J, f i j ^ 2) * (∑ i ∈ I, u i ^ 2) * (∑ j ∈ J, v j ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (I ×ˢ J)
    (fun z => f z.1 z.2) (fun z => u z.1 * v z.2)
  simp only [sum_product, mul_pow] at h
  simp_rw [← mul_sum, ← sum_mul] at h
  rwa [mul_assoc]

/-- A refinement into q classes costs at most q in the squared norm. -/
theorem refine_energy {ι κ : Type*} (I : Finset ι) (J : Finset κ) (f : ι → κ → ℝ) :
    (∑ i ∈ I, (∑ j ∈ J, f i j) ^ 2) ≤
      (J.card : ℝ) * ∑ i ∈ I, ∑ j ∈ J, f i j ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (f i)

/-- Dirichlet approximation balances the two terms after the refinement. -/
theorem balance (q β Q Y W L : ℝ) (hY : 0 ≤ Y) (hQ : 0 < Q)
    (hq : q ≤ Q) (hβ : q * β * Q ≤ 1) (h : W * L = Q ^ 2 * Y) :
    q * Y + q * β * (W * L) ≤ 2 * Q * Y := by
  rw [h]
  linarith only [mul_le_mul_of_nonneg_right hq hY,
    mul_le_mul_of_nonneg_right hβ (mul_nonneg hQ.le hY)]

/-- Combine local energy and the sum of the local suprema of the short vector. -/
theorem localize {ι : Type*} (I : Finset ι) (mass peak : ι → ℝ) (L E C : ℝ)
    (hl : 0 < L) (he : 0 ≤ E) (hp : ∀ i ∈ I, 0 ≤ peak i)
    (hm : ∀ i ∈ I, L * mass i ≤ E) (hs : ∑ i ∈ I, peak i ≤ L * C) :
    ∑ i ∈ I, mass i * peak i ≤ E * C := by
  apply le_of_mul_le_mul_left _ hl
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ I, E * peak i := by
      apply sum_le_sum
      intro i hi
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm i hi) (hp i hi)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hs he]

/-- A large difference fiber forces short integer steps in the centered chart.
Here M and N are the two side lengths and d is the number of primitive gaps. -/
theorem short_steps (M N a b d R : ℝ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : R ≤ d)
    (hx : d * b ≤ M) (hy : d * a ≤ N) :
    R * max (a * M) (b * N) ≤ M * N := by
  rcases le_total (a * M) (b * N) with h | h
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hb hn),
      mul_le_mul_of_nonneg_right hx hn]
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg ha hm),
      mul_le_mul_of_nonneg_right hy hm]

#print axioms block
#print axioms residues
#print axioms symbol
#print axioms refine_energy
#print axioms balance
#print axioms localize
#print axioms short_steps

end ProximityGap.PaleyCommonFrequency
