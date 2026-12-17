/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Degree descent for four-error locator surfaces

The [curve iteration](../../../../docs/research/proximity-gap/four-error-degree-descent.md)
selects the interpolation parameters afresh on each residual union of curves.
The geometric rank estimates are hypotheses of the first lemma.
The last lemma controls an arbitrary finite descent with varying costs.
-/

set_option autoImplicit false

namespace ProximityGap.SurfaceDegreeDescent

/-- Let E denote the starting degree, e the degree still carrying high
multiplicity, and R the largest derivative scale. After absorbing fixed
constants the restriction rank comparison reads N² ≤ K R D A E whenever
R ≤ L A. If D A is sufficiently small, the degree falls by half. -/
theorem shrink {E e R N A D K L : ℝ}
    (hE : 0 < E) (hN : 0 < N) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hR : R*e ≤ 2*N) (hR₀ : 0 ≤ R)
    (scale : 4*N ≤ L*A*E)
    (rank : R ≤ L*A → N^2 ≤ K*R*D*A*E)
    (small : 4*K*D*A < N) :
    2*e < E := by
  by_contra he
  have h₁ : R*E ≤ 4*N := by
    linarith only [hR, mul_le_mul_of_nonneg_left (le_of_not_gt he) hR₀]
  have h₂ : R ≤ L*A := le_of_mul_le_mul_right (h₁.trans scale) hE
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg hK hD) hA)
  linarith only [h₃, rank h₂, mul_lt_mul_of_pos_right small hN]

/-- At the geometric step, isolated intersections cost E². This is
dominated by a multiple of n √E if E³ ≤ C² n². -/
theorem singular_cost {E w C n : ℝ} (hw : w^2 = E) (h₀ : 0 ≤ w)
    (hc : 0 ≤ C) (hn : 0 ≤ n) (h : E^3 ≤ C^2*n^2) :
    E^2 ≤ C*n*w := by
  have he : 0 ≤ E := hw ▸ sq_nonneg w
  have hs : (E^2)^2 ≤ (C*n*w)^2 := by
    rw [mul_pow, hw, mul_pow, ← pow_mul, show (2:ℕ)*2=4 by decide]
    linarith only [mul_le_mul_of_nonneg_right h he]
  by_contra h'
  have hh := mul_nonneg (mul_nonneg hc hn) h₀
  have h₁ : 0 < E^2 - C*n*w := by linarith
  have h₂ : 0 < E^2 + C*n*w := by linarith
  linarith only [mul_pos h₁ h₂, hs]

/-- A half-degree step leaves at most three quarters of the weight.
The rational constant simplifies the total accounting. -/
theorem weight_drop {w w' : ℝ} (hw : 0 ≤ w) (hd : 2*w'^2 ≤ w^2) :
    4*w' ≤ 3*w := by
  by_contra h
  have h₁ : 0 < 4*w' - 3*w := by linarith
  have h₂ : 0 < 4*w' + 3*w := by linarith
  linarith only [mul_pos h₁ h₂, hd, sq_nonneg w]

/-- The full iteration costs at most four times the starting weight.
The last stage can use the direct bound for a curve of bounded degree. -/
theorem iteration (weight mass : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hpos : ∀ j, 0 ≤ weight j) (t : ℕ)
    (drop : ∀ j < t, 2*(weight (j+1))^2 ≤ (weight j)^2)
    (cost : ∀ j < t, mass j ≤ c*weight j + mass (j+1))
    (last : mass t ≤ c*weight t) :
    mass 0 ≤ 4*c*weight 0 := by
  suffices step : ∀ j : ℕ, j ≤ t → mass j ≤ 4*c*weight j from step 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => linarith only [last, mul_nonneg hc (hpos t)]
  | of_succ i hi ih =>
    have h := weight_drop (hpos i) (drop i hi)
    linarith only [mul_le_mul_of_nonneg_left h hc, cost i hi, ih]

#print axioms shrink
#print axioms singular_cost
#print axioms weight_drop
#print axioms iteration

end ProximityGap.SurfaceDegreeDescent
