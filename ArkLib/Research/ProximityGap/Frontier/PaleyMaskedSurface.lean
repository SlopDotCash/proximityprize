/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral truncation for a fixed matrix of weights

The covariance spectrum is cut at a scale selected by the output fiber
sizes. The two incidence terms use different bounds for this cutoff.
-/

namespace ProximityGap.PaleyMaskedSurface

open Finset

/-- The truncated eigenvalues have second moment at most the cutoff
times their first moment. -/
theorem truncated {ι : Type*} (s : Finset ι) (e : ι → ℝ) (D n : ℝ)
    (hd : 0 ≤ D) (h : ∀ i ∈ s, 0 ≤ e i ∧ e i ≤ D) (ht : ∑ i ∈ s, e i ≤ n) :
    ∑ i ∈ s, e i ^ 2 ≤ D*n := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hd)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

/-- A quadratic form controls the squared norm above a spectral threshold.
Here c is the mass of a vector in each eigenspace. -/
theorem discarded {ι : Type*} (s : Finset ι) (e c : ι → ℝ) (D M : ℝ)
    (h : ∀ i ∈ s, 0 ≤ c i ∧ D ≤ e i) (ht : ∑ i ∈ s, e i*c i ≤ M) :
    D * ∑ i ∈ s, c i ≤ M := by
  rw [mul_sum]
  exact le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (h i hi).2 (h i hi).1) ht

/-- The correlation retained after the large eigenvalues have been removed. -/
theorem retain (full kept loss t : ℝ) (ht : 0 ≤ t) (h : t ≤ full)
    (he : full ≤ kept+loss) (hl : 4*loss^2 ≤ t^2) : t/2 ≤ kept := by
  by_contra! hn
  have hp : 0 < 2*loss-t := by linarith
  have hq : 0 < 2*loss+t := by linarith
  nlinarith [mul_pos hp hq]

/-- After multiplying by n² the two terms of the count have the
same scale. The first uses D ≤ n and the second uses n D ≤ C M. -/
theorem combine (L M n D A B C : ℝ)
    (hn : 0 < n) (hm : 0 < M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : D ≤ n) (hc : n*D ≤ C*M)
    (h : L*M^2*n^2 ≤ A*M^2*D+B*M*n^2*D) :
    L*n ≤ A+B*C := by
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hm hm) hn)
  have hx := mul_le_mul_of_nonneg_left hd (mul_nonneg ha (sq_nonneg M))
  have hy := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (mul_nonneg hb hm.le) hn.le)
  linarith only [h, hx, hy]

#print axioms truncated
#print axioms discarded
#print axioms retain
#print axioms combine

end ProximityGap.PaleyMaskedSurface
