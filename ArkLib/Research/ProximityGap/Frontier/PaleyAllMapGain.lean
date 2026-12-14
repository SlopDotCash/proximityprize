/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numeric bounds for all exceptional projectivities

Write r for the square root of the prime. A cutoff controls the linear
incidence cost, while the number of marks controls both other costs.
-/

namespace ProximityGap.PaleyAllMapGain

/-- Expected occupancy after thinning to p points gives the fifth-degree
cost. Here k is the unthinned hit threshold before the two halvings. -/
theorem thin (p L k : ℝ) (hp : 0 < p) (hL : 0 < L) (hk : 0 < k) :
    let j := p * k / (4 * L)
    p ^ 3 / j ^ 5 + p / j =
      1024 * L ^ 5 / (p ^ 2 * k ^ 5) + 4 * L / k := by
  dsimp
  field_simp
  ring

/-- Sum the three costs of the rich-map estimate after counting tensor energies.
The prefactor C includes the losses from incidence multiplicity and threshold. -/
theorem optimize (r n M D Q C U : ℝ)
    (hr : 0 < r) (hn : 0 < n) (hm : 0 < M) (hq : 1 ≤ Q) (hc : 0 ≤ C)
    (hM : M ≤ n * r * Q) (hD : D ≤ n) (hd : D * n ≤ Q ^ 3 * M)
    (hu : U * M ^ 2 ≤ C * (r ^ 2 * n * D *
      (M ^ 3 / n ^ 5 + M / n + M ^ 5 / (r ^ 4 * n ^ 5)))) :
    U ≤ C * Q ^ 3 * (r ^ 3 / n ^ 2 + r ^ 2 / n + r) := by
  have hqp : 0 < Q := by linarith
  have hq3 : Q ≤ Q ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ Q ^ 2 - 1 by nlinarith) hqp.le]
  have hsmall : r ^ 2 * n * D * (M ^ 3 / n ^ 5) ≤
      (Q ^ 3 * (r ^ 3 / n ^ 2)) * M ^ 2 := by
    have h := mul_le_mul hD (hM.trans (mul_le_mul_of_nonneg_left hq3
      (mul_pos hn hr).le)) hm.le hn.le
    calc
      _ = (r ^ 2 * M ^ 2 / n ^ 4) * (D * M) := by field_simp
      _ ≤ (r ^ 2 * M ^ 2 / n ^ 4) * (n * (n * r * Q ^ 3)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  have hlinear : r ^ 2 * n * D * (M / n) ≤
      (Q ^ 3 * (r ^ 2 / n)) * M ^ 2 := by
    calc
      _ = (r ^ 2 * M / n) * (D * n) := by field_simp
      _ ≤ (r ^ 2 * M / n) * (Q ^ 3 * M) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp
  have hlarge : r ^ 2 * n * D * (M ^ 5 / (r ^ 4 * n ^ 5)) ≤
      Q ^ 3 * r * M ^ 2 := by
    have h := mul_le_mul hD (pow_le_pow_left₀ hm.le hM 3)
      (show 0 ≤ M ^ 3 by positivity) hn.le
    calc
      _ = (M ^ 2 / (r ^ 2 * n ^ 4)) * (D * M ^ 3) := by field_simp
      _ ≤ (M ^ 2 / (r ^ 2 * n ^ 4)) * (n * (n * r * Q) ^ 3) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  apply le_of_mul_le_mul_right _ (show 0 < M ^ 2 by positivity)
  refine hu.trans ?_
  rw [mul_assoc C (Q ^ 3), mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [mul_add (r ^ 2 * n * D), mul_add (r ^ 2 * n * D)]
  exact (add_le_add (add_le_add hsmall hlinear) hlarge).trans_eq (by ring)

/-- After orienting an exceptional family towards one common mask, the
off-diagonal bound permits absorption above the square-root threshold. -/
theorem almost_orthogonal (U d E : ℝ) (hu : 0 < U)
    (hE : 2048 * E ≤ d ^ 6)
    (hs : U ^ 2 * d ^ 6 / 1024 ≤ U + U ^ 2 * E) :
    U * d ^ 6 ≤ 2048 := by
  apply le_of_mul_le_mul_left _ hu
  linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg U)]

#print axioms thin
#print axioms optimize
#print axioms almost_orthogonal

end ProximityGap.PaleyAllMapGain
