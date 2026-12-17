/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Ported from quangvdao/ArkLib at 6aa8b6fe8059cecc0e53607ca811a933a0f8e0b7.
-/

import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.RatePartition.MathematicalUniform

/-!
# The exact capacity length for small gaps

The Johnson length dominates the interpolation length in the uniform rate partition of [DKT26].
-/

namespace ReedSolomon.HiddenDerivative.RatePartition

open PolynomialDifferential

/-- For `0 < δ < 6/25` the capacity length threshold is `⌈4 ν / δ²⌉₊` for the jet cap `ν`: the
interpolation length `ν + 1` never exceeds it. -/
theorem uniformMathematicalCapacityLength_eq_ceil {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ < 6 / 25) :
    uniformMathematicalCapacityLength δ =
      ⌈(4 : ℝ) * uniformMathematicalJetBound δ / δ ^ 2⌉₊ := by
  have hd := uniformDerivativeOrder_ge_519 hδ hδsmall
  have hdν := uniformDerivativeOrder_le_mathematicalJetBound hδ hδsmall
  have hν : (1 : ℝ) ≤ uniformMathematicalJetBound δ := by exact_mod_cast (by omega : 1 ≤ _)
  have hδsq : 0 < δ ^ 2 := by positivity
  have hδsqOne : δ ^ 2 < 1 := by nlinarith
  have hlen : ((uniformMathematicalJetBound δ : ℝ) + 1) ≤
      (4 : ℝ) * uniformMathematicalJetBound δ / δ ^ 2 := by
    rw [le_div_iff₀ hδsq]
    nlinarith
  refine max_eq_right ?_
  have hceil := hlen.trans (Nat.le_ceil _)
  rw [uniformMathematicalLength]
  exact_mod_cast hceil

end ReedSolomon.HiddenDerivative.RatePartition

#print axioms ReedSolomon.HiddenDerivative.RatePartition.uniformMathematicalCapacityLength_eq_ceil
