-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-plane-population.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaPlanePopulation

/-!
# How Many MCA Witnesses Can Lie on a Plane Curve?

Standalone verification of the basic degree, error, and vertical-line
incidence arithmetic from `mca-plane-population.md`.
-/

/-- Error count `e = n - A` balances agreement count `A` when `A ≤ n`. -/
theorem mpp_error_balance (n A : ℕ) (h : A ≤ n) :
    A + (n - A) = n := by
  omega

/-- Under `D = k - 1` and `k < A ≤ n`, we have `D + 2 ≤ A` and `n - A < n - k`. -/
theorem mpp_strict_excess (k A n : ℕ) (hk : 1 ≤ k) (hA : k < A) (hn : A ≤ n) :
    (k - 1) + 2 ≤ A ∧ n - A < n - k := by
  omega

/-- Removing `v` vertical lines from a population `M` leaves `M - v` non-vertical rows. -/
theorem mpp_vertical_cost (M v : ℕ) (hv : v ≤ M) :
    (M - v) + v = M := by
  omega

/-- For a curve of `Y`-degree `d ≥ 1` and total degree `j ≥ d`, we have `j - d ≥ 0` and
the discriminant degree bound `d * (2 * d - 1)` is positive. -/
theorem mpp_discriminant_pos (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ d * (2 * d - 1) := by
  have h1 : 1 ≤ 2 * d - 1 := by omega
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- Half-rate agreement excess: for `n = 2^30`, `k = 2^29`, `A > k` implies `e < 2^29`. -/
theorem mpp_half_error_lt (A : ℕ) (hA : 2 ^ 29 < A) (hn : A ≤ 2 ^ 30) :
    2 ^ 30 - A < 2 ^ 29 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.McaPlanePopulation
