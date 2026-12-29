-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/isolated-quarter.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.IsolatedQuarter

/-!
# Isolated Trajectories at Quarter Rate

Standalone arithmetic and parameter verification from `isolated-quarter.md`
(and its comparison with `joint-quarter.md`) at `n = 2^30`, `k = 2^28`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℤ := 2 ^ 30

/-- Quarter-rate dimension `k = 2^28`. -/
def dimK : ℤ := 2 ^ 28

/-- Degree bound `D = k - 1`. -/
def degBound : ℤ := dimK - 1

/-- Isolated-quarter safe errors (`151` fewer than `joint-quarter`'s `599,192,515`). -/
def isoErrors : ℤ := 599192364

/-- Isolated-quarter required agreements `A = n - isoErrors`. -/
def isoHits : ℤ := nLen - isoErrors

/-- Exact agreement count for isolated quarter rate. -/
theorem iq_hits_value : isoHits = 474549460 := by
  norm_num [isoHits, nLen, isoErrors]

/-- Quarter-rate ratio `k / n = 1 / 4`. -/
theorem iq_rate_quarter : 4 * dimK = nLen := by
  norm_num [dimK, nLen]

/-- Primary cutoff formula `L = 2310 * A - 32 * (A - D)` at `isoHits`. -/
theorem iq_primary_cutoff :
    2310 * isoHits - 32 * (isoHits - degBound) = 1089613604440 := by
  norm_num [isoHits, nLen, isoErrors, degBound, dimK]

/-- Primary cutoff increases monotonically with agreement count `A`. -/
theorem iq_cutoff_mono (A1 A2 D : ℤ) (h : A1 ≤ A2) :
    2310 * A1 - 32 * (A1 - D) ≤ 2310 * A2 - 32 * (A2 - D) := by
  linarith

/-- Allowance `γ = A - D + 4` strictly exceeds `A - D` by `4`. -/
theorem iq_gamma_pos (A D : ℤ) (h : D ≤ A) :
    4 ≤ A - D + 4 := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.IsolatedQuarter
