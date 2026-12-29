-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/locator-fibres.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LocatorFibres

/-!
# Entire Fibres and Independent Products of Coordinates

Standalone verification of the half-rate parameters, dimension bounds,
and `r + s = 133` split range from `locator-fibres.md`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def degBound : ℕ := 2 ^ 29 - 1

/-- Agreement count `A = 549,453,955`. -/
def hits : ℕ := 549453955

/-- BLS scalar budget `B`. -/
def budgetB : ℕ := 154095187621958656428822154526901524485

/-- Exact error count `e = n - A` and excess `g = A - D`. -/
theorem lf_params :
    nLen - hits = 524287869 ∧
    hits - degBound = 12583044 := by
  norm_num [nLen, hits, degBound]

/-- At `r + s = 133` and `61 ≤ r ≤ 72`, `s` lies in `[61, 72]`. -/
theorem lf_split_range (r s : ℕ) (hsum : r + s = 133) (hlo : 61 ≤ r) (hhi : r ≤ 72) :
    61 ≤ s ∧ s ≤ 72 := by
  omega

/-- From `d_V ≥ s + 4` and `dim V^2 ≥ 2s + 5`, we have `dim V^2 ≥ s + 5` for all `s`. -/
theorem lf_dim_v2_ge (s dV dimV2 : ℕ) (hd : s + 4 ≤ dV) (hv : 2 * s + 5 ≤ dimV2) :
    s + 4 ≤ dV ∧ s + 5 ≤ dimV2 := by
  omega

/-- From `m = s + 1`, the rational-function shift bound gives `dim(V + tV) ≥ s + 4`. -/
theorem lf_shift_dim_bound (s m dimVt : ℕ) (hm : m = s + 1) (h : m + 3 ≤ dimVt) :
    s + 4 ≤ dimVt := by
  omega

/-- Budget `B` strictly exceeds `2^126`. -/
theorem lf_budget_gt_2p126 : 2 ^ 126 < budgetB := by
  norm_num [budgetB]

end ArkLib.Research.ProximityGap.Frontier.LocatorFibres
