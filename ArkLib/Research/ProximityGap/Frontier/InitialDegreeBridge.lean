-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/initial-degree-bridge.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.InitialDegreeBridge

/-!
# Initial Degree Bridge at 722,283,000 Hits

Standalone parameter and monotonicity facts from `initial-degree-bridge.md`
for length `n = 2^30`, degree bound `D = 2^29 - 1`, and `A = 722,283,000`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℕ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def degBound : ℕ := 2 ^ 29 - 1

/-- Agreement count `A = 722,283,000`. -/
def hits : ℕ := 722283000

/-- Required residual trajectory threshold `R`. -/
def reqTraj : ℕ := 146759943553630590310599705471681762236

/-- Exact agreement-plus-error split at half rate. -/
theorem idb_error_split : hits + 351458824 = nLen := by
  norm_num [hits, nLen]

/-- Basic half-rate ordering `D < A < n`. -/
theorem idb_ordering : degBound < hits ∧ hits < nLen := by
  norm_num [degBound, hits, nLen]

/-- Agreement excess `A - D` at `722,283,000` hits. -/
theorem idb_excess : hits - degBound = 185412089 := by
  norm_num [hits, degBound]

/-- Relaxing a degree cut from `d` to `d'` can only increase any nonnegative count. -/
theorem idb_relax_monotone (c c' : ℕ) (h : c ≤ c') (gap : ℕ) (hg : c' ≤ c + gap) :
    c' - c ≤ gap := by
  omega

/-- The residual threshold exceeds `10^38`. -/
theorem idb_req_traj_lower : 10 ^ 38 < reqTraj := by
  norm_num [reqTraj]

end ArkLib.Research.ProximityGap.Frontier.InitialDegreeBridge
