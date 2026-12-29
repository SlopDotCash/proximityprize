-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/linear-hit-moment.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LinearHitMoment

/-!
# Hit Moments for the Half-Rate Linear Factor

Standalone verification of the tight-word and full-regular population bounds,
excess parameter, and length range from `linear-hit-moment.md`.
-/

/-- Tight-word regular solution upper bound. -/
def tightBound : ℕ := 996483743099279924361619691878711

/-- Full regular population upper bound at `A = 723,288,418`. -/
def fullBound : ℕ := 9322629441193913223119654327816901

/-- The tight-word bound is strictly below the full regular population bound. -/
theorem lhm_tight_lt_full : tightBound < fullBound := by
  norm_num [tightBound, fullBound]

/-- Exact error split at `n = 2^30`, `A = 723,288,418`. -/
theorem lhm_error_split : 723288418 + 350453406 = 2 ^ 30 := by
  norm_num

/-- `A = 723,288,418` lies strictly inside `[723,000,000, 723,500,000]`. -/
theorem lhm_A_in_range : 723000000 ≤ 723288418 ∧ 723288418 ≤ 723500000 := by
  norm_num

/-- Exact value of `γ = A - D + 4` at `A = 723,288,418`, `D = 2^29 - 1`. -/
theorem lhm_gamma_val :
    (723288418 : ℤ) - (2 ^ 29 - 1) + 4 = 186417511 := by
  norm_num

/-- Tight-word contact threshold `Δ + γ - U` increases with `Δ` and `γ`. -/
theorem lhm_tight_threshold_mono (d1 d2 g1 g2 U : ℤ) (hd : d1 ≤ d2) (hg : g1 ≤ g2) :
    d1 + g1 - U ≤ d2 + g2 - U := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.LinearHitMoment
