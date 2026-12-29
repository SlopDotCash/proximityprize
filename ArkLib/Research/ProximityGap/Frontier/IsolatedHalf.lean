-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/isolated-half.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.IsolatedHalf

/-!
# Isolated Trajectories at Half Rate

Standalone verification of the exact primary interpolation cutoffs and margins
from `isolated-half.md` for `n = 2^30`, `k = 2^29`, `D = k - 1`.
-/

/-- Block length `n = 2^30`. -/
def nLen : ℤ := 2 ^ 30

/-- Degree bound `D = 2^29 - 1`. -/
def degBound : ℤ := 2 ^ 29 - 1

/-- Primary jet count `Z_4`. -/
def Z4 : ℤ := 35744119536330

/-- Primary total-degree moment `P_4`. -/
def P4 : ℤ := 67234741119461908

/-- Primary unrestricted local rank `R_4`. -/
def R4 : ℤ := 22284970819705743

/-- Profile 1 (`e = 350,213,360`, `A = 723,528,464`, `ℓ = 36`): cutoff and margin. -/
theorem ih_profile1 :
    2330 * (723528464 : ℤ) - 35 * (723528464 - degBound) = 1679288306765 ∧
    (1679288306765 : ℤ) * (Z4 - 1) - degBound * P4 - nLen * R4 = 41575389304112265 := by
  norm_num [degBound, nLen, Z4, P4, R4]

/-- Profile 1 fails at one fewer agreement with unchanged multiplicity `ℓ = 36`. -/
theorem ih_profile1_minus_one :
    (2330 * (723528463 : ℤ) - 35 * (723528463 - degBound)) * (Z4 - 1)
      - degBound * P4 - nLen * R4 = -40457365031762790 := by
  norm_num [degBound, nLen, Z4, P4, R4]

/-- Profile 2 (`e = 350,250,000`, `A = 723,491,824`, `ℓ = 35`): cutoff and margin. -/
theorem ih_profile2 :
    2330 * (723491824 : ℤ) - 34 * (723491824 - degBound) = 1679390838878 ∧
    (1679390838878 : ℤ) * (Z4 - 1) - degBound * P4 - nLen * R4
      = 3664961678773696745442 := by
  norm_num [degBound, nLen, Z4, P4, R4]

/-- Profile 3 (`e = 350,270,000`, `A = 723,471,824`, `ℓ = 35`): cutoff and margin. -/
theorem ih_profile3 :
    2330 * (723471824 : ℤ) - 34 * (723471824 - degBound) = 1679344918878 ∧
    (1679344918878 : ℤ) * (Z4 - 1) - degBound * P4 - nLen * R4
      = 2023591709665469065442 := by
  norm_num [degBound, nLen, Z4, P4, R4]

/-- Exact error-plus-agreement sum for the strongest profile (`350,270,000` errors). -/
theorem ih_error_sum : (723471824 : ℤ) + 350270000 = nLen := by
  norm_num [nLen]

end ArkLib.Research.ProximityGap.Frontier.IsolatedHalf
