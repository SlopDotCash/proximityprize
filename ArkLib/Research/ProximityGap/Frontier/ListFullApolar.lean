-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-full-apolar.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListFullApolar

/-!
# An Over-Budget List with Maximum Apolar Degree

Standalone parameter and exact list-size verification from
`list-full-apolar.md` (`h = 2^21`, `n = 512h`, `k = 32h`, `s = 34h`).
-/

/-- Fibre size `h = 2^21`. -/
def fibreH : ℕ := 2 ^ 21

/-- Exhibited list size at `71,303,167` agreements. -/
def listSize : ℕ := 7471588302947846213109645396204918836509

/-- Exact block length, dimension, agreement cutoff, and apolar degree `N = 2d`. -/
theorem lfa_params :
    512 * fibreH = 2 ^ 30 ∧
    32 * fibreH = 2 ^ 26 ∧
    34 * fibreH - 1 = 71303167 ∧
    512 * fibreH - 32 * fibreH = 2 * (240 * fibreH) := by
  norm_num [fibreH]

/-- The exhibited list strictly exceeds `2^132`. -/
theorem lfa_list_gt_2p132 : 2 ^ 132 < listSize := by
  norm_num [listSize]

/-- First budget failure error count at `s - 1 = 71,303,167` agreements
(`k - 17,394 = 67,091,470` on 32 fibres). -/
theorem lfa_error_split :
    32 * fibreH - 17394 = 67091470 ∧
    71303167 + 1002438657 = 2 ^ 30 := by
  norm_num [fibreH]

/-- Maximum apolar degree `d = 240h = 503,316,480`. -/
theorem lfa_apolar_deg : 240 * fibreH = 503316480 := by
  norm_num [fibreH]

/-- Ordinary-label partition: `|I| = 273`, `|J| = 238`, plus `1` reserved fibre = `512`. -/
theorem lfa_label_partition : (511 - 239 + 1) + 238 + 1 = 512 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListFullApolar
