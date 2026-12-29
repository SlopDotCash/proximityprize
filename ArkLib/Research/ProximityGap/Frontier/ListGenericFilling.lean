-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-generic-filling.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListGenericFilling

/-!
# Choosing a Filling with No Rational Second Coordinate of Moderate Degree

Standalone parameter and degree-composition checks from
`list-generic-filling.md` (`k = 2^27`, `n = 8k`, `t = 17k/16`, `m = 2^126 + 1`).
-/

/-- Dimension `k = 2^27`. -/
def dimK : ℕ := 2 ^ 27

/-- Block length `n = 8k = 2^30`. -/
def nLen : ℕ := 8 * dimK

/-- Exact block length, agreement cutoff `t = 17k/16`, and error count. -/
theorem lgf_params :
    nLen = 2 ^ 30 ∧
    17 * dimK / 16 = 142606336 ∧
    142606336 + 931135488 = nLen := by
  norm_num [nLen, dimK]

/-- Composing a degree-31 map with a degree-`2^59` map stays below `2^64`. -/
theorem lgf_composition_degree :
    31 * (2 ^ 59 : ℕ) < 2 ^ 64 := by
  norm_num

/-- Every degree `d ≤ 31` has positive slack below `32`. -/
theorem lgf_degree_slack (d : ℕ) (hd : d ≤ 31) : 1 ≤ 32 - d := by
  omega

/-- Excess agreement `t - k = k / 16 = 2^23`. -/
theorem lgf_excess :
    17 * dimK / 16 - dimK = 2 ^ 23 := by
  norm_num [dimK]

/-- List size `m = 2^126 + 1` satisfies `m - 1 = 2^126` and exceeds `2^126`. -/
theorem lgf_list_size :
    2 ^ 126 < (2 ^ 126 + 1 : ℕ) ∧ (2 ^ 126 + 1 : ℕ) - 1 = 2 ^ 126 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.ListGenericFilling
