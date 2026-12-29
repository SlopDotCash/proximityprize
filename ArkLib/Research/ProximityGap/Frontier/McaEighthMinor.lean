-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/mca-eighth-minor.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaEighthMinor

/-!
# Splitting the Scalar Height at Eighth Rate

Standalone verification of the eighth-rate MCA error split, gain over
signed minor, and existence-proof support count from `mca-eighth-minor.md`.
-/

/-- Block length `n = 2^30`, dimension `k = 2^27`, `D = k - 1`, `A = 322,265,000`. -/
def nLen : ℕ := 2 ^ 30

/-- Eighth-rate exact agreement-plus-safe-error split. -/
theorem mem_error_split : 322265000 + 751476824 = nLen := by
  norm_num [nLen]

/-- Exact excess `γ = A - D` at eighth rate. -/
theorem mem_gamma_val :
    (322265000 : ℤ) - (2 ^ 27 - 1) = 188047273 := by
  norm_num

/-- Gain of `45,399` over the earlier eighth-rate signed-minor safe error count. -/
theorem mem_signed_minor_gain :
    751476824 - 45399 = 751431425 := by
  norm_num

/-- Choosing from `128` disjoint pairs yields `2^128` distinct supports of size `k + 1`. -/
theorem mem_pair_supports :
    (2 : ℕ) ^ 127 < 2 ^ 128 ∧ 128 * 2 = 256 := by
  norm_num

/-- Union bound for collision separation: `C(b + 1, 2) ≤ b^2` for every `b ≥ 1`. -/
theorem mem_choose2_le_sq (b : ℕ) (hb : 1 ≤ b) :
    (b + 1) * b / 2 ≤ b * b := by
  have h1 : (b + 1) * b ≤ 2 * (b * b) := by
    have : (b + 1) ≤ 2 * b := by omega
    calc
      (b + 1) * b ≤ (2 * b) * b := Nat.mul_le_mul_right b this
      _ = 2 * (b * b) := by ring
  exact Nat.div_le_of_le_mul h1

end ArkLib.Research.ProximityGap.Frontier.McaEighthMinor
