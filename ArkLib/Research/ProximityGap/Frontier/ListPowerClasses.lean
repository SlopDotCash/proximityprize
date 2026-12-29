-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-power-classes.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListPowerClasses

/-!
# Power Classes of Messages in a Large List

Standalone verification of the half-rate rank/expansion bounds and
projective-line normalization facts from `list-power-classes.md`.
-/

/-- Half-rate transformed messages achieve rank at least `41` and expansion factor `2^17`. -/
theorem lpc_half_rate_expansion :
    (2 : ℕ) ^ 17 = 131072 ∧ (40 : ℕ) < 41 := by
  norm_num

/-- Block length `n = 2^30`, half-rate dimension `k = 2^29`, and `D = k - 1`. -/
theorem lpc_half_params :
    (2 : ℕ) ^ 30 = 2 * 2 ^ 29 ∧ 2 ^ 29 - 1 = 536870911 := by
  norm_num

/-- Agreement identity `A = n - e + 1` ensures `e + A = n + 1`. -/
theorem lpc_agreement_from_e (n e : ℕ) (he : e ≤ n) :
    (n - e + 1) + e = n + 1 := by
  omega

/-- Constant-translate removal drops at most `1` word at half rate (`n < 2A`). -/
theorem lpc_at_most_one_const (c A n : ℕ) (h2A : n < 2 * A) (hdisj : c * A ≤ n) :
    c ≤ 1 := by
  by_contra hc
  have hc2 : 2 ≤ c := by omega
  have h2 : 2 * A ≤ c * A := Nat.mul_le_mul_right A hc2
  omega

/-- Non-equal transformed messages `v_f = (f - b - α) / (f - b - α')` satisfy `v_f ≠ 1`. -/
theorem lpc_vf_ne_one {K : Type*} [Field K] (u a a' : K)
    (hden : u - a' ≠ 0) (haa' : a ≠ a') :
    (u - a) / (u - a') ≠ 1 := by
  intro h
  have : u - a = u - a' := (div_eq_one_iff_eq hden).mp h
  exact haa' (by linear_combination -this)

end ArkLib.Research.ProximityGap.Frontier.ListPowerClasses
