/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Rate-eighth safety at 656,056,254 errors (`rate-eighth-eight-degree-safety.md`)

Standalone Mathlib-only formalization of the interpolation degree condition for `(3, 8, 4170)`
and `(4, 12, 63)`, the large-head core threshold `L = 1281360`, the four-head collinearity check
`4 * C > n + 4 * d`, the branch Hessian surplus inequality `3*nu + 1 - e_P >= 8*nu/3` and
`3*nu + e_P - 2*sigma >= 8*nu/3`, and the exact table/endpoint arithmetic at `n = 2 ^ 30` from
`docs/research/proximity-gap/rate-eighth-eight-degree-safety.md`:

1. **`branch_hessian_surplus`:** for `nu : ℚ` and `eP sigma : ℕ`:
   - if `2 ≤ eP` and `3 * (eP - 1) ≤ nu`, proves `8 * nu / 3 ≤ 3 * nu + 1 - eP`;
   - if `2 ≤ sigma`, `sigma < eP`, and `3 * (sigma - 1) ≤ nu`, proves
     `8 * nu / 3 ≤ 3 * nu + eP - 2 * sigma`;
   - if `2 ≤ eP` and `0 ≤ nu`, proves `8 * nu / 3 ≤ 3 * nu + eP - 2`.
2. **`interpolation_existence_checks`:** verifies the exact integer inequality
   `n * ∑ j ∈ range l, (l - j) * (h - j + 1) < ∑ j ∈ range (b0 + 1), (h - j + 1) * (l * t - j * d)`
   for both `(l, b0, h) = (3, 8, 4170)` and `(l, b0, h) = (4, 12, 63)` at `n = 2 ^ 30`,
   `d = n / 8 - 1`, `t = 417685570`.
3. **`large_head_and_endpoint_checks`:** verifies at `n = 2 ^ 30`, `d = n / 8 - 1`,
   `t = 417685570`, `e = n - t`, `L = 1 + e / 512`, `C = t - 511`:
   - `e = 656056254` and `e + 1 = 656056255`,
   - `656056255 - 637534204 = 18522051`,
   - `L = 1281360`,
   - `n + 4 * d < 4 * C`,
   - `4170 * 63 = 262710`,
   - `4170 + 3 * (e + 1) + 90025074 = 2058198009` and `2058198009 < 2 * n`.

This file does NOT formalize the plane Bézout step, the 4096-witness collinearity extraction, the
Jacobian-power matrix proof, the jet-multiplier resultant bound, or
`scripts/probes/probe_rate_eighth_terminal_new_floor.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.RateEighthEightDegreeSafety

/-! ### 1. Branch Hessian order lower bounds for arbitrary `b` -/

theorem branch_hessian_surplus (nu : ℚ) (eP sigma : ℕ) :
    (2 ≤ eP → (3 * ((eP : ℚ) - 1)) ≤ nu → 8 * nu / 3 ≤ 3 * nu + 1 - (eP : ℚ)) ∧
    (2 ≤ sigma → sigma < eP → (3 * ((sigma : ℚ) - 1)) ≤ nu →
      8 * nu / 3 ≤ 3 * nu + (eP : ℚ) - 2 * (sigma : ℚ)) ∧
    (2 ≤ eP → 0 ≤ nu → 8 * nu / 3 ≤ 3 * nu + (eP : ℚ) - 2) := by
  refine ⟨fun he hnu => by linarith, fun hs hlt hnu => ?_, fun he hnu => ?_⟩
  · have hq : (sigma : ℚ) + 1 ≤ (eP : ℚ) := by exact_mod_cast (by omega : sigma + 1 ≤ eP)
    linarith
  · have hq : (2 : ℚ) ≤ (eP : ℚ) := by exact_mod_cast he
    linarith

/-! ### 2. Multiplicity-`l` interpolation dimension inequalities -/

theorem interpolation_existence_checks :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t : ℕ := 417685570
    (n * ∑ j ∈ Finset.range 3, (3 - j) * (4170 - j + 1) <
      ∑ j ∈ Finset.range 9, (4170 - j + 1) * (3 * t - j * d)) ∧
    (n * ∑ j ∈ Finset.range 4, (4 - j) * (63 - j + 1) <
      ∑ j ∈ Finset.range 13, (63 - j + 1) * (4 * t - j * d)) := by
  norm_num [Finset.sum_range_succ]

/-! ### 3. Large-head threshold, four-head collinearity, and `j = 3` budget -/

theorem large_head_and_endpoint_checks :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t : ℕ := 417685570
    let e : ℕ := n - t
    let L : ℕ := 1 + e / 512
    let C : ℕ := t - 511
    e = 656056254 ∧
    e + 1 = 656056255 ∧
    656056255 - 637534204 = 18522051 ∧
    L = 1281360 ∧
    n + 4 * d < 4 * C ∧
    4170 * 63 = 262710 ∧
    4170 + 3 * (e + 1) + 90025074 = 2058198009 ∧
    2058198009 < 2 * n := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.RateEighthEightDegreeSafety
