/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Fourth-power elimination with the final factor reserved (`quarter-fourth-reserved.md`)

Standalone Mathlib-only verification of the exact parameter identities, boundary inequalities,
threshold monotonicity, and quoted bill comparisons from
`docs/research/proximity-gap/quarter-fourth-reserved.md`:

1. **`quarter_fourth_reserved_params`:** verifies at `n = 2^30`, `k = 2^28`, `D = k - 1`,
   `A0 = 485643202`, `A = A0 - 4439`, and
   `B0 = 154095187621958656428822154526901524485`:
   - `A = 485638763`, `588103061 + A = n`, `4439 - 4382 = 57`,
   - `2 * (D + 2400000 + 3000000) = 547670910`,
   - `17520 + 46840 = 64360`,
   - the adjacent complete-bill bracket at `(170, 11, 4)` and `(171, 11, 4)` around `B0`,
   - the critical per-agreement surplus ratio at `(171, 7, 11D)` lies strictly in `(0, 1)`,
   - the terminal charge `131248348595358858291390173234222400000` exceeds `214 * k + n`,
   - the largest selected bill plus reported slack equals `B0`, with positive slack.
2. **`fourth_power_threshold_mono`:** for any `sumT n : ℕ`, `4439 * n < sumT` implies
   `4382 * n < sumT`; and for any `h : ℕ` with `171 ≤ h ≤ 214`, `h * k + n ≤ 214 * k + n`.
3. **`reserved_cap_bound`:** verifies for `m, A, D : ℕ` with `0 < D` and `0 < m * A` that
   `q = (m * A - 1) / D` is the exact greatest integer with `q * D < m * A`:
   `q * D < m * A ∧ m * A ≤ (q + 1) * D`.

This file does NOT formalize the MCA assembly, the Brion/Taylor counting identities, the
64,360-triple reservation traversal, the 521 local-order checks, or
`scripts/probes/probe_quarter_fourth_reserved.py` and its companion checkers. All multi-digit
bill and surplus values in `quarter_fourth_reserved_params` are quoted literals from the note.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterFourthReserved

/-! ### 1. Exact parameters and quoted bill comparisons -/

theorem quarter_fourth_reserved_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    let A0 : ℕ := 485643202
    let A : ℕ := A0 - 4439
    let B0 : ℕ := 154095187621958656428822154526901524485
    let num : ℚ := 368108181167295780275518964609054473
    let den : ℚ := 390958702686453596076546758099962560
    A = 485638763 ∧
    588103061 + A = n ∧
    4439 - 4382 = 57 ∧
    2 * (D + 2400000 + 3000000) = 547670910 ∧
    17520 + 46840 = 64360 ∧
    153695776357612594552154350423924281234 ≤ B0 ∧
    B0 < 154592133864508726339625248937275197496 ∧
    (0 < num / den ∧ num / den < 1) ∧
    214 * k + n < 131248348595358858291390173234222400000 ∧
    154089183120281963807756925108416314380 +
      6004501676692621065229418485210105 = B0 ∧
    0 < 6004501676692621065229418485210105 := by
  norm_num

/-! ### 2. Threshold and rational-count monotonicity -/

theorem fourth_power_threshold_mono (sumT n k h : ℕ)
    (hsum : 4439 * n < sumT) (hh : h ≤ 214) :
    4382 * n < sumT ∧ h * k + n ≤ 214 * k + n := by
  constructor
  · omega
  · have := Nat.mul_le_mul_right k hh
    omega

/-! ### 3. Auxiliary degree-cap identity -/

theorem reserved_cap_bound (m A D : ℕ) (hD : 0 < D) (hmA : 0 < m * A) :
    ((m * A - 1) / D) * D < m * A ∧
    m * A ≤ ((m * A - 1) / D + 1) * D := by
  have hdm : D * ((m * A - 1) / D) + (m * A - 1) % D = m * A - 1 := Nat.div_add_mod _ _
  have hrm : (m * A - 1) % D < D := Nat.mod_lt _ hD
  constructor
  · rw [mul_comm]
    omega
  · rw [Nat.succ_mul, mul_comm ((m * A - 1) / D) D]
    omega

end ArkLib.Research.ProximityGap.Frontier.QuarterFourthReserved
