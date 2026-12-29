/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Contact Half Limit

Exact half-rate floor parameters, section-allocation inequalities, and
high-weight band identities from `docs/research/proximity-gap/contact-half-limit.md`.

Main results:
- `chl_params`: exact half-rate constants `n = 2^30`, `d = n / 2 - 1`,
  `E = 324049861`, `t = n - E = 749691963`, `L = n / 400 = 2684354`, and
  `b0 = 37`.
- `chl_section_allocation`: exact identities `U = n - 4 * L - b0 = 1063004371`
  and `G = U - M = 10435298` for `M = 1052569073`.
- `chl_weight_band`: `D0 = 11 * d - 2` and `D1 = 12 * d - 3` satisfy
  `D0 < D0 + d / 100 < D1` for `d = 2^29 - 1`.
- `chl_gains`: the improvements `1751` and `1720` errors are positive and
  `E` satisfies `E < E + 1 = 324049862`.
- `chl_order_penalty_mono`: the penalized order `a - b * (o - 1)` is antitone
  in the contact order `o >= 1`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate floor constants and group threshold `L = n / 400`. -/
theorem chl_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 2 - 1
    let E : ℕ := 324049861
    let t : ℕ := n - E
    let L : ℕ := n / 400
    d = 536870911 ∧ t = 749691963 ∧ L = 2684354 ∧ d < t := by
  norm_num

/-- Exact assigned-section counts `U = n - 4 * L - b0` and `G = U - M`. -/
theorem chl_section_allocation :
    let n : ℕ := 2 ^ 30
    let L : ℕ := n / 400
    let b0 : ℕ := 37
    let M : ℕ := 1052569073
    let U : ℕ := n - 4 * L - b0
    U = 1063004371 ∧ U - M = 10435298 := by
  norm_num

/-- Weight-band endpoints satisfy `D0 < D_* < 12 * d - 3`. -/
theorem chl_weight_band :
    let d : ℕ := 2 ^ 29 - 1
    let D0 : ℕ := 11 * d - 2
    let Dstar : ℕ := D0 + d / 100
    let D1 : ℕ := 12 * d - 3
    D0 < Dstar ∧ Dstar < D1 := by
  norm_num

/-- Positive error-count gains and first-failure lower bound `324049862`. -/
theorem chl_gains :
    (0 : ℕ) < 1751 ∧ (0 : ℕ) < 1720 ∧ (324049861 : ℕ) + 1 = 324049862 := by
  decide

/-- The penalized order `a - b * (o - 1)` is antitone in contact order `o >= 1`. -/
theorem chl_order_penalty_mono (a b o1 o2 : ℕ) (h1 : 1 ≤ o1) (h12 : o1 ≤ o2) :
    a - b * (o2 - 1) ≤ a - b * (o1 - 1) := by
  have hsub : o1 - 1 ≤ o2 - 1 := by omega
  have hmul : b * (o1 - 1) ≤ b * (o2 - 1) := Nat.mul_le_mul_left b hsub
  exact Nat.sub_le_sub_left hmul a

end ArkLib.Research.ProximityGap.Frontier
