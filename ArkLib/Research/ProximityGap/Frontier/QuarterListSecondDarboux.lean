/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Second-prime quarter-rate safety at the cubic interpolation pivot
(`quarter-list-second-darboux.md`)

Standalone Mathlib-only formalization of the inverse-chart pole-order identity, the degree-five
vs Riemann-Hurwitz pole-order contradiction, and the exact `547,807,172`-error parameter checks
from `docs/research/proximity-gap/quarter-list-second-darboux.md`
(`scripts/probes/probe_quarter_second_darboux.py`):

1. **`total_pole_order_eq_max`:** proves `dB + max 0 ((dA : ℤ) - 2 - dB) = max (dB : ℤ) (dA - 2)`
   (accounting for finite poles `dB` and the pole at infinity of `Z^2 A(1/Z) / B(1/Z)`), and
   `3 <= max (dB : ℤ) (dA - 2)` whenever `dA = 5 ∨ dB = 4`.
2. **`degree_five_pole_contradiction`:** proves that if `m * (nullity - 1) <= M - 1` with
   `M = 2,066,952,990` and `nullity = 755,385,698`, then `m <= 2`, so any Riemann-Hurwitz pole
   budget `<= 2 * m - 2` is strictly below `max (dB : ℤ) (dA - 2)` whenever `dA = 5 ∨ dB = 4`.
3. **`second_darboux_inverse_chart`:** over any field `K`, verifies that for `Z != 0`,
   `A(1/Z) = revA / Z^dA`, `B(1/Z) = revB / Z^dB` with `revB != 0`,
   `Z^2 * A(1/Z) / B(1/Z) = Z^((dB + 2 : ℤ) - dA) * (revA / revB)`.
4. **`second_darboux_params`:** verifies `n = 2^30`, `d = n / 4 - 1`, `L = n / 40`, `b = 23`,
   `t = n - 547,807,172`, `M = 2 n - 3 L - b = 2,066,952,990`,
   `M - 1,311,567,292 = 755,385,698`, `547,807,173 - 543,870,915 = 3,936,258`,
   `4 + 6 d + 3 L + b <= 2 n`, and `(n - d) / (t - d) + 3 L + b <= 2 n`.

This file does NOT formalize the order-12 primary / order-20000 cofactor tables, the existence
or separability of the first integral `T`, Riemann-Hurwitz on `P^1`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListSecondDarboux

/-! ### 1. Total pole order on `P^1` equals `max(deg B, deg A - 2)` -/

theorem total_pole_order_eq_max (dA dB : ℕ) :
    (dB : ℤ) + max 0 ((dA : ℤ) - 2 - dB) = max (dB : ℤ) ((dA : ℤ) - 2) ∧
    (dA = 5 ∨ dB = 4 → 3 ≤ max (dB : ℤ) ((dA : ℤ) - 2)) := by
  constructor
  · omega
  · intro h; rcases h with rfl | rfl <;> omega

/-! ### 2. Degree-five vs Riemann-Hurwitz pole-order contradiction -/

theorem degree_five_pole_contradiction (dA dB m : ℕ)
    (hdeg : dA = 5 ∨ dB = 4)
    (hm : m * (755385698 - 1) ≤ 2066952990 - 1) :
    m ≤ 2 ∧
    (2 * (m : ℤ) - 2 < max (dB : ℤ) ((dA : ℤ) - 2)) := by
  have hm2 : m ≤ 2 := by omega
  refine ⟨hm2, ?_⟩
  rcases hdeg with rfl | rfl <;> omega

/-! ### 3. Inverse-chart scaling `Z^2 A(1/Z) / B(1/Z)` -/

theorem second_darboux_inverse_chart {K : Type*} [Field K] (Z revA revB : K) (dA dB : ℕ)
    (hZ : Z ≠ 0) (hB : revB ≠ 0) :
    Z ^ 2 * (revA / Z ^ dA) / (revB / Z ^ dB) =
      Z ^ ((dB : ℤ) + 2 - dA) * (revA / revB) := by
  have h1 : Z ^ ((dB : ℤ) + 2 - dA) = Z ^ (dB + 2) / Z ^ dA := by
    rw [show (dB : ℤ) + 2 - dA = ↑(dB + 2) - ↑dA by push_cast; ring,
      zpow_sub₀ hZ, zpow_natCast, zpow_natCast]
  rw [h1]
  have hdA : Z ^ dA ≠ 0 := pow_ne_zero dA hZ
  have hdB : Z ^ dB ≠ 0 := pow_ne_zero dB hZ
  rw [pow_add]
  field_simp [hZ, hB, hdA, hdB]

/-! ### 4. Exact parameters at `547,807,172` safe errors -/

theorem second_darboux_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let t : ℕ := n - 547807172
    let L : ℕ := n / 40
    let b : ℕ := 23
    let M : ℕ := 2 * n - 3 * L - b
    M = 2066952990 ∧
    M - 1311567292 = 755385698 ∧
    547807173 - 543870915 = 3936258 ∧
    4 + 6 * d + 3 * L + b ≤ 2 * n ∧
    (n - d) / (t - d) + 3 * L + b ≤ 2 * n ∧
    (2066952990 - 1) / (755385698 - 1) < 3 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterListSecondDarboux
