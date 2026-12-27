/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Second-prime quarter-rate list safety at 61/125 agreement
(`quarter-list-second-quartic-darboux.md`)

Standalone Mathlib-only formalization of the leading-coefficient block mean-order bound, the
interval ordinate-degree reduction, the degree-five pole-order contradiction, and the exact
`549,755,813`-error parameter checks from
`docs/research/proximity-gap/quarter-list-second-quartic-darboux.md`
(`scripts/probes/probe_quarter_second_quartic_darboux.py`):

1. **`leading_coeff_block_mean_bound`:** over `ℚ`, for `n > 0`, `2 * d < n`, and `a1 <= a2`,
   proves monotonicity `a1 + 2 (D - 2 (d - 1) - a1 d) / n <= a2 + 2 (D - 2 (d - 1) - a2 d) / n`,
   and over `ℕ` proves `a * d <= D - 2 * d + 2` with `D <= (3 + i) * d - 3` (for `d >= 1`) forces
   `a <= i`.
2. **`radial_block_order_le`:** for all `a j : ℕ`, proves
   `a + j + min j 2 <= a + 2 * j`.
3. **`quartic_darboux_pole_contradiction`:** proves that `m * (693015856 - 1) <= 2040109447 - 1`
   forces `m <= 2`, so `2 * m - 2 < max dB (dA - 2)` whenever `dA = 5 ∨ dB = 4`.
4. **`second_quartic_darboux_params`:** verifies `n = 2^30`, `d = n / 4 - 1`,
   `t = (61 * n + 124) / 125 = 523,986,011 = n - 549,755,813`, `P = 11 * t`, `L = n / 40`,
   `b = 21`, `M = 2 n - 4 L - b = 2,040,109,447`, `M - 1,347,093,591 = 693,015,856`,
   `549,755,814 - 547,807,173 = 1,948,641`, `4 + 6 d + 4 L + b <= 2 n`,
   `(n - d) / (t - d) + 4 L + b <= 2 n`, and all adaptive-interval endpoints ordered
   (`3 (d - 1) <= P - 1`, `4 (d - 1) <= P - 1`, `6 d - 2 <= 12 d - 2 <= P - 1`).

This file does NOT formalize scalarization, the order-11 primary / six adaptive quotient rows /
order-6000 / order-3000 / order-20000 tables, differential descent, Riemann-Hurwitz, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListSecondQuarticDarboux

/-! ### 1. Leading-coefficient block mean-order monotonicity and degree cap -/

theorem leading_coeff_block_mean_bound (a1 a2 D d n : ℚ) (a i dN DN : ℕ)
    (hn : 0 < n) (h2d : 2 * d < n) (ha : a1 ≤ a2)
    (hdN : 1 ≤ dN) (hDN_lo : 2 * dN ≤ DN + 2)
    (hcap : a * dN ≤ DN - (2 * dN - 2)) (hhi : DN ≤ (3 + i) * dN - 3) :
    a1 + 2 * (D - 2 * (d - 1) - a1 * d) / n ≤ a2 + 2 * (D - 2 * (d - 1) - a2 * d) / n ∧
    a ≤ i := by
  constructor
  · have hdiff : (a2 + 2 * (D - 2 * (d - 1) - a2 * d) / n) -
        (a1 + 2 * (D - 2 * (d - 1) - a1 * d) / n) = (a2 - a1) * (n - 2 * d) / n := by
      field_simp [ne_of_gt hn]
      ring
    have hnn : 0 ≤ (a2 - a1) * (n - 2 * d) / n :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hn.le
    linarith
  · have h3 : 3 ≤ (3 + i) * dN := by nlinarith
    have hsplit : (3 + i) * dN = 2 * dN + (i + 1) * dN := by ring
    have h1 : a * dN < (i + 1) * dN := by omega
    have h2 : a < i + 1 := Nat.lt_of_mul_lt_mul_right h1
    omega

/-! ### 2. Radial block order inequality -/

theorem radial_block_order_le (a j : ℕ) : a + j + min j 2 ≤ a + 2 * j := by
  omega

/-! ### 3. Degree-five vs Riemann-Hurwitz pole-order contradiction -/

theorem quartic_darboux_pole_contradiction (dA dB m : ℕ)
    (hdeg : dA = 5 ∨ dB = 4)
    (hm : m * (693015856 - 1) ≤ 2040109447 - 1) :
    m ≤ 2 ∧
    (2 * (m : ℤ) - 2 < max (dB : ℤ) ((dA : ℤ) - 2)) := by
  have hm2 : m ≤ 2 := by omega
  refine ⟨hm2, ?_⟩
  rcases hdeg with rfl | rfl <;> omega

/-! ### 4. Exact parameters at `549,755,813` safe errors -/

theorem second_quartic_darboux_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let t : ℕ := (61 * n + 124) / 125
    let P : ℕ := 11 * t
    let L : ℕ := n / 40
    let b : ℕ := 21
    let M : ℕ := 2 * n - 4 * L - b
    t = 523986011 ∧
    n - t = 549755813 ∧
    M = 2040109447 ∧
    M - 1347093591 = 693015856 ∧
    (2040109447 - 1) / (693015856 - 1) < 3 ∧
    549755814 - 547807173 = 1948641 ∧
    4 + 6 * d + 4 * L + b ≤ 2 * n ∧
    (n - d) / (t - d) + 4 * L + b ≤ 2 * n ∧
    2 * d < n ∧
    3 * (d - 1) ≤ P - 1 ∧
    4 * (d - 1) ≤ P - 1 ∧
    6 * d - 2 ≤ 12 * d - 2 ∧
    12 * d - 2 ≤ P - 1 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterListSecondQuarticDarboux
