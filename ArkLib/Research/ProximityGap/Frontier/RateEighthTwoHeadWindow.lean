/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact two-head window at rate one eighth (`rate-eighth-two-head-window.md`)

Standalone Mathlib-only formalization of all uniform-in-`n` arithmetic inequalities for
`16 ∣ n`, `n ≥ 2^30`, `k = n / 8`, `d = k - 1`, `t0 = (n + 3 * d + 4) / 3 + 1`, and `E = n - t0`
from `docs/research/proximity-gap/rate-eighth-two-head-window.md`:

1. **`rate_eighth_window_params` and `rate_eighth_window_n230`:** verify `11 * n ≤ 24 * t0`,
   `t0 ≤ 11 * n / 24 + 2`, `42 * t0 > 58 * d + 12 * n`, and at `n = 2^30`:
   `7 * n / 16 = 469762048`, `E = 581610154`, `2 * (E + 1) + 1 = 1163220311`, and
   `E - n / 2 = 44739242`.
2. **`cubic_exclusion_inequalities`:** with `s = 10000000`, `μ = 16`, `a = 16`, `η = n / 16`,
   `H = 57`, proves for all `n ≥ 2^30` with `16 ∣ n` and every `W < t0`, `R : ℚ`:
   - `5 * R ≤ 2 * n + 23 * W - 54 * d + 8 * η → R < (126 / 100) * n`,
   - `(s - 1) * (3 * μ * (11 * n / 24) - 3 * (n / 8)) > (s + 1) * μ * ((126 / 100) * n) +
      11 * n * Nat.choose (μ + 1) 2`,
   - `(s + 1) * (a * η - 3 * (n / 8)) >`
     `a * H * ((3 * a + 3) * a * ((77 / 24 - 9 / 8) * n + 20))`,
   - `7 * n / 8 - 10 > 3 * s + 22 + 110`.
3. **`quadratic_linear_and_core_exclusion`:** for all `n ≥ 2^30` with `16 ∣ n`,
   `e ≥ 7 * n / 16 - 1`, `t ≥ t0`, and `U : ℚ`:
   - `(2014 - 102) * (2 * (d : ℚ) - 70 * n / 2048) > 2014 * d`,
   - `174 * U ≥ 185 * (t0 : ℚ) - 11 * n → 144 * U / 174 > d`,
   - `(e + 1) + 2 * (e / 3 + 1) + 3 * 4128 + 11 < 2 * (e + 1) + 1`,
   - `n - 2 * t + 3 * d + 4 < t` (over `ℤ`, i.e. `n + 3 * d + 4 < 3 * t`).
4. **`attainment_threshold_check`:** for `B, e_star : ℕ` with `e_star = B / 2`, proves
   `2 * e_star ≤ B ∧ B < 2 * (e_star + 1)`, and for `7 * n / 16 ≤ e ≤ E + 1`, proves
   `max 0 (2 * (n - e - 1) - n) ≤ k - 2` (in `ℤ`: `2 * (n - e - 1) - n ≤ k - 2`) and
   `k ≤ n - e - 1`.

This file does NOT formalize the interpolation existence argument, the persistent-polar / Jacobian
rank theory from `second-prime-terminal-cubic.md`, the quadratic/secant factor classification, or
`scripts/probes/probe_rate_eighth_two_head_window.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.RateEighthTwoHeadWindow

/-! ### 1. Basic window bounds and `n = 2^30` values -/

theorem rate_eighth_window_params (n : ℕ) (h16 : 16 ∣ n) (hn : 2 ^ 30 ≤ n) :
    let k := n / 8
    let d := k - 1
    let t0 := (n + 3 * d + 4) / 3 + 1
    11 * n ≤ 24 * t0 ∧
    t0 ≤ 11 * n / 24 + 2 ∧
    58 * d + 12 * n < 42 * t0 := by
  dsimp only
  omega

theorem rate_eighth_window_n230 :
    let n : ℕ := 2 ^ 30
    let k : ℕ := n / 8
    let d : ℕ := k - 1
    let t0 : ℕ := (n + 3 * d + 4) / 3 + 1
    let E : ℕ := n - t0
    7 * n / 16 = 469762048 ∧
    E = 581610154 ∧
    2 * (E + 1) + 1 = 1163220311 ∧
    E - n / 2 = 44739242 := by
  norm_num

/-! ### 2. Cubic exclusion inequalities -/

theorem cubic_exclusion_inequalities (n W : ℕ) (R : ℚ)
    (h16 : 16 ∣ n) (hn : 2 ^ 30 ≤ n)
    (hW : W < (n + 3 * (n / 8 - 1) + 4) / 3 + 1) :
    let s : ℚ := 10000000
    let μ : ℕ := 16
    let a : ℚ := 16
    let η : ℚ := (n : ℚ) / 16
    let H : ℚ := 57
    (5 * R ≤ 2 * (n : ℚ) + 23 * (W : ℚ) - 54 * ((n / 8 - 1 : ℕ) : ℚ) + 8 * η →
      R < (126 / 100 : ℚ) * (n : ℚ)) ∧
    ((s + 1) * (μ : ℚ) * ((126 / 100 : ℚ) * (n : ℚ)) +
        11 * (n : ℚ) * (Nat.choose (μ + 1) 2 : ℚ) <
      (s - 1) * (3 * (μ : ℚ) * (11 * (n : ℚ) / 24) - 3 * ((n : ℚ) / 8))) ∧
    (a * H * ((3 * a + 3) * a * ((77 / 24 - 9 / 8 : ℚ) * (n : ℚ) + 20)) <
      (s + 1) * (a * η - 3 * ((n : ℚ) / 8))) ∧
    (3 * (10000000 : ℕ) + 22 + 110 < 7 * n / 8 - 10) := by
  dsimp only
  have hn_q : (1073741824 : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (show 1073741824 ≤ n by norm_num at hn ⊢; exact hn)
  have hW_nat : W ≤ 11 * n / 24 + 1 := by omega
  have hW_q : (W : ℚ) ≤ 11 * (n : ℚ) / 24 + 1 := by
    have h1 : (24 * W : ℕ) ≤ 11 * n + 24 := by omega
    have h2 : (24 : ℚ) * (W : ℚ) ≤ 11 * (n : ℚ) + 24 := by exact_mod_cast h1
    linarith
  have hd_q : ((n / 8 - 1 : ℕ) : ℚ) = (n : ℚ) / 8 - 1 := by
    have h8 : 8 * (n / 8) = n := by omega
    have hpos : 1 ≤ n / 8 := by omega
    rw [Nat.cast_sub hpos, Nat.cast_one]
    have : (8 : ℚ) * ((n / 8 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast h8
    linarith
  have hch : Nat.choose 17 2 = 136 := by decide
  rw [hch]
  refine ⟨fun hR => ?_, ?_, ?_, by omega⟩
  · rw [hd_q] at hR
    linarith
  · norm_num
    linarith
  · norm_num
    linarith

/-! ### 3. Quadratic, value-linear, and two-core inequalities -/

theorem quadratic_linear_and_core_exclusion (n e t : ℕ) (U : ℚ)
    (h16 : 16 ∣ n) (hn : 2 ^ 30 ≤ n)
    (he : 7 * n / 16 - 1 ≤ e)
    (ht : (n + 3 * (n / 8 - 1) + 4) / 3 + 1 ≤ t) :
    let d : ℕ := n / 8 - 1
    let t0 : ℕ := (n + 3 * d + 4) / 3 + 1
    (2014 * (d : ℚ) < (2014 - 102) * (2 * (d : ℚ) - 70 * (n : ℚ) / 2048)) ∧
    (185 * (t0 : ℚ) - 11 * (n : ℚ) ≤ 174 * U → (d : ℚ) < 144 * U / 174) ∧
    ((e + 1) + 2 * (e / 3 + 1) + 3 * 4128 + 11 < 2 * (e + 1) + 1) ∧
    ((n : ℤ) + 3 * (d : ℤ) + 4 < 3 * (t : ℤ)) := by
  dsimp only
  have hn_q : (1073741824 : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (show 1073741824 ≤ n by norm_num at hn ⊢; exact hn)
  have hd_q : ((n / 8 - 1 : ℕ) : ℚ) = (n : ℚ) / 8 - 1 := by
    have h8 : 8 * (n / 8) = n := by omega
    have hpos : 1 ≤ n / 8 := by omega
    rw [Nat.cast_sub hpos, Nat.cast_one]
    have : (8 : ℚ) * ((n / 8 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast h8
    linarith
  have ht0_q : 11 * (n : ℚ) / 24 ≤ (((n + 3 * (n / 8 - 1) + 4) / 3 + 1 : ℕ) : ℚ) := by
    have h1 : 11 * n ≤ 24 * ((n + 3 * (n / 8 - 1) + 4) / 3 + 1) := by omega
    have h2 : (11 : ℚ) * (n : ℚ) ≤ 24 * (((n + 3 * (n / 8 - 1) + 4) / 3 + 1 : ℕ) : ℚ) := by
      exact_mod_cast h1
    linarith
  refine ⟨?_, fun hU => ?_, by omega, by omega⟩
  · rw [hd_q]
    linarith
  · rw [hd_q]
    linarith

/-! ### 4. Attainment bounds and first-failure floor -/

theorem attainment_threshold_check (n e B : ℕ)
    (h16 : 16 ∣ n) (hn : 2 ^ 30 ≤ n)
    (he1 : 7 * n / 16 ≤ e)
    (he2 : e ≤ n - ((n + 3 * (n / 8 - 1) + 4) / 3 + 1) + 1) :
    2 * (B / 2) ≤ B ∧ B < 2 * (B / 2 + 1) ∧
    2 * ((n : ℤ) - (e : ℤ) - 1) - (n : ℤ) ≤ ((n / 8 : ℕ) : ℤ) - 2 ∧
    n / 8 ≤ n - e - 1 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.RateEighthTwoHeadWindow
