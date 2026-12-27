/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Low-degree parameters and quarter-rate list safety (`quarter-list-moving-jets.md`)

Standalone Mathlib-only formalization of the simple-root lower bound, odd-contact pointwise
inequality, contact-margin slope/monotonicity bound, and all exact verification inequalities
from `docs/research/proximity-gap/quarter-list-moving-jets.md`
(`scripts/probes/probe_quarter_list_moving_jets.py`):

1. **`simple_roots_and_odd_contact`:** proves `2 * distinct - deg <= simple` (from
   `simple + 2 * (distinct - simple) <= deg`), the multiple-root cap `multiple <= deg - distinct`,
   and the pointwise inequality `a - (a % 2) <= 2 * (a - 1)` for every natural `a >= 1`.
2. **`contact_margin_mono_in_D`:** proves that once `slope >= 0` and the doubled contact surplus
   `slope * D0 - (r - 2) * 2 u - 3 J - 2 mult * r - 4 e > 0` holds at the base degree floor `D0`,
   it holds strictly for every `D >= D0`, and implies
   `((r - 2) (D - 2 u) - 3 D - J) / 2 - mult * r - J > 2 e + (zDeg + 4 wDeg) D`.
3. **`moving_jets_verify_536870914`:** verifies the full parameter tuple
   `(n = 2^30, exceptional = 3080, sections = 1,072,766,345, r = 159, rank = 160, zDeg = 30,
   wDeg = 8)` from `probe_quarter_list_moving_jets.py`: `u = 1538`, `n - 6156`, `D = 536867834`,
   positive doubled margin, interpolation dimension, derivative resultant `< D`, and isolated-jet
   Bezout bound `< component`.
4. **`moving_jets_uniform_constants`:** verifies all exact uniform constants from
   `verify_uniform_constants()` (fourth-moment cap, uniform contact count, uniform resultant,
   uniform isolated jets, agreement floor / diagonal gap / support entry bound for rates
   `1/2, 1/8, 1/16`, and uniform fourth-moment contradiction).

This file does NOT formalize the complementary-pair pencil extraction, the hyperelliptic double
cover or Riemann-Hurwitz differential pole count, the fourth-moment proof itself, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListMovingJets

/-! ### 1. Simple-root lower bound and odd-contact pointwise inequality -/

theorem simple_roots_and_odd_contact (simple distinct deg a : ℕ)
    (h1 : simple ≤ distinct) (h2 : simple + 2 * (distinct - simple) ≤ deg) (ha : 1 ≤ a) :
    2 * distinct ≤ deg + simple ∧
    distinct - simple ≤ deg - distinct ∧
    a - a % 2 ≤ 2 * (a - 1) := by
  omega

/-! ### 2. Contact-margin monotonicity in the pole degree `D` -/

theorem contact_margin_mono_in_D (r u J mult e zDeg wDeg D0 D : ℚ)
    (hD : D0 ≤ D)
    (hslope : 0 ≤ r - 5 - 2 * (zDeg + 4 * wDeg))
    (hbase : 0 < (r - 5 - 2 * (zDeg + 4 * wDeg)) * D0 -
      (r - 2) * (2 * u) - 3 * J - 2 * mult * r - 4 * e) :
    2 * e + (zDeg + 4 * wDeg) * D <
      ((r - 2) * (D - 2 * u) - 3 * D - J) / 2 - mult * r - J := by
  have hstep : 0 ≤ (r - 5 - 2 * (zDeg + 4 * wDeg)) * (D - D0) := mul_nonneg hslope (by linarith)
  linarith

/-! ### 3. Concrete parameter verification at `536,870,914` errors -/

theorem moving_jets_verify_536870914 :
    let n : ℕ := 2 ^ 30
    let exc : ℕ := 3080
    let sections : ℕ := 1072766345
    let r : ℕ := 159
    let rank : ℕ := 160
    let zDeg : ℕ := 30
    let wDeg : ℕ := 8
    let u : ℕ := (exc - 4) / 2
    let mult : ℕ := exc - 4
    let D : ℕ := (n - 2 * exc + 4 + 1) / 2
    let b : ℕ := zDeg + wDeg
    let e : ℕ := rank * b * u
    let J : ℕ := 2 * u * (r * (r - 1) / 2)
    let slope : ℕ := r - 5 - 2 * (zDeg + 4 * wDeg)
    let bezout : ℕ := b * b * (1 + 2 * u)
    let comp : ℕ := (sections + b - 1) / b
    u = 1538 ∧
    mult = 3076 ∧
    D = 536867834 ∧
    (n - 4) - 2 * (exc - 4) = n - 6156 ∧
    (r - 2) * (2 * u) + 3 * J + 2 * mult * r + 4 * e < slope * D ∧
    r = rank - 1 ∧
    rank ≤ (zDeg + 1) * (wDeg + 1) ∧
    (2 * wDeg - 1) * e < D ∧
    bezout < comp ∧
    r ≤ comp := by
  norm_num

/-! ### 4. Uniform constant checks across rates `1/2`, `1/8`, `1/16` -/

private def rateOk (q : ℕ) (agr : ℚ) : Bool :=
  let rate : ℚ := 1 / (q : ℚ)
  let gap : ℚ := agr - rate
  decide (
    (agr + 1 / 1000) ^ 2 ≤ rate - 1 / (2 ^ 46 : ℚ) ∧
    1 / 8 ≤ gap ∧
    (rate - max 0 (2 * agr - 1)) / gap ≤ 3 / 4)

theorem moving_jets_uniform_constants :
    let lenPerH : ℕ := 2 ^ 26
    let contactLoss : ℕ := 157 * 8 + 24 * (159 * 158 / 2) + 16 * 159 + 4 * 160 * 38 * 4
    2 * 25 ^ 2 * 26 ^ 2 < 2 ^ 20 ∧
    contactLoss < 10 * lenPerH ∧
    3 * 15 * 160 * 38 * 4 < lenPerH ∧
    100 * 38 ^ 3 * 9 < lenPerH ∧
    rateOk 2 (7 / 10) = true ∧
    rateOk 8 (1 / 3) = true ∧
    rateOk 16 (1 / 5) = true ∧
    2 * 49 ^ 2 * 50 ^ 2 < 7 * 2 ^ 46 / 16 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩ <;>
    (unfold rateOk; norm_num)

end ArkLib.Research.ProximityGap.Frontier.QuarterListMovingJets
