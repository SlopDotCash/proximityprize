/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Regular trajectories at weights eight to ten with 722,350,000 hits (`affine-722350.md`)

Standalone Mathlib-only formalization of the algebraic surplus, quadratic-endpoint, grade-window,
and quoted table-parameter checks from `docs/research/proximity-gap/affine-722350.md`:

1. **`affine_surplus_positivity`:** over `ℚ`, if `0 < slope` and `e ≥ 1 + ⌊-FA / slope⌋`, then
   `0 < FA + (e : ℚ) * slope`.
2. **`quadratic_nonneg_on_unit_interval`:** over `ℚ`, if `0 ≤ I`, `0 ≤ I + T + Q`, `0 ≤ Q`, and
   `(-2 * Q < T → T < 0 → T^2 ≤ 4 * I * Q)`, then `0 ≤ I + T * p + Q * p^2` for every `p ∈ [0, 1]`.
3. **`affine_722350_params_and_table`:** verifies on quoted literals from `affine-722350.md`:
   - `gamma = 722350000 - (2^29 - 1) + 4 = 185479093`,
   - the 7 population-table rows cover `44` triples and every bound is strictly below
     `146759943553630590310599705471681762236`,
   - `b > (rho + 1) * (10 + 26)` and positivity of `Z' - rho * z` and `FA` on both displayed
     `(w, d) = (10, 26)` rows (`q = 1, 2`, `rho = 1964 - 2 * q`, `b = 141150 + 20 * rho`),
   - height cost `8 * 448490000 ≤ 4 * 10^9`,
   - total signed comparison count `32 + 0 + 20 + 98 + 332 = 482`,
   - `44 ≤ 2 * 22 + x ≤ 52` for all `x ≤ 8`,
   - forced excesses `340244196 > 285294329` and `878242390 > 285294329`,
   - strictly descending deficit endpoints (to `0`) and strictly ascending variance thresholds
     (from `0`) for both `d = 21` (6 ranges) and `d = 22` (12 ranges),
   - `19404912218598636550780397634560000 < 273853349350039637214105497415680011`.

This file does NOT formalize the triangular rank equality, the local monomial counts `(Z, T, U, R)`,
the `1208`-partition / `567386`-state moment replay, the `482` signed comparisons, the
`790` / `984` weighted-range replays, or `scripts/probes/fourth_order_lists/affine_722350.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Affine722350

/-! ### 1. Exact threshold for positive affine excess surplus -/

theorem affine_surplus_positivity (FA slope : ℚ) (e : ℤ)
    (hslope : 0 < slope) (he : 1 + ⌊-FA / slope⌋ ≤ e) :
    0 < FA + (e : ℚ) * slope := by
  have hlt : -FA / slope < (e : ℚ) := by
    have hfl : -FA / slope < (⌊-FA / slope⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have hcast : ((⌊-FA / slope⌋ : ℚ) + 1) ≤ (e : ℚ) := by
      have h' : (⌊-FA / slope⌋ + 1 : ℤ) ≤ e := by omega
      exact_mod_cast h'
    exact hfl.trans_le hcast
  have hmul : -FA < (e : ℚ) * slope := (div_lt_iff₀ hslope).mp hlt
  linarith

/-! ### 2. Nonnegativity of a convex quadratic on `[0, 1]` -/

theorem quadratic_nonneg_on_unit_interval (I T Q p : ℚ)
    (hI : 0 ≤ I) (h1 : 0 ≤ I + T + Q) (hQ : 0 ≤ Q)
    (hdisc : -2 * Q < T → T < 0 → T ^ 2 ≤ 4 * I * Q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ I + T * p + Q * p ^ 2 := by
  by_cases hT0 : 0 ≤ T
  · nlinarith
  · push Not at hT0
    by_cases hT2 : T ≤ -2 * Q
    · have hfac : (1 - p) * (T + Q * (1 + p)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
      nlinarith
    · push Not at hT2
      have hQpos : 0 < Q := by linarith
      have hd : T ^ 2 ≤ 4 * I * Q := hdisc hT2 hT0
      have hsq : 0 ≤ (2 * Q * p + T) ^ 2 := sq_nonneg _
      nlinarith

/-! ### 3. Parameters and quoted table checks -/

private def popRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 8, 21, 36, 273853349350039637214105497415680011),
    (1, 9, 24, 24, 7757159263955670273527207422825267248),
    (1, 9, 25, 33, 91206750957855077202252978487910400),
    (1, 10, 22, 25, 3483333523781768938314996249002120584),
    (2, 10, 22, 25, 6966667047563537876629992498004241117),
    (1, 10, 26, 30, 110224504993219313308713841701068800),
    (2, 10, 26, 30, 220449009986438626617427683402137600) ]

private def d21A : List ℕ := [50960398, 41731582, 31724003, 20868667, 9094646, 0]
private def d21J : List ℕ := [0, 2793, 5756, 8970, 12456, 16238]

private def d22A : List ℕ :=
  [48307367, 45388719, 42161571, 38590010, 34639594, 30272439,
    25440326, 20095039, 14184914, 7647958, 415288, 0]
private def d22J : List ℕ :=
  [0, 908, 1845, 2882, 4029, 5297, 6700, 8252, 9968, 11866, 13966, 16288]

theorem affine_722350_params_and_table :
    let gamma : ℕ := 722350000 - (2 ^ 29 - 1) + 4
    let req : ℕ := 146759943553630590310599705471681762236
    gamma = 185479093 ∧
    (popRows.map (fun r => r.2.2.2.1 - r.2.2.1 + 1)).sum = 44 ∧
    popRows.all (fun r => r.2.2.2.2 < req) = true ∧
    (∀ q ∈ ({1, 2} : Finset ℕ),
      let rho := 1964 - 2 * q
      let b := 141150 + 20 * rho
      (rho + 1) * (10 + 26) < b) ∧
    (0 < 1097116516574407931155 ∧ 0 < 45161712214865597563514956166) ∧
    (0 < 1091276599036895526623 ∧ 0 < 37901220546895201861047541412) ∧
    8 * 448490000 ≤ 4 * 10 ^ 9 ∧
    32 + 0 + 20 + 98 + 332 = 482 ∧
    (∀ x : ℕ, x ≤ 8 → 44 ≤ 2 * 22 + x ∧ 2 * 22 + x ≤ 52) ∧
    (285294329 < 340244196 ∧ 285294329 < 878242390) ∧
    (d21A.length = 6 ∧ d21J.length = 6 ∧ d21A.Pairwise (· > ·) ∧ d21J.Pairwise (· < ·)) ∧
    (d22A.length = 12 ∧ d22J.length = 12 ∧ d22A.Pairwise (· > ·) ∧ d22J.Pairwise (· < ·)) ∧
    19404912218598636550780397634560000 < 273853349350039637214105497415680011 := by
  refine ⟨by norm_num, by decide, by decide, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, fun x hx => by omega, by norm_num, by decide, by decide, by norm_num⟩
  intro q hq
  fin_cases hq <;> norm_num

end ArkLib.Research.ProximityGap.Frontier.Affine722350
