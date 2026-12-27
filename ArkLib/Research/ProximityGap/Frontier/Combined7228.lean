/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Half-rate safety at 722,800,000 agreements (`combined-7228.md`)

Standalone Mathlib-only formalization of the exact endpoint, gain, 61-case table count,
maximum-row-vs-required-population comparisons, and minimum-budget margin arithmetic from
`docs/research/proximity-gap/combined-7228.md`:

1. **`combined_7228_endpoint_checks`:** verifies at `n = 2 ^ 30`, `A = 722800000`,
   `D = 2 ^ 29 - 1`:
   - `n - A = 350941824` (safe error count),
   - `350941824 + 1 = 350941825` (first possible failing radius),
   - `350941825 - 350741825 = 200000` (gain over `723,000,000` proof),
   - `722800000 - 722000000 = 800000`.
2. **`combined_7228_case_count`:** verifies the nine table rows sum to exactly `61` cases:
   `1 + 3 + 5 + 12 + 11 + 6 + 12 + 8 + 3 = 61`.
3. **`combined_7228_table_vs_population`:** verifies every one of the 9 quoted table maxima and
   the terminal-plus-earlier charge are strictly below the required population
   `R = 151193809559160462672404024305490001058`, and verifies the overall ceiling plus margin:
   `146295311703084195092761508219863815351 + 7799875918874461336060646307037709134`
   equals the quoted minimum budget `154095187621958656428822154526901524485`.

This file does NOT formalize the primary multiplicity-35 interpolation proof, the 61 individual
fourth-order equation bounds, or `scripts/probes/fourth_order_lists/combined_7228.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Combined7228

/-! ### 1. Agreement/error endpoints and gain at `n = 2 ^ 30` -/

theorem combined_7228_endpoint_checks :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 722800000
    n - A = 350941824 ∧
    350941824 + 1 = 350941825 ∧
    350941825 - 350741825 = 200000 ∧
    A - 722000000 = 800000 := by
  norm_num

/-! ### 2. Exact count of 61 fourth-order equation cases -/

theorem combined_7228_case_count :
    1 + (20 - 18 + 1) + (25 - 21 + 1) + (22 - 11 + 1) + (18 - 8 + 1) + (12 - 7 + 1) +
      (22 - 11 + 1) + (17 - 10 + 1) + (11 - 9 + 1) = 61 := by
  norm_num

/-! ### 3. Table maxima vs required population and minimum-budget margin -/

theorem combined_7228_table_vs_population :
    let R : ℕ := 151193809559160462672404024305490001058
    let term : ℕ := 17087184798027051481202889304580086647
    let ceil : ℕ := 146295311703084195092761508219863815351
    let margin : ℕ := 7799875918874461336060646307037709134
    10673717648212172873668208086846590 < R ∧
    1191659135893973402112824238272426642 < R ∧
    215783627440885858516174893062186666 < R ∧
    7092903367614428862392379541584281619 < R ∧
    24670657103696676310805311486051479 < R ∧
    885192094753080833799693257555312649 < R ∧
    14185806735228857724784759083168563219 < R ∧
    131933751568319097314123167309781398 < R ∧
    590128063168720555866462171703541768 < R ∧
    term < R ∧
    ceil < R ∧
    0 < margin ∧
    ceil + margin = 154095187621958656428822154526901524485 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Combined7228
