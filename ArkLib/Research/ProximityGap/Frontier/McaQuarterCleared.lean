/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A larger final equation at quarter rate (`mca-quarter-cleared.md`)

Standalone Mathlib-only formalization of the quarter-rate endpoint checks, cleared-equation degree
bounds, direct-count triple breakdown, and final budget slack arithmetic at `n = 2 ^ 30` from
`docs/research/proximity-gap/mca-quarter-cleared.md`:

1. **`mca_quarter_cleared_endpoints`:** verifies at `n = 2 ^ 30`, `A = 485653500`,
   `D = 2 ^ 28 - 1`:
   - `n - A = 588088324`,
   - `n - A + 1 = 588088325`,
   - `588088325 - 588084825 = 3500`,
   - `A - D = 217218045`.
2. **`mca_quarter_cleared_degree_bounds`:** for
   `(m, H, V, W, L, U, K, b) =`
   `(2500000, 125000000000, 4413250, 2136000, 615000, 1226250, 1005250, 6)`
   verifies:
   - `(H + 211 * L, V + 10 * L, W + L) = (125129765000, 10563250, 2751000)`,
   - `max V (m + 6 * 115392 + W) ≤ H - 212`.
3. **`mca_quarter_cleared_direct_counts`:** verifies the direct-count breakdown:
   `6800 + 1354 + 210 + 173 + 172 + 154 = 8863` and `8863 < 64360`, plus
   `3 * c ^ 2 * (2 * a * b - b ^ 2 - a * c) + 7 * c ^ 4 / 8` is homogeneous of degree `4` over
   `ℚ`.
4. **`mca_quarter_cleared_budget_totals`:** verifies:
   - `11912322335027909286919426283187094293 + 141602600211923288538579279344567984375 =
     153514922546951197825498705627755078668`,
   - both `131502973029030486382439218565820000000` and
     `126767341574440001921185713164549302813` are strictly below
     `141602600211923288538579279344567984375`,
   - `153514922546951197825498705627755078668 + 580265075007458603323448899146445817 =
     154095187621958656428822154526901524485`.

This file does NOT formalize the eliminated chart embedding, Hilbert difference cuts, signed
determinant comparisons, or `scripts/probes/probe_mca_quarter_cleared.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaQuarterCleared

/-! ### 1. Endpoint and gain checks at `n = 2 ^ 30` -/

theorem mca_quarter_cleared_endpoints :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 485653500
    let D : ℕ := 2 ^ 28 - 1
    n - A = 588088324 ∧
    n - A + 1 = 588088325 ∧
    588088325 - 588084825 = 3500 ∧
    A - D = 217218045 := by
  norm_num

/-! ### 2. Cleared-equation degree triple and affine-multiplicity condition -/

theorem mca_quarter_cleared_degree_bounds :
    let m : ℕ := 2500000
    let H : ℕ := 125000000000
    let V : ℕ := 4413250
    let W : ℕ := 2136000
    let L : ℕ := 615000
    H + 211 * L = 125129765000 ∧
    V + 10 * L = 10563250 ∧
    W + L = 2751000 ∧
    max V (m + 6 * 115392 + W) ≤ H - 212 := by
  norm_num

/-! ### 3. Direct-count breakdown and degree-4 homogeneity of `P_4` -/

theorem mca_quarter_cleared_direct_counts (t a b c : ℚ) :
    let P4 (x y z : ℚ) : ℚ := 3 * z ^ 2 * (2 * x * y - y ^ 2 - x * z) + 7 * z ^ 4 / 8
    (6800 + 1354 + 210 + 173 + 172 + 154 = 8863) ∧
    8863 < 64360 ∧
    P4 (t * a) (t * b) (t * c) = t ^ 4 * P4 a b c := by
  refine ⟨by norm_num, by norm_num, by ring⟩

/-! ### 4. Final budget totals and slack below the minimum budget -/

theorem mca_quarter_cleared_budget_totals :
    let common : ℕ := 11912322335027909286919426283187094293
    let lastAux : ℕ := 131502973029030486382439218565820000000
    let deg8 : ℕ := 126767341574440001921185713164549302813
    let maxDir : ℕ := 141602600211923288538579279344567984375
    let total : ℕ := 153514922546951197825498705627755078668
    let slack : ℕ := 580265075007458603323448899146445817
    common + maxDir = total ∧
    lastAux < maxDir ∧
    deg8 < maxDir ∧
    total + slack = 154095187621958656428822154526901524485 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaQuarterCleared
