/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Differential cuts at quarter rate (`quarter-cuts.md`)

Standalone Mathlib-only formalization of the primary cutoff and differential-cut applicability
bounds, the exact `463`-triple second/third-stage table count and `(20, 12, 2)` third-stage cap,
and the exact 39-digit ceiling-vs-budget margin from
`docs/research/proximity-gap/quarter-cuts.md` (`scripts/probes/fourth_order_lists/quarter_cuts.py`):

1. **`quarter_cuts_primary_and_applicability`:** verifies `n = 2^30`, `k = 2^28`, `D = k - 1`,
   `A = 474,508,137`, `gamma = A - D + 4`,
   `L = 2310 * A - 31 * gamma = 1,089,725,543,204 > D * 4058`,
   initial caps `(126, 70, 13)`, compressed pair `(V, T) = (253, 141)`, `24 V >= 25 (T + 1)`,
   `32^3 <= 54 * 29^2`, first failure `599,233,688 = 599,192,516 + 41,172`, differential-cut
   applicability (`n <= 6 A`, `n <= 10 (A - k)`, `10^4 < k`, `530,400 < k - 2,600`), and
   `s >= t + 1` for every `(s, t)` pair in `C(s, t)` and the three deletion stages.
2. **`quarter_cuts_terminal_table`:** encodes the exact 3-row second-stage `CAPS` table (`q = 1..3`)
   and the 2 third-stage cuts (`(19, 11, 2)` and `(14, 12, 2)`), proving total `467` triples
   (including `(0, 0, 0)`), exact `4` removed triples `[(19,11,2), (20,11,2), (14,12,2), (15,12,2)]`
   bounded componentwise by `(20, 12, 2)`, and exact **`463` remaining terminal triples**.
3. **`quarter_cuts_ceilings_and_margin`:** verifies all 4 reported table ceilings
   `<= 152268737353591985882596411608666298911` (maximizer `(18, 11, 2)`), and verifies the exact
   budget gap `1826450268366670546225742918235225574` below
   `154095187621958656428822154526901524485`.

This file does NOT formalize the four rank evaluations, the 20 quotient inequalities, the cofactor
endpoint checks, the partition maximization over the 463 terminal triples, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterCuts

/-! ### 1. Primary cutoff, compressed caps, and differential-cut applicability -/

theorem quarter_cuts_primary_and_applicability :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    let A : ℕ := 474508137
    let gamma : ℕ := A - D + 4
    let m4 : ℕ := 2310
    let W4 : ℕ := 2264
    let v4 : ℕ := 4058
    let c4 : ℕ := 416
    let ell : ℕ := 32
    let L : ℕ := m4 * A - (ell - 1) * gamma
    let V : ℕ := 2 * v4 / ell
    let T : ℕ := 2 * W4 / ell
    L = 1089725543204 ∧
    D * v4 < L ∧
    v4 / ell = 126 ∧ W4 / ell = 70 ∧ c4 / ell = 13 ∧
    V = 253 ∧ T = 141 ∧
    25 * (T + 1) ≤ 24 * V ∧
    ell ^ 3 ≤ 54 * (ell - 3) ^ 2 ∧
    n - A + 1 = 599233688 ∧
    599233688 - 599192516 = 41172 ∧
    n ≤ 6 * A ∧
    n ≤ 10 * (A - k) ∧
    10000 < k ∧
    max (max (2 * v4) (2 * W4)) (max 530400 292200) = 530400 ∧
    530400 < k - 2600 ∧
    T + 1 ≤ V ∧ 71 ≤ 126 ∧ 15 ≤ 43 ∧ 13 ≤ 20 := by
  norm_num

/-! ### 2. Exact `463` terminal triples and `(20, 12, 2)` third-stage cap -/

private def capRow1 : List ℕ := [43, 43, 43, 43, 43, 33, 28, 23, 18, 14, 12]
private def capRow2 : List ℕ := [35, 27, 25, 20, 15, 10, 8]
private def capRow3 : List ℕ := [12, 7, 5]

private def rowCount (q : ℕ) (row : List ℕ) : ℕ :=
  (List.range row.length).foldl
    (fun acc idx =>
      let w := 4 * q + idx
      let dlo := (w + 3) / 4
      let dhi := row[idx]!
      acc + if dlo ≤ dhi then dhi + 1 - dlo else 0) 0

private def removedTriples (q : ℕ) (row : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range row.length).flatMap fun idx =>
    let w := 4 * q + idx
    let dlo := (w + 3) / 4
    let dhi := row[idx]!
    (List.range (dhi + 1 - dlo)).filterMap fun off =>
      let d := dlo + off
      if (d ≥ 19 && w ≥ 11 && q ≥ 2) || (d ≥ 14 && w ≥ 12 && q ≥ 2) then
        some (d, w, q)
      else none

theorem quarter_cuts_terminal_table :
    let total : ℕ := 1 + rowCount 1 capRow1 + rowCount 2 capRow2 + rowCount 3 capRow3
    let rem : List (ℕ × ℕ × ℕ) :=
      removedTriples 1 capRow1 ++ removedTriples 2 capRow2 ++ removedTriples 3 capRow3
    total = 467 ∧
    rem = [(19, 11, 2), (20, 11, 2), (14, 12, 2), (15, 12, 2)] ∧
    rem.length = 4 ∧
    total - rem.length = 463 ∧
    (∀ t ∈ rem, t.1 ≤ 20 ∧ t.2.1 ≤ 12 ∧ t.2.2 ≤ 2) ∧
    (20, 11, 2) ∈ rem ∧ (15, 12, 2) ∈ rem := by
  decide

/-! ### 3. Exact 39-digit ceiling-vs-budget gap -/

theorem quarter_cuts_ceilings_and_margin :
    let c0 : ℕ := 2494623434804773083044400036769038879
    let c1 : ℕ := 125500360170382190464584585944904196911
    let c2 : ℕ := 152268737353591985882596411608666298911
    let c3 : ℕ := 144866007772898485402503919495621426623
    let budget : ℕ := 154095187621958656428822154526901524485
    c0 ≤ c2 ∧ c1 ≤ c2 ∧ c3 ≤ c2 ∧
    budget - c2 = 1826450268366670546225742918235225574 ∧
    c2 < budget := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterCuts
