/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Differential cuts at eighth rate (`eighth-cuts.md`)

Standalone Mathlib-only formalization of the Newton-basis binomial identities, the primary and
differential-cut applicability bounds, all 3,603,810 cubic-support endpoint inequalities (proved
uniformly by linearity), and the exact 39-digit ceiling-vs-budget margin from
`docs/research/proximity-gap/eighth-cuts.md`
(`scripts/probes/fourth_order_lists/eighth_cuts.py`):

1. **`newton_hockey_stick_and_moment`:** for all `b i r : ℕ`, proves
   `∑ t ∈ range b, Nat.choose t r = Nat.choose b (r + 1)` and
   `i * Nat.choose i r = r * Nat.choose i r + (r + 1) * Nat.choose i (r + 1)`.
2. **`eighth_cuts_primary_and_applicability`:** verifies `n = 2^30`, `k = 2^27`, `D = k - 1`,
   `A = 310,788,615`, `gamma = A - D + 4`, `L = 726,427,460,095 > D * 5412`,
   `2352 * A - L - 25 * gamma = 133,090,085`, initial caps `(208, 108, 17)`, first failure
   `762,953,210 = 762,934,509 + 18,701`, and the four differential-cut applicability inequalities
   (`n <= 6 A`, `n <= 10 (A - k)`, `10^4 < k`, `134,096,000 < k - 2,600`).
3. **`eighth_cuts_cubic_endpoints`:** verifies `cC / 3 = 3,603,810` and proves uniformly for every
   `1 <= j <= 3,603,810` that `r = cC + 1 - 3 j > 0`, `h = WC + 1 - 17 j > 4 r`,
   `D (h - 1) <= L_j`, and `L_j + gamma <= D (vC - 29 j)`, where
   `L_j = mC A + WC - j (29 D + gamma)`.
4. **`eighth_cuts_ceilings_and_margin`:** verifies both exact rational signs for the cubic test
   (`A` positive, `A - 1` negative), all 5 table ceilings
   `<= 153515703166830311720406659816843456217` (maximizer `(10, 20, 2)`), and the exact budget
   gap `579484455128344708415494710058068268`.

This file does NOT formalize the generating-function moment sums (`Z`, `rho`), the 49 small or
3 middle deletion margins, the 149,648 cofactor tests, the 1,623-case partition maximization, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.EighthCuts

open Finset

/-! ### 1. Newton-basis hockey-stick and linear-moment binomial identities -/

theorem newton_hockey_stick_and_moment (b i r : ℕ) :
    ∑ t ∈ range b, Nat.choose t r = Nat.choose b (r + 1) ∧
    i * Nat.choose i r = r * Nat.choose i r + (r + 1) * Nat.choose i (r + 1) := by
  constructor
  · induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  · have h := Nat.add_one_mul_choose_eq i r
    have hmul : (i + 1) * Nat.choose i r = (r + 1) * Nat.choose (i + 1) (r + 1) := by
      rw [mul_comm (r + 1)]; exact h
    rw [Nat.choose_succ_succ, mul_add] at hmul
    linarith

/-! ### 2. Primary cutoff, initial caps, and differential-cut applicability -/

theorem eighth_cuts_primary_and_applicability :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 27
    let D : ℕ := k - 1
    let A : ℕ := 310788615
    let gamma : ℕ := A - D + 4
    let m : ℕ := 2352
    let W : ℕ := 2822
    let v : ℕ := 5412
    let c : ℕ := 447
    let ell : ℕ := 26
    let L : ℕ := 726427460095
    D * v < L ∧
    m * A - L - 25 * gamma = 133090085 ∧
    v / ell = 208 ∧ W / ell = 108 ∧ c / ell = 17 ∧
    n - A + 1 = 762953210 ∧
    762953210 - 762934509 = 18701 ∧
    n ≤ 6 * A ∧
    n ≤ 10 * (A - k) ∧
    10000 < k ∧
    134096000 < k - 2600 := by
  norm_num

/-! ### 3. All 3,603,810 cubic-support endpoint inequalities -/

theorem eighth_cuts_cubic_endpoints (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 3603810) :
    let D : ℤ := (2 ^ 27 : ℤ) - 1
    let A : ℤ := 310788615
    let gamma : ℤ := A - D + 4
    let mC : ℤ := 57800000
    let WC : ℤ := 69586808
    let vC : ℤ := 134096000
    let cC : ℤ := 10811432
    let h : ℤ := WC + 1 - 17 * j
    let r : ℤ := cC + 1 - 3 * j
    let Lj : ℤ := mC * A + WC - j * (29 * D + gamma)
    10811432 / 3 = (3603810 : ℕ) ∧
    0 < r ∧
    4 * r < h ∧
    D * (h - 1) ≤ Lj ∧
    Lj + gamma ≤ D * (vC - 29 * j) := by
  dsimp only
  refine ⟨by norm_num, by omega, by omega, by linarith, by linarith⟩

/-! ### 4. Cubic test signs and exact 39-digit ceiling-vs-budget margin -/

theorem eighth_cuts_ceilings_and_margin :
    let posNum : ℤ := 2640819571129565831989029627173389432296244325672435
    let negNum : ℤ := -1773535174345937949089532156188267705655162790426122
    let den : ℤ := 19173961
    let c0 : ℕ := 25982777722128107298586249350499097533
    let c1 : ℕ := 82905075809750311313930176341360539881
    let c2 : ℕ := 153515703166830311720406659816843456217
    let c3 : ℕ := 151864661765889584836102951247110224174
    let c4 : ℕ := 147307359100880531001710925401331780835
    let budget : ℕ := 154095187621958656428822154526901524485
    0 < (posNum : ℚ) / den ∧
    (negNum : ℚ) / den < 0 ∧
    c0 ≤ c2 ∧ c1 ≤ c2 ∧ c3 ≤ c2 ∧ c4 ≤ c2 ∧
    budget - c2 = 579484455128344708415494710058068268 ∧
    c2 < budget := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.EighthCuts
