/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Eighth-rate lists with a ladder of derivatives (`eighth-ladder.md`)

Standalone Mathlib-only formalization of the primary contact-division margins, the auxiliary
layer-clipping arithmetic sum, the exact `1,579`-triple small/large deletion count and `(35, 18, 3)`
large-deletion cap, the reduced-cap monotonicity, and the exact 39-digit ceiling-vs-budget
comparison from `docs/research/proximity-gap/eighth-ladder.md`
(`scripts/probes/fourth_order_lists/eighth_ladder.py`):

1. **`eighth_ladder_primary_margins`:** verifies `N = 2^30`, `K = 2^27`, `D = K - 1`,
   `A = 310,807,316`, `gamma = A - D + 4`, `L = 726,427,460,095 = 1 + (D P4 + N R4 - U4)/(Z4 - 1)`,
   `D v4 < L`, `N R4 + L < L Z4 - D P4 + U4`, `m4 A - L - 26 gamma = 17,719`,
   `m4 A - L - 25 gamma - 4 v4 = 176,585,664`, `(d0, w0, q0) = (200, 104, 16)`, and
   `N - A = 762,934,508` safe errors (`+249,067` over `762,685,441`).
2. **`eighth_ladder_aux_clip_sum`:** proves the closed-form integer identity
   `2 * ∑ t ∈ Icc u v, (D t - (m A + W)) = (v - u + 1) * (D (u + v) - 2 (m A + W))`
   for any `u <= v`, and verifies `u = 24,315` (small) and `u = 416,826` (large) with
   `W < u <= v` and `D (u - 1) <= m A + W < D u`.
3. **`eighth_ladder_small_large_counts`:** encodes the exact 4-row `CAPS` table (`q = 1..4`) and
   4 `CUTS` (`(31,17,2), (34,16,3), (28,17,3), (23,18,3)`), proving total `1,587` triples (including
   `(0,0,0)`), exact `8` triples removed by `CUTS` with componentwise max `(35, 18, 3)`, and exact
   **`1,579` remaining triples**.
4. **`eighth_ladder_reduced_caps_and_budget`:** for `d1 <= d2`, `w <= w0`, `w <= 104`, verifies
   `27 * min d2 50 <= 5412`, `27 * b <= 2822`, monotonicity of reduced caps, `b <= t`, and both
   39-digit ceilings
   (`149267377940949595550259625577561660544`, `148865617640559934879280006110830799739`) strictly
   below `154095187621958656428822154526901524485`.

This file does NOT formalize the separant ladder, the compressed rank generation, the 370,124
multiplicity guard checks, the 49 small-deletion margins, the partition maximization, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.EighthLadder

open Finset

/-! ### 1. Primary degree cutoff and contact-division margins -/

theorem eighth_ladder_primary_margins :
    let N : ℕ := 2 ^ 30
    let K : ℕ := 2 ^ 27
    let D : ℕ := K - 1
    let A : ℕ := 310807316
    let gamma : ℕ := A - D + 4
    let m4 : ℕ := 2352
    let W4 : ℕ := 2822
    let v4 : ℕ := 5412
    let c4 : ℕ := 447
    let ell : ℕ := 27
    let Z4 : ℕ := 461092901148531
    let P4 : ℕ := 1512026281613967835
    let U4 : ℕ := 1025150658653577751
    let R4 : ℕ := 122943721144854534
    let L : ℕ := 1 + (D * P4 + N * R4 - U4) / (Z4 - 1)
    L = 726427460095 ∧
    D * v4 < L ∧
    N * R4 + L < L * Z4 - D * P4 + U4 ∧
    m4 * A - L - 26 * gamma = 17719 ∧
    m4 * A - L - 25 * gamma - 4 * v4 = 176585664 ∧
    v4 / ell = 200 ∧ W4 / ell = 104 ∧ c4 / ell = 16 ∧
    N - A = 762934508 ∧
    762934508 - 762685441 = 249067 := by
  norm_num

/-! ### 2. Auxiliary layer-clipping sum identity and start indices -/

theorem eighth_ladder_aux_clip_sum (D m A W u v : ℕ) (huv : u ≤ v) :
    2 * ∑ t ∈ Icc u v, ((D * t : ℤ) - (m * A + W : ℕ)) =
      ((v - u + 1 : ℕ) : ℤ) * ((D * (u + v) : ℤ) - 2 * (m * A + W : ℕ)) ∧
    let D0 : ℕ := 2 ^ 27 - 1
    let A0 : ℕ := 310807316
    let uS : ℕ := (10500 * A0 + 12600) / D0 + 1
    let uL : ℕ := (180000 * A0 + 216540) / D0 + 1
    uS = 24315 ∧ 12600 < uS ∧ uS ≤ 24360 ∧
    D0 * (uS - 1) ≤ 10500 * A0 + 12600 ∧ 10500 * A0 + 12600 < D0 * uS ∧
    uL = 416826 ∧ 216540 < uL ∧ uL ≤ 417600 ∧
    D0 * (uL - 1) ≤ 180000 * A0 + 216540 ∧ 180000 * A0 + 216540 < D0 * uL := by
  constructor
  · have hlin : ∀ k : ℕ,
        2 * ∑ t ∈ Icc u (u + k), ((D * t : ℤ) - (m * A + W : ℕ)) =
        ((k + 1 : ℕ) : ℤ) * ((D * (2 * u + k) : ℤ) - 2 * (m * A + W : ℕ)) := by
      intro k
      induction k with
      | zero => simp; ring
      | succ k ih =>
        have hins : Icc u (u + (k + 1)) = insert (u + (k + 1)) (Icc u (u + k)) := by
          ext t; simp only [mem_Icc, mem_insert]; omega
        have hnot : u + (k + 1) ∉ Icc u (u + k) := by simp only [mem_Icc]; omega
        rw [hins, sum_insert hnot, mul_add, ih]
        push_cast
        ring
    have hv : v = u + (v - u) := (Nat.add_sub_of_le huv).symm
    conv_lhs => rw [hv]
    rw [hlin (v - u)]
    have h2 : (↑u + ↑v : ℤ) = 2 * ↑u + ↑(v - u) := by omega
    rw [h2]
  · norm_num

/-! ### 3. Exact `1,579`-triple count and `(35, 18, 3)` large-deletion cap -/

private def capRow1 : List ℕ :=
  [68, 66, 64, 62, 60, 58, 56, 53, 51, 48, 45, 41, 37, 32, 26, 19, 11]

private def capRow2 : List ℕ :=
  [60, 57, 55, 53, 50, 47, 44, 40, 36, 31, 25, 18, 11]

private def capRow3 : List ℕ :=
  [49, 46, 43, 39, 35, 30, 24, 17, 9]

private def capRow4 : List ℕ :=
  [31, 26, 20, 13, 6]

private def cutHit (d w q : ℕ) : Bool :=
  (d ≥ 31 && w ≥ 17 && q ≥ 2) ||
  (d ≥ 34 && w ≥ 16 && q ≥ 3) ||
  (d ≥ 28 && w ≥ 17 && q ≥ 3) ||
  (d ≥ 23 && w ≥ 18 && q ≥ 3)

private def rowCount (q : ℕ) (row : List ℕ) : ℕ :=
  (List.range row.length).foldl
    (fun acc idx =>
      let w := 4 * q + idx
      let dlo := (w + 3) / 4
      let dhi := row[idx]!
      acc + if dlo ≤ dhi then dhi + 1 - dlo else 0) 0

private def removedPairs (q : ℕ) (row : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range row.length).flatMap fun idx =>
    let w := 4 * q + idx
    let dlo := (w + 3) / 4
    let dhi := row[idx]!
    (List.range (dhi + 1 - dlo)).filterMap fun off =>
      let d := dlo + off
      if cutHit d w q then some (d, w, q) else none

theorem eighth_ladder_small_large_counts :
    let total : ℕ := 1 + rowCount 1 capRow1 + rowCount 2 capRow2 +
      rowCount 3 capRow3 + rowCount 4 capRow4
    let rem : List (ℕ × ℕ × ℕ) :=
      removedPairs 1 capRow1 ++ removedPairs 2 capRow2 ++
        removedPairs 3 capRow3 ++ removedPairs 4 capRow4
    total = 1587 ∧
    rem = [(31, 17, 2), (34, 16, 3), (35, 16, 3),
           (28, 17, 3), (29, 17, 3), (30, 17, 3),
           (23, 18, 3), (24, 18, 3)] ∧
    rem.length = 8 ∧
    total - rem.length = 1579 ∧
    (∀ t ∈ rem, t.1 ≤ 35 ∧ t.2.1 ≤ 18 ∧ t.2.2 ≤ 3) ∧
    (35, 16, 3) ∈ rem ∧ (24, 18, 3) ∈ rem := by
  decide

/-! ### 4. Reduced caps monotonicity and 39-digit ceiling vs budget -/

theorem eighth_ladder_reduced_caps_and_budget (d1 d2 w w0 : ℕ)
    (hd12 : d1 ≤ d2) (hw_le : w ≤ w0) (hw : w ≤ 104) :
    let b := if w0 ≤ 44 then w else 45
    let t := if w0 ≤ 44 then 44 else 104
    27 * min d2 50 ≤ 5412 ∧
    27 * b ≤ 2822 ∧
    5412 - 27 * min d2 50 ≤ 5412 - 27 * min d1 50 ∧
    (w0 ≤ 44 → b ≤ t) ∧
    (44 < w0 → b ≤ t) ∧
    149267377940949595550259625577561660544 < 154095187621958656428822154526901524485 ∧
    148865617640559934879280006110830799739 < 154095187621958656428822154526901524485 := by
  dsimp only
  refine ⟨by omega, ?_, by omega, fun h => by simp [h]; omega,
    fun h => by simp [show ¬ w0 ≤ 44 by omega], by norm_num, by norm_num⟩
  split_ifs <;> omega

end ArkLib.Research.ProximityGap.Frontier.EighthLadder
