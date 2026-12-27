/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Eighth-rate list safety from the quartic discriminant (`eighth-list-quartic-discriminant.md`)

Standalone Mathlib-only formalization of the quartic discriminant, local radial-order floor,
linear pole-increase cap, and exact interpolation-quotient certificate in
`docs/research/proximity-gap/eighth-list-quartic-discriminant.md`:

1. **`quartic_sylvester_det_eq`:** over any `CommRing R`, the `7 × 7` Sylvester matrix of a
   quartic `a₀ + a₁ Y + a₂ Y² + a₃ Y³ + a₄ Y⁴` and its derivative has determinant
   `a₄ * disc4 a₀ a₁ a₂ a₃ a₄` (proved by a 36-node sparse cofactor DAG down to `det_fin_three`).
2. **`quartic_disc_support`:** all 16 monomials in `disc4Exps` have total degree `6` and weighted
   index sum `12`, giving `X`-degree `≤ 6(w - d + 1) - 12d`.
3. **`local_discriminant_order_table`:** for `φ_j(o) = max(o - j - 1, 1_{o ≥ j + 1})`, the
   minimum monomial order over all 16 terms of `disc4` at `o = 0, …, 6` is
   `[0, 0, 1, 3, 7, 12, 18]`, and every monomial satisfies `ord ≥ 2o - 3`.
4. **`quartic_mean_order_bound`:** summing `2 o_x ≤ a_x + 3` over `n` physical sites yields
   `(∑ o_x) / n ≤ 3/2 + (6(w - d + 1) - 12d) / (2n)`.
5. **`linear_pole_increase_le_seven`:** for `a ≤ 4, b ≤ 5, i ≤ a` with `a ≤ 3` or `i ≤ 3`,
   `a + i + (b - a - 1)_+ ≤ 7`.
6. **`eighth_quartic_disc_params`:** exact checks for `n = 2^30`, `d = n/8 - 1`,
   `t = ⌊√(nd)⌋ - 10^7 = 369,625,061`, `n - t = 704,116,763`, primary surplus `898,972,636`,
   Bezout and residual factor budgets, and the `r = 3000, h = 1500` quartic quotient surplus
   `≥ 55,779,081,227,643` at `5d - 1` and `≥ 207,934,467,427,893` at `6d - 2` (using a depth-12
   binary-split `slotsFast` proved equal to the defining `Finset.sum`).

Note: Standalone algebraic and certificate checks only. They do not formalize scalarization,
the vertical-derivative order bound `ord_x([Z^j] B(X, y+Z)) ≥ φ_j(o)`, the adaptive
order-2000 boards, the normalized curve bound itself, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.EighthListQuarticDiscriminant

open Finset
open scoped BigOperators

/-- Exact 16-term quartic discriminant of `a₀ + a₁ Y + a₂ Y² + a₃ Y³ + a₄ Y⁴`. -/
def disc4 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) : R :=
  a1 ^ 2 * a2 ^ 2 * a3 ^ 2 - 4 * a1 ^ 2 * a2 ^ 3 * a4 - 4 * a1 ^ 3 * a3 ^ 3
    + 18 * a1 ^ 3 * a2 * a3 * a4 - 27 * a1 ^ 4 * a4 ^ 2 - 4 * a0 * a2 ^ 3 * a3 ^ 2
    + 16 * a0 * a2 ^ 4 * a4 + 18 * a0 * a1 * a2 * a3 ^ 3 - 80 * a0 * a1 * a2 ^ 2 * a3 * a4
    - 6 * a0 * a1 ^ 2 * a3 ^ 2 * a4 + 144 * a0 * a1 ^ 2 * a2 * a4 ^ 2 - 27 * a0 ^ 2 * a3 ^ 4
    + 144 * a0 ^ 2 * a2 * a3 ^ 2 * a4 - 128 * a0 ^ 2 * a2 ^ 2 * a4 ^ 2
    - 192 * a0 ^ 2 * a1 * a3 * a4 ^ 2 + 256 * a0 ^ 3 * a4 ^ 3

/-- The `7 × 7` Sylvester matrix of `B` and `∂_Y B` (ascending powers `a₀, …, a₄`). -/
def sylvester4 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) : Matrix (Fin 7) (Fin 7) R :=
  !![a0, a1, a2, a3, a4, 0, 0;
     0, a0, a1, a2, a3, a4, 0;
     0, 0, a0, a1, a2, a3, a4;
     a1, 2 * a2, 3 * a3, 4 * a4, 0, 0, 0;
     0, a1, 2 * a2, 3 * a3, 4 * a4, 0, 0;
     0, 0, a1, 2 * a2, 3 * a3, 4 * a4, 0;
     0, 0, 0, a1, 2 * a2, 3 * a3, 4 * a4]

private def sylvSub {R : Type*} [CommRing R] {n : ℕ} (a0 a1 a2 a3 a4 : R)
    (rs cs : Fin n → Fin 7) : Matrix (Fin n) (Fin n) R :=
  fun i j => sylvester4 a0 a1 a2 a3 a4 (rs i) (cs j)

private lemma sylvSub_sub {R : Type*} [CommRing R] {n : ℕ} {a0 a1 a2 a3 a4 : R}
    {rs cs : Fin (n + 1) → Fin 7} (i j : Fin (n + 1))
    (rs' cs' : Fin n → Fin 7)
    (hr : ∀ k, rs (i.succAbove k) = rs' k)
    (hc : ∀ k, cs (j.succAbove k) = cs' k) :
    (sylvSub a0 a1 a2 a3 a4 rs cs).submatrix i.succAbove j.succAbove =
      sylvSub a0 a1 a2 a3 a4 rs' cs' := by
  ext k l; simp only [Matrix.submatrix_apply, sylvSub, hr, hc]

private lemma sylv_hd0 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 5, 6] ![3, 4, 5]).det =
    3 * a2 * a3 ^ 2 - 4 * a2 ^ 2 * a4 + a1 * a3 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd1 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 5, 6] ![2, 4, 5]).det =
    6 * a1 * a3 ^ 2 - 6 * a1 * a2 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd2 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 5, 6] ![2, 3, 5]).det =
    3 * a1 * a2 * a3 - 3 * a1 ^ 2 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd3 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 4, 5, 6] ![2, 3, 4, 5]).det =
    -6 * a2 ^ 2 * a3 ^ 2 + 8 * a2 ^ 3 * a4 + 18 * a1 * a3 ^ 3 - 32 * a1 * a2 * a3 * a4
    + 12 * a1 ^ 2 * a4 ^ 2 := by
  rw [Matrix.det_succ_row _ (1 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (1 : Fin 4) (0 : Fin 4)
    ![1, 5, 6] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd0]
  rw [sylvSub_sub (1 : Fin 4) ((Fin.succ 0) : Fin 4)
    ![1, 5, 6] ![2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd1]
  rw [sylvSub_sub (1 : Fin 4) ((Fin.succ 0).succ : Fin 4)
    ![1, 5, 6] ![2, 3, 5] (by decide) (by decide)]
  rw [sylv_hd2]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd4 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![4, 5, 6] ![3, 4, 5]).det =
    27 * a3 ^ 3 - 48 * a2 * a3 * a4 + 16 * a1 * a4 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd5 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 4, 5, 6] ![1, 3, 4, 5]).det =
    -3 * a1 * a2 * a3 ^ 2 + 4 * a1 * a2 ^ 2 * a4 - a1 ^ 2 * a3 * a4 + 27 * a0 * a3 ^ 3
    - 48 * a0 * a2 * a3 * a4 + 16 * a0 * a1 * a4 ^ 2 := by
  rw [Matrix.det_succ_column _ (0 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (0 : Fin 4) (0 : Fin 4)
    ![4, 5, 6] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd4]
  rw [sylvSub_sub ((Fin.succ 0) : Fin 4) (0 : Fin 4)
    ![1, 5, 6] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd0]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd6 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 4, 5] ![1, 2, 5]).det =
    -3 * a1 ^ 2 * a4 + 8 * a0 * a2 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd7 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 4, 5] ![1, 2, 4]).det =
    -2 * a1 ^ 2 * a3 + 6 * a0 * a2 * a3 - 4 * a0 * a1 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd8 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 4, 5, 6] ![1, 2, 4, 5]).det =
    -6 * a1 ^ 2 * a3 ^ 2 + 6 * a1 ^ 2 * a2 * a4 + 18 * a0 * a2 * a3 ^ 2 - 16 * a0 * a2 ^ 2 * a4
    - 12 * a0 * a1 * a3 * a4 := by
  rw [Matrix.det_succ_row _ (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (3 : Fin 4) ((Fin.succ 0).succ : Fin 4)
    ![1, 4, 5] ![1, 2, 5] (by decide) (by decide)]
  rw [sylv_hd6]
  rw [sylvSub_sub (3 : Fin 4) ((Fin.succ 0).succ.succ : Fin 4)
    ![1, 4, 5] ![1, 2, 4] (by decide) (by decide)]
  rw [sylv_hd7]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd9 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 3, 4, 5, 6] ![1, 2, 3, 4, 5]).det =
    12 * a2 ^ 3 * a3 ^ 2 - 16 * a2 ^ 4 * a4 - 45 * a1 * a2 * a3 ^ 3 + 76 * a1 * a2 ^ 2 * a3 * a4
    + 21 * a1 ^ 2 * a3 ^ 2 * a4 - 48 * a1 ^ 2 * a2 * a4 ^ 2 + 81 * a0 * a3 ^ 4
    - 216 * a0 * a2 * a3 ^ 2 * a4 + 64 * a0 * a2 ^ 2 * a4 ^ 2 + 96 * a0 * a1 * a3 * a4 ^ 2 := by
  rw [Matrix.det_succ_row _ (1 : Fin 5)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (1 : Fin 5) (0 : Fin 5)
    ![1, 4, 5, 6] ![2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd3]
  rw [sylvSub_sub (1 : Fin 5) ((Fin.succ 0) : Fin 5)
    ![1, 4, 5, 6] ![1, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd5]
  rw [sylvSub_sub (1 : Fin 5) ((Fin.succ 0).succ : Fin 5)
    ![1, 4, 5, 6] ![1, 2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd8]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd10 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 5] ![3, 4, 5]).det =
    -a2 * a3 ^ 2 + 2 * a2 ^ 2 * a4 - a1 * a3 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd11 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 5] ![2, 4, 5]).det =
    -2 * a1 * a3 ^ 2 + 3 * a1 * a2 * a4 - a0 * a3 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd12 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 5] ![2, 3, 5]).det =
    -a1 * a2 * a3 + 3 * a1 ^ 2 * a4 - 2 * a0 * a2 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd13 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 4, 5] ![2, 3, 4, 5]).det =
    -2 * a2 ^ 2 * a3 ^ 2 + 4 * a2 ^ 3 * a4 + 6 * a1 * a3 ^ 3 - 15 * a1 * a2 * a3 * a4
    + 12 * a1 ^ 2 * a4 ^ 2 + 3 * a0 * a3 ^ 2 * a4 - 8 * a0 * a2 * a4 ^ 2 := by
  rw [Matrix.det_succ_row _ (2 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (2 : Fin 4) (0 : Fin 4)
    ![1, 2, 5] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd10]
  rw [sylvSub_sub (2 : Fin 4) ((Fin.succ 0) : Fin 4)
    ![1, 2, 5] ![2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd11]
  rw [sylvSub_sub (2 : Fin 4) ((Fin.succ 0).succ : Fin 4)
    ![1, 2, 5] ![2, 3, 5] (by decide) (by decide)]
  rw [sylv_hd12]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd14 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![2, 4, 5] ![3, 4, 5]).det =
    9 * a3 ^ 3 - 20 * a2 * a3 * a4 + 16 * a1 * a4 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd15 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 4, 5] ![1, 3, 4, 5]).det =
    -a1 * a2 * a3 ^ 2 + 2 * a1 * a2 ^ 2 * a4 - a1 ^ 2 * a3 * a4 + 9 * a0 * a3 ^ 3
    - 20 * a0 * a2 * a3 * a4 + 16 * a0 * a1 * a4 ^ 2 := by
  rw [Matrix.det_succ_column _ (0 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (0 : Fin 4) (0 : Fin 4)
    ![2, 4, 5] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd14]
  rw [sylvSub_sub ((Fin.succ 0).succ : Fin 4) (0 : Fin 4)
    ![1, 2, 5] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd10]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd16 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![2, 4, 5] ![2, 4, 5]).det =
    6 * a2 * a3 ^ 2 - 8 * a2 ^ 2 * a4 - 4 * a1 * a3 * a4 + 16 * a0 * a4 ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd17 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 4, 5] ![1, 2, 4, 5]).det =
    -2 * a1 ^ 2 * a3 ^ 2 + 3 * a1 ^ 2 * a2 * a4 + 6 * a0 * a2 * a3 ^ 2 - 8 * a0 * a2 ^ 2 * a4
    - 5 * a0 * a1 * a3 * a4 + 16 * a0 ^ 2 * a4 ^ 2 := by
  rw [Matrix.det_succ_column _ (0 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (0 : Fin 4) (0 : Fin 4)
    ![2, 4, 5] ![2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd16]
  rw [sylvSub_sub ((Fin.succ 0).succ : Fin 4) (0 : Fin 4)
    ![1, 2, 5] ![2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd11]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd18 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 3, 4, 5] ![1, 2, 3, 4, 5]).det =
    -4 * a2 ^ 3 * a3 ^ 2 + 8 * a2 ^ 4 * a4 + 15 * a1 * a2 * a3 ^ 3 - 36 * a1 * a2 ^ 2 * a3 * a4
    - 5 * a1 ^ 2 * a3 ^ 2 * a4 + 36 * a1 ^ 2 * a2 * a4 ^ 2 - 27 * a0 * a3 ^ 4
    + 90 * a0 * a2 * a3 ^ 2 * a4 - 48 * a0 * a2 ^ 2 * a4 ^ 2 - 68 * a0 * a1 * a3 * a4 ^ 2
    + 64 * a0 ^ 2 * a4 ^ 3 := by
  rw [Matrix.det_succ_row _ (2 : Fin 5)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (2 : Fin 5) (0 : Fin 5)
    ![1, 2, 4, 5] ![2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd13]
  rw [sylvSub_sub (2 : Fin 5) ((Fin.succ 0) : Fin 5)
    ![1, 2, 4, 5] ![1, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd15]
  rw [sylvSub_sub (2 : Fin 5) ((Fin.succ 0).succ : Fin 5)
    ![1, 2, 4, 5] ![1, 2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd17]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd19 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![1, 2, 3, 4, 5, 6] ![1, 2, 3, 4, 5, 6]).det =
    -4 * a2 ^ 3 * a3 ^ 2 * a4 + 16 * a2 ^ 4 * a4 ^ 2 + 15 * a1 * a2 * a3 ^ 3 * a4
    - 68 * a1 * a2 ^ 2 * a3 * a4 ^ 2 + a1 ^ 2 * a3 ^ 2 * a4 ^ 2 + 96 * a1 ^ 2 * a2 * a4 ^ 3
    - 27 * a0 * a3 ^ 4 * a4 + 144 * a0 * a2 * a3 ^ 2 * a4 ^ 2 - 128 * a0 * a2 ^ 2 * a4 ^ 3
    - 176 * a0 * a1 * a3 * a4 ^ 3 + 256 * a0 ^ 2 * a4 ^ 4 := by
  rw [Matrix.det_succ_column _ (5 : Fin 6)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub ((Fin.succ 0) : Fin 6) (5 : Fin 6)
    ![1, 3, 4, 5, 6] ![1, 2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd9]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ.succ.succ : Fin 6) (5 : Fin 6)
    ![1, 2, 3, 4, 5] ![1, 2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd18]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd20 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 4, 5] ![1, 2, 4]).det =
    3 * a1 * a2 * a3 - 3 * a1 ^ 2 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd21 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4] ![1, 2, 4]).det =
    -a1 * a2 * a3 + 3 * a1 ^ 2 * a4 - 2 * a0 * a2 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd22 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4, 5] ![1, 2, 4, 5]).det =
    -a1 * a2 * a3 * a4 + 9 * a1 ^ 2 * a4 ^ 2 - 8 * a0 * a2 * a4 ^ 2 := by
  rw [Matrix.det_succ_column _ (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub ((Fin.succ 0) : Fin 4) (3 : Fin 4)
    ![0, 4, 5] ![1, 2, 4] (by decide) (by decide)]
  rw [sylv_hd20]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ : Fin 4) (3 : Fin 4)
    ![0, 1, 4] ![1, 2, 4] (by decide) (by decide)]
  rw [sylv_hd21]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd23 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 4, 5] ![1, 2, 3]).det =
    2 * a1 * a2 ^ 2 - 2 * a1 ^ 2 * a3 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd24 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4] ![1, 2, 3]).det =
    -a1 * a2 ^ 2 + 2 * a1 ^ 2 * a3 - a0 * a2 * a3 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd25 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4, 5] ![1, 2, 3, 5]).det =
    -2 * a1 * a2 ^ 2 * a4 + 6 * a1 ^ 2 * a3 * a4 - 4 * a0 * a2 * a3 * a4 := by
  rw [Matrix.det_succ_column _ (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub ((Fin.succ 0) : Fin 4) (3 : Fin 4)
    ![0, 4, 5] ![1, 2, 3] (by decide) (by decide)]
  rw [sylv_hd23]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ : Fin 4) (3 : Fin 4)
    ![0, 1, 4] ![1, 2, 3] (by decide) (by decide)]
  rw [sylv_hd24]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd26 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4] ![1, 3, 4]).det =
    -2 * a1 * a3 ^ 2 + 3 * a1 * a2 * a4 - a0 * a3 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd27 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4, 5] ![1, 2, 3, 4]).det =
    -a1 * a2 ^ 2 * a3 + 4 * a1 ^ 2 * a3 ^ 2 - 3 * a1 ^ 2 * a2 * a4 - 3 * a0 * a2 * a3 ^ 2
    + 4 * a0 * a2 ^ 2 * a4 - a0 * a1 * a3 * a4 := by
  rw [Matrix.det_succ_row _ (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (3 : Fin 4) ((Fin.succ 0) : Fin 4)
    ![0, 1, 4] ![1, 3, 4] (by decide) (by decide)]
  rw [sylv_hd26]
  rw [sylvSub_sub (3 : Fin 4) ((Fin.succ 0).succ : Fin 4)
    ![0, 1, 4] ![1, 2, 4] (by decide) (by decide)]
  rw [sylv_hd21]
  rw [sylvSub_sub (3 : Fin 4) ((Fin.succ 0).succ.succ : Fin 4)
    ![0, 1, 4] ![1, 2, 3] (by decide) (by decide)]
  rw [sylv_hd24]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd28 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 4, 5, 6] ![1, 2, 3, 4, 5]).det =
    -3 * a1 * a2 ^ 2 * a3 ^ 2 + 4 * a1 * a2 ^ 3 * a4 + 12 * a1 ^ 2 * a3 ^ 3
    - 22 * a1 ^ 2 * a2 * a3 * a4 + 9 * a1 ^ 3 * a4 ^ 2 - 9 * a0 * a2 * a3 ^ 3
    + 20 * a0 * a2 ^ 2 * a3 * a4 - 3 * a0 * a1 * a3 ^ 2 * a4 - 8 * a0 * a1 * a2 * a4 ^ 2 := by
  rw [Matrix.det_succ_row _ (4 : Fin 5)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (4 : Fin 5) ((Fin.succ 0).succ : Fin 5)
    ![0, 1, 4, 5] ![1, 2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd22]
  rw [sylvSub_sub (4 : Fin 5) ((Fin.succ 0).succ.succ : Fin 5)
    ![0, 1, 4, 5] ![1, 2, 3, 5] (by decide) (by decide)]
  rw [sylv_hd25]
  rw [sylvSub_sub (4 : Fin 5) ((Fin.succ 0).succ.succ.succ : Fin 5)
    ![0, 1, 4, 5] ![1, 2, 3, 4] (by decide) (by decide)]
  rw [sylv_hd27]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd29 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 4, 5] ![2, 3, 4]).det =
    3 * a2 * a3 ^ 2 - 4 * a2 ^ 2 * a4 + a1 * a3 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd30 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 2, 4] ![2, 3, 4]).det =
    -a2 ^ 2 * a3 + 2 * a1 * a2 * a4 - a0 * a3 * a4 := by
  rw [Matrix.det_fin_three]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd31 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 2, 4, 5] ![2, 3, 4, 5]).det =
    3 * a2 * a3 ^ 3 - 8 * a2 ^ 2 * a3 * a4 + a1 * a3 ^ 2 * a4 + 8 * a1 * a2 * a4 ^ 2
    - 4 * a0 * a3 * a4 ^ 2 := by
  rw [Matrix.det_succ_column _ (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub ((Fin.succ 0) : Fin 4) (3 : Fin 4)
    ![0, 4, 5] ![2, 3, 4] (by decide) (by decide)]
  rw [sylv_hd29]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ : Fin 4) (3 : Fin 4)
    ![0, 2, 4] ![2, 3, 4] (by decide) (by decide)]
  rw [sylv_hd30]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd32 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 2, 5] ![2, 3, 4, 5]).det =
    -a2 ^ 2 * a3 ^ 2 + 2 * a2 ^ 3 * a4 + 2 * a1 * a3 ^ 3 - 5 * a1 * a2 * a3 * a4
    + 3 * a1 ^ 2 * a4 ^ 2 + a0 * a3 ^ 2 * a4 - 2 * a0 * a2 * a4 ^ 2 := by
  rw [Matrix.det_succ_row _ (0 : Fin 4)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (0 : Fin 4) (0 : Fin 4)
    ![1, 2, 5] ![3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd10]
  rw [sylvSub_sub (0 : Fin 4) ((Fin.succ 0) : Fin 4)
    ![1, 2, 5] ![2, 4, 5] (by decide) (by decide)]
  rw [sylv_hd11]
  rw [sylvSub_sub (0 : Fin 4) ((Fin.succ 0).succ : Fin 4)
    ![1, 2, 5] ![2, 3, 5] (by decide) (by decide)]
  rw [sylv_hd12]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd33 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 2, 4, 5] ![1, 2, 3, 4, 5]).det =
    -a1 * a2 ^ 2 * a3 ^ 2 + 2 * a1 * a2 ^ 3 * a4 + 4 * a1 ^ 2 * a3 ^ 3
    - 10 * a1 ^ 2 * a2 * a3 * a4 + 9 * a1 ^ 3 * a4 ^ 2 - 3 * a0 * a2 * a3 ^ 3
    + 8 * a0 * a2 ^ 2 * a3 * a4 + a0 * a1 * a3 ^ 2 * a4 - 14 * a0 * a1 * a2 * a4 ^ 2
    + 4 * a0 ^ 2 * a3 * a4 ^ 2 := by
  rw [Matrix.det_succ_column _ (0 : Fin 5)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (0 : Fin 5) (0 : Fin 5)
    ![1, 2, 4, 5] ![2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd13]
  rw [sylvSub_sub ((Fin.succ 0) : Fin 5) (0 : Fin 5)
    ![0, 2, 4, 5] ![2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd31]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ : Fin 5) (0 : Fin 5)
    ![0, 1, 2, 5] ![2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd32]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd34 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 2, 4, 5, 6] ![1, 2, 3, 4, 5, 6]).det =
    -a1 * a2 ^ 2 * a3 ^ 2 * a4 + 4 * a1 * a2 ^ 3 * a4 ^ 2 + 4 * a1 ^ 2 * a3 ^ 3 * a4
    - 18 * a1 ^ 2 * a2 * a3 * a4 ^ 2 + 27 * a1 ^ 3 * a4 ^ 3 - 3 * a0 * a2 * a3 ^ 3 * a4
    + 12 * a0 * a2 ^ 2 * a3 * a4 ^ 2 + 7 * a0 * a1 * a3 ^ 2 * a4 ^ 2
    - 48 * a0 * a1 * a2 * a4 ^ 3 + 16 * a0 ^ 2 * a3 * a4 ^ 3 := by
  rw [Matrix.det_succ_column _ (5 : Fin 6)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub ((Fin.succ 0).succ : Fin 6) (5 : Fin 6)
    ![0, 1, 4, 5, 6] ![1, 2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd28]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ.succ.succ : Fin 6) (5 : Fin 6)
    ![0, 1, 2, 4, 5] ![1, 2, 3, 4, 5] (by decide) (by decide)]
  rw [sylv_hd33]
  simp [sylvSub, sylvester4]; ring

private lemma sylv_hd35 {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvSub a0 a1 a2 a3 a4 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6]).det =
    a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 - 4 * a1 ^ 2 * a2 ^ 3 * a4 ^ 2 - 4 * a1 ^ 3 * a3 ^ 3 * a4
    + 18 * a1 ^ 3 * a2 * a3 * a4 ^ 2 - 27 * a1 ^ 4 * a4 ^ 3 - 4 * a0 * a2 ^ 3 * a3 ^ 2 * a4
    + 16 * a0 * a2 ^ 4 * a4 ^ 2 + 18 * a0 * a1 * a2 * a3 ^ 3 * a4
    - 80 * a0 * a1 * a2 ^ 2 * a3 * a4 ^ 2 - 6 * a0 * a1 ^ 2 * a3 ^ 2 * a4 ^ 2
    + 144 * a0 * a1 ^ 2 * a2 * a4 ^ 3 - 27 * a0 ^ 2 * a3 ^ 4 * a4
    + 144 * a0 ^ 2 * a2 * a3 ^ 2 * a4 ^ 2 - 128 * a0 ^ 2 * a2 ^ 2 * a4 ^ 3
    - 192 * a0 ^ 2 * a1 * a3 * a4 ^ 3 + 256 * a0 ^ 3 * a4 ^ 4 := by
  rw [Matrix.det_succ_column _ (0 : Fin 7)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  rw [sylvSub_sub (0 : Fin 7) (0 : Fin 7)
    ![1, 2, 3, 4, 5, 6] ![1, 2, 3, 4, 5, 6] (by decide) (by decide)]
  rw [sylv_hd19]
  rw [sylvSub_sub ((Fin.succ 0).succ.succ : Fin 7) (0 : Fin 7)
    ![0, 1, 2, 4, 5, 6] ![1, 2, 3, 4, 5, 6] (by decide) (by decide)]
  rw [sylv_hd34]
  simp [sylvSub, sylvester4]; ring

/-- Exact determinant identity: `det (sylvester4 a₀ a₁ a₂ a₃ a₄) = a₄ * disc4 a₀ a₁ a₂ a₃ a₄`. -/
theorem quartic_sylvester_det_eq {R : Type*} [CommRing R] (a0 a1 a2 a3 a4 : R) :
    (sylvester4 a0 a1 a2 a3 a4).det = a4 * disc4 a0 a1 a2 a3 a4 := by
  have hroot : sylvester4 a0 a1 a2 a3 a4 =
      sylvSub a0 a1 a2 a3 a4 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hroot, sylv_hd35]; simp only [disc4]; ring

/-- Exponent vectors `(e₀, e₁, e₂, e₃, e₄)` of the 16 monomials in `disc4`. -/
def disc4Exps : List (List ℕ) :=
  [[0, 2, 2, 2, 0], [0, 2, 3, 0, 1], [0, 3, 0, 3, 0], [0, 3, 1, 1, 1],
   [0, 4, 0, 0, 2], [1, 0, 3, 2, 0], [1, 0, 4, 0, 1], [1, 1, 1, 3, 0],
   [1, 1, 2, 1, 1], [1, 2, 0, 2, 1], [1, 2, 1, 0, 2], [2, 0, 0, 4, 0],
   [2, 0, 1, 2, 1], [2, 0, 2, 0, 2], [2, 1, 0, 1, 2], [3, 0, 0, 0, 3]]

/-- All 16 discriminant monomials have length `5`, total degree `6`, and index weight `12`. -/
theorem quartic_disc_support :
    disc4Exps.length = 16 ∧
    disc4Exps.all (fun m =>
      m.length == 5 &&
      m.sum == 6 &&
      (m.zipIdx.map (fun p => p.1 * p.2)).sum == 12) = true := by
  decide

/-- Vertical-derivative order floor `φ_j(o) = max(o - j - 1, 1_{o ≥ j + 1})`. -/
def phi (j o : ℕ) : ℕ := max (o - j - 1) (if o ≥ j + 1 then 1 else 0)

/-- Minimum local vanishing order of `disc4` over all 16 monomials at radial order `o`. -/
def discMinOrd (o : ℕ) : ℕ :=
  (disc4Exps.map (fun m => (m.zipIdx.map (fun p => p.1 * phi p.2 o)).sum)).foldl min 999

/-- Exact local discriminant order table `[0, 0, 1, 3, 7, 12, 18]` and lower bound `2o - 3`. -/
theorem local_discriminant_order_table :
    (List.range 7).map discMinOrd = [0, 0, 1, 3, 7, 12, 18] ∧
    (List.range 7).all (fun o =>
      disc4Exps.all (fun m =>
        decide (2 * o ≤ (m.zipIdx.map (fun p => p.1 * phi p.2 o)).sum + 3))) = true := by
  decide

/-- Summing `2 o_x ≤ a_x + 3` over `n` sites gives the mean radial-order upper bound. -/
theorem quartic_mean_order_bound {α : Type*}
    (S : Finset α) (o a : α → ℕ) (n w d : ℕ)
    (hS : S.card = n) (hn : 0 < n)
    (hloc : ∀ x ∈ S, 2 * o x ≤ a x + 3)
    (hdeg : ∑ x ∈ S, a x ≤ 6 * (w - d + 1) - 12 * d) :
    (∑ x ∈ S, (o x : ℝ)) / (n : ℝ) ≤
      (3 : ℝ) / 2 + (((6 * (w - d + 1) - 12 * d : ℕ) : ℝ)) / (2 * (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ x ∈ S, 2 * o x ≤ ∑ x ∈ S, (a x + 3) := sum_le_sum hloc
  rw [← mul_sum, sum_add_distrib, sum_const, hS, smul_eq_mul] at hsum
  have hsum_r : 2 * (∑ x ∈ S, (o x : ℝ)) ≤
      3 * (n : ℝ) + ((6 * (w - d + 1) - 12 * d : ℕ) : ℝ) := by
    have hnat : 2 * ∑ x ∈ S, o x ≤ 3 * n + (6 * (w - d + 1) - 12 * d) := by omega
    exact_mod_cast hnat
  rw [div_le_iff₀ hnpos]
  have hcancel : ((3 : ℝ) / 2 + ((6 * (w - d + 1) - 12 * d : ℕ) : ℝ) / (2 * (n : ℝ))) *
      (n : ℝ) = (3 * (n : ℝ) + ((6 * (w - d + 1) - 12 * d : ℕ) : ℝ)) / 2 := by
    field_simp [hnpos.ne']
  linarith

/-- Total pole increase per derivative for residual linear factors (`a ≤ 3` or nonsquarefree
quartic `a = 4, i ≤ 3`) with `b ≤ 5`. -/
theorem linear_pole_increase_le_seven (a b i : ℕ)
    (ha : a ≤ 4) (hb : b ≤ 5) (hi : i ≤ a) (hnsq : a ≤ 3 ∨ i ≤ 3) :
    a + i + (b - a - 1) ≤ 7 := by
  omega

/-- Interpolation rank function matching `probe_sixteenth_list_adaptive_quotient.py`. -/
def interpRank (order cap : ℕ) : ℕ :=
  if order = 0 then 0 else
  let a := min (order / 2) cap
  let savings :=
    a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) / 2 +
      a * (a - 1) * (2 * a - 1) / 3
  (cap + 1) * order * (order + 1) / 2 - savings

/-- Single term of the interpolation slot count at derivative power `p`. -/
def slotTerm (w d p : ℕ) : ℕ :=
  if w ≤ (d - 1) * p then 0 else
    let room := w - (d - 1) * p
    let h := (room + d - 1) / d
    h * room - d * h * (h - 1) / 2

/-- Depth-12 binary-split sum of `slotTerm w d` over `[lo, lo + len)`. -/
def slotsTree (w d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 0
  | 0, lo, 1 => slotTerm w d lo
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, lo, 1 => slotTerm w d lo
  | f + 1, lo, n =>
    let half := n / 2
    slotsTree w d f lo half + slotsTree w d f (lo + half) (n - half)

/-- Fast slot count for derivative cap `cap ≤ 4095` and degree `d`. -/
def slotsFast (w cap d : ℕ) : ℕ := slotsTree w d 12 0 (cap + 1)

private lemma slotsTree_eq_sum (w d : ℕ) : ∀ (f lo n : ℕ), n ≤ 2 ^ f →
    slotsTree w d f lo n = ∑ p ∈ Ico lo (lo + n), slotTerm w d p
  | 0, lo, n, hn => by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · simp [slotsTree]
    · rw [slotsTree, show lo + 1 = lo.succ by omega, Nat.Ico_succ_singleton, sum_singleton]
  | _ + 1, _, 0, _ => by simp [slotsTree]
  | _ + 1, lo, 1, _ => by
    rw [slotsTree, show lo + 1 = lo.succ by omega, Nat.Ico_succ_singleton, sum_singleton]
  | f + 1, lo, n + 2, hn => by
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    have ih1 := slotsTree_eq_sum w d f lo ((n + 2) / 2) (by omega)
    have ih2 := slotsTree_eq_sum w d f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) (by omega)
    have hunf : slotsTree w d (f + 1) lo (n + 2) =
        slotsTree w d f lo ((n + 2) / 2) +
        slotsTree w d f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) := rfl
    rw [hunf, ih1, ih2, show lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2) = lo + (n + 2) by omega]
    exact sum_Ico_consecutive _ (by omega) (by omega)

/-- Exact equivalence between `slotsFast` and the defining sum over `p ∈ range (cap + 1)`. -/
theorem slotsFast_eq_sum (w cap d : ℕ) (hcap : cap < 4096) :
    slotsFast w cap d = ∑ p ∈ range (cap + 1), slotTerm w d p := by
  have h := slotsTree_eq_sum w d 12 0 (cap + 1) (by omega)
  simpa [slotsFast, Nat.Ico_zero_eq_range] using h

/-- Exact quotient, primary, Bezout, and residual factor checks for
`eighth-list-quartic-discriminant.md` (`n = 2^30`, `d = n/8 - 1`, `t = 369,625,061`). -/
theorem eighth_quartic_disc_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t : ℕ := 369625061
    let t0 : ℕ := t + 10000000
    let stock : ℕ := n / 40
    let b : ℕ := (8 * t - 1) / (d - 1)
    let r : ℕ := 3000
    let h : ℕ := 1500
    let marginFloor := fun (w : ℕ) =>
      let mean : ℚ := 3 / 2 + (6 * (w - d + 1) - 12 * d : ℚ) / (2 * n)
      let loc : ℚ := (interpRank r h - interpRank r (h - 1) : ℕ) +
        ((interpRank r (h - 1) - interpRank (r - 1) (h - 1) : ℕ) : ℚ) * mean
      (slotsFast (r * t) h d - slotsFast (r * t - w) (h - 1) d : ℕ) - (n : ℚ) * loc
    n - t = 704116763 ∧
    t0 * t0 ≤ n * d ∧ n * d < (t0 + 1) * (t0 + 1) ∧
    slotsFast (8 * t) 3 d - n * interpRank 8 3 = 898972636 ∧
    b * ((3000 * t - 1) / (d - 1)) < stock ∧
    (55779081227643 : ℚ) ≤ marginFloor (5 * d - 1) ∧
    (207934467427893 : ℚ) ≤ marginFloor (6 * d - 2) ∧
    (2 * 2 * 2 - 4 + 2 + d * (16 - 4 - 8) : ℚ) + 2 * ((n - d : ℚ) / (t - d)) +
      3 * stock + b ≤ n ∧
    5 + 7 * d + 3 * stock + b ≤ n ∧
    ((n - d : ℚ) / (t - d)) < stock ∧
    3 * stock + b ≤ n := by
  have hs0 : slotsFast (8 * 369625061) 3 (2 ^ 30 / 8 - 1) =
      898972636 + 2 ^ 30 * interpRank 8 3 := by decide
  have hs1 : slotsFast (3000 * 369625061) 1500 (2 ^ 30 / 8 - 1) -
      slotsFast (3000 * 369625061 - (5 * (2 ^ 30 / 8 - 1) - 1)) 1499 (2 ^ 30 / 8 - 1) =
      10628847693037143 := by decide
  have hs2 : slotsFast (3000 * 369625061) 1500 (2 ^ 30 / 8 - 1) -
      slotsFast (3000 * 369625061 - (6 * (2 ^ 30 / 8 - 1) - 2)) 1499 (2 ^ 30 / 8 - 1) =
      12140259544870893 := by decide
  have hr1 : interpRank 3000 1500 - interpRank 3000 1499 = 2251500 := by decide
  have hr2 : interpRank 3000 1499 - interpRank 2999 1499 = 3375750 := by decide
  dsimp only
  rw [hs0, hs1, hs2, hr1, hr2]
  norm_num

end ProximityGap.EighthListQuarticDiscriminant
