/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Four named list bounds from a cubic primary equation (`joint-list-contact-boards.md`)

Standalone Mathlib-only formalization of the curve-bound monotonicity, affine linear-mean
structure, and all four exact board/adaptive/linear-budget certificates from
`docs/research/proximity-gap/joint-list-contact-boards.md`
(`scripts/probes/probe_joint_list_contact_boards.py`):

1. **`normalized_curve_budget_mono`:** monotonicity in total degree `B` of the normalized
   differential-curve bound `2 B v - v^2 + B + d (4 B v - 2 B - 2 v^2) + v * tail` for `v >= 1`,
   `d >= 0`.
2. **`linear_mean_order_affine_and_saving`:** proves the linear-equation mean-order bound
   `mean(w, j) = (N (j (j + 1) + 1) + a w + b (w - d + 1) - a b d - saved) / (2 j N)` is
   antitone in the exterior-word saving `saved` and affine in `w` (hence endpoint-checked when
   `(a, b)` and the sign of `j t - w` are fixed).
3. **`cubic_board_params_all_four`:** verifies exact `t = isqrt(n d) - extra`, safe radius
   `n - t` (`816,806,371`, `697,616,763`, `705,616,763`, `543,870,914`), degree bound
   `b = (34, 16, 24, 17)`, `stock = n / 40 = 26,843,545`, uniform linear Bezout, only-linear,
   linear-with-exterior, integral-linear, and all-small-groups budget inequalities across all
   four boards.
4. **`adaptive_rows_bezout_and_curve_ok`:** verifies all eight adaptive `(v, h, lam, cutoff)`
   rows across the four boards: `lam * s < 2000`, exact `cap_weight` floor, mixed Bezout
   `eligible > v * floor((cw - 1) / d) + h * b`, and normalized curve budget when `cutoff > v`.

This file does NOT formalize scalarization, the cubic primary/secondary `slots` and `rank`
tables, the finite local envelope checks for `base`/`jump`, the normalized differential-curve
theorem, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.JointListContactBoards

/-! ### 1. Normalized differential-curve bound monotonicity -/

def normCurve (B v d tail : ℚ) : ℚ :=
  2 * B * v - v ^ 2 + B + d * (4 * B * v - 2 * B - 2 * v ^ 2) + v * tail

theorem normalized_curve_budget_mono (B1 B2 v d tail : ℚ)
    (hB : B1 ≤ B2) (hv : 1 ≤ v) (hd : 0 ≤ d) :
    normCurve B1 v d tail ≤ normCurve B2 v d tail := by
  unfold normCurve
  have h1 : 0 ≤ 2 * v + 1 := by linarith
  have h2 : 0 ≤ d * (4 * v - 2) := mul_nonneg hd (by linarith)
  nlinarith

/-! ### 2. Linear-equation mean-order formula: saving and affinity -/

def linearMean (N d a b j : ℚ) (w saved : ℚ) : ℚ :=
  (N * (j * (j + 1) + 1) + a * w + b * (w - d + 1) - a * b * d - saved) / (2 * j * N)

theorem linear_mean_order_affine_and_saving (N d a b j : ℚ)
    (hN : 0 < N) (hj : 0 < j) :
    (∀ w s1 s2 : ℚ, s1 ≤ s2 →
      linearMean N d a b j w s2 ≤ linearMean N d a b j w s1) ∧
    (∀ w1 w2 θ s0 s1 : ℚ,
      linearMean N d a b j ((1 - θ) * w1 + θ * w2) ((1 - θ) * s0 + θ * s1) =
      (1 - θ) * linearMean N d a b j w1 s0 + θ * linearMean N d a b j w2 s1) := by
  have hden : 0 < 2 * j * N := by positivity
  constructor
  · intro w s1 s2 hs
    unfold linearMean
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  · intro w1 w2 θ s0 s1
    unfold linearMean
    field_simp [ne_of_gt hN, ne_of_gt hj]
    ring

/-! ### 3. Four cubic-primary board certificates -/

private def boardOk (q mult extra r0 tExp radiusExp bExp : ℕ) : Bool :=
  let n : ℕ := 2 ^ 30
  let d : ℕ := n / q - 1
  let t : ℕ := tExp
  let P : ℕ := r0 * t
  let b : ℕ := (P - 1) / (d - 1)
  let stock : ℕ := n / 40
  let budget : ℕ := mult * n
  let base : ℕ := 1 + mult * q / 2
  decide (
    (t + extra) ^ 2 ≤ n * d ∧
    n * d < (t + extra + 1) ^ 2 ∧
    n - t = radiusExp ∧
    b = bExp ∧
    stock = 26843545 ∧
    b * ((3000 * t - 1) / (d - 1)) < stock ∧
    base + (2 * base - 2) * d ≤ budget ∧
    base - 1 + (2 * base - 4) * d + 3 * stock + b ≤ budget ∧
    (n - d) / (t - d) < stock ∧
    3 * stock + b < budget)

theorem cubic_board_params_all_four :
    boardOk 16 1 11500000 9 256935453 816806371 34 = true ∧
    boardOk 8 1 3500000 6 376125061 697616763 16 = true ∧
    boardOk 8 2 11500000 9 368125061 705616763 24 = true ∧
    boardOk 4 2 7000000 9 529870910 543870914 17 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold boardOk; norm_num)

/-! ### 4. All eight adaptive `(v, h, lam, cutoff)` rows across the four boards -/

private def adaptiveRowOk (q mult tNat bNat v h lam cutoff cw : ℕ) : Bool :=
  let n : ℚ := (2 ^ 30 : ℚ)
  let d : ℚ := n / (q : ℚ) - 1
  let t : ℚ := (tNat : ℚ)
  let s : ℚ := t / n
  let stock : ℕ := 2 ^ 30 / 40
  let m0 : ℚ := (stock - bNat ^ 2 : ℕ)
  let var : ℚ := d / n - s ^ 2 + (s - d / n) / m0
  let cwVal : ℚ := 1997 * t + (lam : ℚ) * n * var
  let elig : ℚ := 2 * m0 * t / (3 * t + 1 + (lam : ℚ) * n * var)
  let dNat : ℕ := 2 ^ 30 / q - 1
  let bez : ℕ := v * ((cw - 1) / dNat) + h * bNat
  let budget : ℚ := (mult : ℚ) * n
  let curveOk : Bool :=
    if cutoff > v then
      let B : ℚ := (cutoff - 1 : ℕ)
      decide (normCurve B v d ((n - d) / (t - d)) + 3 * (stock : ℚ) + (bNat : ℚ) ≤ budget)
    else true
  decide ((lam : ℚ) * s < 2000 ∧
    (cw : ℚ) ≤ cwVal ∧ cwVal < (cw : ℚ) + 1 ∧
    (bez : ℚ) < elig) && curveOk

theorem adaptive_rows_bezout_and_curve_ok :
    adaptiveRowOk 16 1 256935453 34 2 600 7109 4 553101305891 = true ∧
    adaptiveRowOk 16 1 256935453 34 3 700 6902 4 551936549991 = true ∧
    adaptiveRowOk 8 1 376125061 16 2 500 4999 3 763436653809 = true ∧
    adaptiveRowOk 8 1 376125061 16 3 600 4857 3 763086840487 = true ∧
    adaptiveRowOk 8 2 368125061 24 2 500 5107 4 776045510301 = true ∧
    adaptiveRowOk 8 2 368125061 24 3 600 4963 4 774892276320 = true ∧
    adaptiveRowOk 4 2 529870910 17 2 400 3650 3 1083535679330 = true ∧
    adaptiveRowOk 4 2 529870910 17 3 500 3549 3 1082833287364 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold adaptiveRowOk normCurve; norm_num)

end ArkLib.Research.ProximityGap.Frontier.JointListContactBoards
