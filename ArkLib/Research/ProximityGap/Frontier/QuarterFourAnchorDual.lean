/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A two-endpoint certificate for the first quarter-rate list bound (`quarter-four-anchor-dual.md`)

Standalone Mathlib-only formalization of the order tangent, four-anchor concave quadratic
envelope, price monotonicity, optimality lower bound, and exact two-row comparison table from
`docs/research/proximity-gap/quarter-four-anchor-dual.md`
(`scripts/probes/probe_quarter_four_anchor_dual.py`):

1. **`order_tangent_four`:** proves `4 o - 7 <= o^2 - o - 1` for every integer `o` (difference
   `(o - 2) (o - 3) >= 0`).
2. **`four_anchor_envelope_and_opt`:** for `F(q) = 1 - (1 - q)^4`, `F'(q) = 4 (1 - q)^3`,
   `c(x) = 2 (1 - x)^3 / x`, and `a(x) = F(x) - x F'(x) / 2` over `ℚ`:
   - low-length inequality `F(u) <= a(x) + c(x) u^2` for all `0 < x < 1` and `u : ℚ`;
   - high-length inequality `4 u <= 3 a(x) + c(x) u^2` whenever `3 a(x) c(x) >= 4`, `0 < x < 1`;
   - optimality `J * F(x_*) <= a * J + c * eta` for any feasible `(a, c)` when `x_*^2 = eta / J`.
3. **`four_anchor_monotonicity`:** proves `a(x)` is nondecreasing and `c(x)` is nonincreasing on
   `(0, 1]`, and `F'(s) <= 2 c(q) s` for `0 < q <= s <= 1`.
4. **`quarter_four_anchor_params`:** verifies `n = 2^30`, `540,186,851 - 540,145,824 = 41,027`,
   `s > 61 / 125`, and both table rows (`540,186,851`: `62 * 4161 + 5 = 257,987 < 257,988 + 1`;
   `540,186,852`: `257,967 + 1 < 62 * 4162 + 5 = 258,049`).

This file does NOT formalize the order-5,000,000 quotient board, the exterior-word variance
reduction, the tame split-fiber count, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterFourAnchorDual

/-! ### 1. Integral order tangent `4 o - 7 <= o^2 - o - 1` -/

theorem order_tangent_four (o : ℤ) : 4 * o - 7 ≤ o ^ 2 - o - 1 := by
  have hprod : 0 ≤ (o - 2) * (o - 3) := by
    by_cases h : o ≤ 2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

/-! ### 2. Four-anchor concave quadratic envelope and optimality -/

def F4 (q : ℚ) : ℚ := 1 - (1 - q) ^ 4
def F4' (q : ℚ) : ℚ := 4 * (1 - q) ^ 3
def anchorC (x : ℚ) : ℚ := F4' x / (2 * x)
def anchorA (x : ℚ) : ℚ := F4 x - x * F4' x / 2

theorem four_anchor_envelope_and_opt (x u : ℚ)
    (hx0 : 0 < x) (hx1 : x < 1) :
    F4 u ≤ anchorA x + anchorC x * u ^ 2 ∧
    (4 ≤ 3 * anchorA x * anchorC x → 4 * u ≤ 3 * anchorA x + anchorC x * u ^ 2) ∧
    (∀ a c J eta : ℚ, 0 < J → eta = J * x ^ 2 →
      F4 x ≤ a + c * x ^ 2 → J * F4 x ≤ a * J + c * eta) := by
  have hc_pos : 0 < anchorC x := by
    unfold anchorC F4'
    exact div_pos (by positivity [show 0 < 1 - x by linarith]) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hconc : F4 u ≤ F4 x + F4' x * (u - x) := by
      unfold F4 F4'
      have hfac : (1 - (1 - x) ^ 4) + 4 * (1 - x) ^ 3 * (u - x) - (1 - (1 - u) ^ 4) =
          (u - x) ^ 2 * ((2 - x - u) ^ 2 + 2 * (1 - x) ^ 2) := by ring
      have hpos : 0 ≤ (u - x) ^ 2 * ((2 - x - u) ^ 2 + 2 * (1 - x) ^ 2) := by positivity
      linarith
    have hdiff : anchorA x + anchorC x * u ^ 2 - (F4 x + F4' x * (u - x)) =
        anchorC x * (u - x) ^ 2 := by
      unfold anchorA anchorC
      field_simp [ne_of_gt hx0]
      ring
    have hnn : 0 ≤ anchorC x * (u - x) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  · intro h3ac
    have hsq : 0 ≤ (anchorC x * u - 2) ^ 2 := sq_nonneg _
    nlinarith
  · intro a c J eta hJ heta hlow
    rw [heta]; nlinarith

/-! ### 3. Price monotonicity and derivative bound -/

theorem four_anchor_monotonicity (x y q s : ℚ)
    (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hq0 : 0 < q) (hqs : q ≤ s) (hs1 : s ≤ 1) :
    anchorA x ≤ anchorA y ∧
    anchorC y ≤ anchorC x ∧
    F4' s ≤ 2 * anchorC q * s := by
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  refine ⟨?_, ?_, ?_⟩
  · unfold anchorA F4 F4'
    have hdiff :
        (1 - (1 - y) ^ 4 - y * (4 * (1 - y) ^ 3) / 2) -
          (1 - (1 - x) ^ 4 - x * (4 * (1 - x) ^ 3) / 2) =
        (y - x) * ((1 + x) * (1 - x) ^ 2 + (x + y) * (1 - x) * (1 - y) +
          (1 + y) * (1 - y) ^ 2) := by ring
    have hnn : 0 ≤ (y - x) * ((1 + x) * (1 - x) ^ 2 + (x + y) * (1 - x) * (1 - y) +
        (1 + y) * (1 - y) ^ 2) := by
      have : 0 ≤ 1 - x := by linarith
      have : 0 ≤ 1 - y := by linarith
      have : 0 ≤ y - x := by linarith
      positivity
    linarith
  · unfold anchorC F4'
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : (1 - y) ^ 3 ≤ (1 - x) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : 0 ≤ (1 - x) ^ 3 := pow_nonneg (by linarith) 3
    nlinarith
  · unfold anchorC F4'
    have h1 : (1 - s) ^ 3 ≤ (1 - q) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : 0 ≤ (1 - q) ^ 3 := pow_nonneg (by linarith) 3
    have hmul : 2 * (4 * (1 - q) ^ 3 / (2 * q)) * s = 4 * (1 - q) ^ 3 * (s / q) := by
      field_simp [ne_of_gt hq0]
    rw [hmul]
    have hratio : 1 ≤ s / q := (one_le_div hq0).mpr hqs
    nlinarith

/-! ### 4. Exact two-row parameter checks (`540,186,851` vs `540,186,852`) -/

theorem quarter_four_anchor_params :
    let n : ℕ := 2 ^ 30
    let e1 : ℕ := 540186851
    let e2 : ℕ := 540186852
    let r1 : ℕ := 1073482836
    let r2 : ℕ := 1073482857
    let k1 : ℕ := n - r1 - 1000
    let k2 : ℕ := n - r2 - 1000
    e1 - 540145824 = 41027 ∧
    e2 = e1 + 1 ∧
    61 * n < 125 * (n - e1) ∧
    k1 = 257988 ∧
    62 * 4161 + 5 = 257987 ∧
    62 * 4161 + 5 < k1 + 1 ∧
    k2 = 257967 ∧
    62 * 4162 + 5 = 258049 ∧
    k2 + 1 < 62 * 4162 + 5 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterFourAnchorDual
