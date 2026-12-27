/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# List bounds from coefficient intersections of a linear differential equation
(`linear-contact-quotient.md`)

Standalone Mathlib-only formalization of the local plane-intersection colength bound,
Sylvester X-degree monotonicity, summed mean-order bound (eq. 1), and exact parameter checks
for both named prime bounds in `docs/research/proximity-gap/linear-contact-quotient.md`
(`scripts/probes/probe_linear_contact_quotient.py`):

1. **`plane_intersection_colength_and_quad`:** verifies the quotient dimension identity
   `m (2 m + 1) - m (m + 1) + (m - 1) = m^2 + m - 1 = o^2 - o - 1` (`m = o - 1`, `o >= 2`)
   and the pointwise quadratic bound `2 j o <= j (j + 1) + 1 + max(0, o^2 - o - 1)` for all
   integers `j >= 2` and `o >= 0`.
2. **`sylvester_degree_mono`:** proves `a0 D + b0 (D - d + 1) - d a0 b0` is nondecreasing in
   `(a0, b0)` for `0 <= a0 <= a`, `0 <= b0 <= b` whenever `a d <= D - d + 1` and `b d <= D`.
3. **`linear_contact_sum_bound`:** sums the pointwise quadratic inequality over any finite grid
   `X` to derive `2 j * sum_{x in X} o_x <= (j (j + 1) + 1) |X| + a D + b (D - d + 1) - d a b`
   whenever `sum_{x in X} I_x <= a D + b (D - d + 1) - d a b`.
4. **`linear_contact_params`:** verifies exact `t = isqrt(n d) - extra`, safe radii
   (`806,056,371` at first-prime `1/16`, `695,116,763` at `1/8`), degree bounds `b0`,
   secondary Bezout `b0 * floor((6000 t - 1)/(d - 1)) < threshold - b0^2`, integral-family
   cap `(n - d)/(t - d) < threshold`, `2 (5 + 8 d) + 6 = 16 n / rate`, one-smaller-group
   budgets, and unique-linear-factor bound `4 + 6 d + threshold + b0 < n` at `1/8`.

This file does NOT formalize scalarization, Nakayama surjectivity onto the local intersection
algebra, the secondary `slots`/`rank` tables for `r = 6000`, the normalized differential-curve
theorem, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LinearContactQuotient

open Finset

/-! ### 1. Local plane-intersection colength and quadratic tangent bound -/

theorem plane_intersection_colength_and_quad (o j : ℤ) (ho : 0 ≤ o) (hj : 2 ≤ j) :
    (2 ≤ o →
      let m := o - 1
      m * (2 * m + 1) - m * (m + 1) + (m - 1) = m ^ 2 + m - 1 ∧
      m ^ 2 + m - 1 = o ^ 2 - o - 1) ∧
    2 * j * o ≤ j * (j + 1) + 1 + (if 2 ≤ o then o ^ 2 - o - 1 else 0) := by
  refine ⟨fun ho2 => ⟨by ring, by ring⟩, ?_⟩
  by_cases ho2 : 2 ≤ o
  · simp only [ho2, ↓reduceIte]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show o - j ≤ o - j by rfl)) (le_refl (0 : ℤ)),
      show 0 ≤ (o - j) * (o - j - 1) by
        by_cases h1 : o ≤ j
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)]
  · simp only [ho2, ↓reduceIte]
    have ho1 : o ≤ 1 := by omega
    nlinarith

/-! ### 2. Sylvester X-degree monotonicity up to the integer caps -/

theorem sylvester_degree_mono (a0 b0 a b d D : ℤ)
    (ha0b : a0 ≤ a) (hb0b : b0 ≤ b) (hd : 0 ≤ d)
    (haD : a * d ≤ D - d + 1) (hbD : b * d ≤ D) :
    a0 * D + b0 * (D - d + 1) - d * a0 * b0 ≤ a * D + b * (D - d + 1) - d * a * b := by
  have h1 : (a - a0) * (D - d * b0) ≥ 0 :=
    mul_nonneg (by omega) (by nlinarith)
  have h2 : (b - b0) * (D - d + 1 - d * a) ≥ 0 :=
    mul_nonneg (by omega) (by nlinarith)
  nlinarith

/-! ### 3. Summed linear-contact inequality (eq. 1) -/

theorem linear_contact_sum_bound {α : Type*} (X : Finset α) (o I : α → ℤ)
    (a b d D j : ℤ) (hj : 2 ≤ j) (ho : ∀ x ∈ X, 0 ≤ o x)
    (hI : ∀ x ∈ X, (if 2 ≤ o x then o x ^ 2 - o x - 1 else 0) ≤ I x)
    (hIsum : ∑ x ∈ X, I x ≤ a * D + b * (D - d + 1) - d * a * b) :
    2 * j * ∑ x ∈ X, o x ≤
      (j * (j + 1) + 1) * (X.card : ℤ) + a * D + b * (D - d + 1) - d * a * b := by
  have hpt : ∀ x ∈ X, 2 * j * o x ≤ j * (j + 1) + 1 + I x := fun x hx =>
    le_trans (plane_intersection_colength_and_quad (o x) j (ho x hx) hj).2 (by linarith [hI x hx])
  calc
    2 * j * ∑ x ∈ X, o x = ∑ x ∈ X, 2 * j * o x := by rw [mul_sum]
    _ ≤ ∑ x ∈ X, (j * (j + 1) + 1 + I x) := sum_le_sum hpt
    _ = (X.card : ℤ) * (j * (j + 1) + 1) + ∑ x ∈ X, I x := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (j * (j + 1) + 1) * (X.card : ℤ) + a * D + b * (D - d + 1) - d * a * b := by linarith

/-! ### 4. Exact parameter checks for first-prime 1/16 and both-prime 1/8 -/

private def caseOk (rate extra r0 tExp radiusExp b0Exp : ℕ) : Bool :=
  let n : ℕ := 2 ^ 30
  let d : ℕ := n / rate - 1
  let t : ℕ := tExp
  let P : ℕ := r0 * t
  let b0 : ℕ := (P - 1) / (d - 1)
  let thr : ℕ := if rate = 8 then n / 8 else n / 4
  let M0 : ℕ := thr - b0 ^ 2
  let gCap : ℕ := 5 + 8 * d
  let budget : ℕ := 16 * n / rate
  decide (
    (t + extra) ^ 2 ≤ n * d ∧
    n * d < (t + extra + 1) ^ 2 ∧
    n - t = radiusExp ∧
    b0 = b0Exp ∧
    b0 * ((6000 * t - 1) / (d - 1)) < M0 ∧
    (n - d) / (t - d) < thr ∧
    2 * gCap + 6 = budget ∧
    gCap + max thr (4 + 6 * d) + b0 ≤ budget ∧
    (rate = 8 → 4 + 6 * d + thr + b0 < n))

theorem linear_contact_params :
    caseOk 16 750000 5 267685453 806056371 19 = true ∧
    caseOk 8 1000000 6 378625061 695116763 16 = true := by
  refine ⟨?_, ?_⟩ <;> (unfold caseOk; norm_num)

end ArkLib.Research.ProximityGap.Frontier.LinearContactQuotient
