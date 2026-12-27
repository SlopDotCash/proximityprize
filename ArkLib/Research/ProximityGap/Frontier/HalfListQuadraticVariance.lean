/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Half-rate list safety from a second contact moment (`half-list-quadratic-variance.md`)

Standalone Mathlib-only formalization of the local quotient-length bound, Young's-inequality
mean-order bound, shifted-mean linear-row adjustment, and exact parameter checks in
`docs/research/proximity-gap/half-list-quadratic-variance.md`:

1. **`local_quotient_length_and_sq_pad`:** `m * (2 * m + 1) - 2 * (m * (m + 1) / 2) = m^2` for
   all `m : ℕ`, and `(o - 2)^2 ≤ (max 0 (o - 2))^2 + 4` for all `o : ℕ` (permitting `o = 0, 1`).
2. **`young_mean_order_bound`:** from `∑ p_x = n s`, `n⁻¹ ∑ (p_x - s)^2 ≤ σ^2`,
   `n⁻¹ ∑ p_x o_x ≤ s + (w - d + 1) / n`, and `n⁻¹ ∑ (o_x - 2)^2 ≤ I + 4`, Young's inequality
   at any `c ≥ 2` and `θ > 0` yields
   `(s + θ (c - 2)) * ō ≤ s + (w - d + 1) / n + σ^2 / (2 θ)`
   `+ (θ / 2) (I + 4 + 4(c - 2) + (c - 2)^2)`.
3. **`shifted_mean_row_adjustment`:** for `s ≤ s0` and `∀ x ∈ S, Q x ≤ Qmax`,
   `∑ (s0 - s) * Q x ≤ n * (s0 - s) * Qmax`.
4. **`half_quad_var_params`:** exact checks for `n = 2^30`, `d = n/2 - 1`,
   `t = ⌊√(nd)⌋ - 900,000 = 758,350,124`, `n - t = 315,391,700`, `L = 900,000`, `b0 = 15`,
   `2 L + b0 = 1,800,015`, primary surplus `slots(11 t, 2, d) - n * interpRank 11 2 = 110,544,294`,
   secondary Bezout bound `b0 * ((40000 t - 1) / (d - 1)) = 847,515 < L`, and the `28` quadratic
   weight intervals.

Note: Standalone inequalities and parameter checks only. They do not formalize scalarization,
the weighted Sylvester resultant bound, the 28/179 adaptive interpolation board checks in
`probe_half_list_quadratic_variance.py`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.HalfListQuadraticVariance

open Finset
open scoped BigOperators

/-- Local quotient-length dimension identity and quadratic padding for `o ∈ {0, 1}`. -/
theorem local_quotient_length_and_sq_pad (m o : ℕ) :
    m * (2 * m + 1) - m * (m + 1) = m ^ 2 ∧
    2 * (m * (m + 1) / 2) = m * (m + 1) ∧
    ((o : ℤ) - 2) ^ 2 ≤ (max 0 ((o : ℤ) - 2)) ^ 2 + 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have hmul : m * (m + 1) + m ^ 2 = m * (2 * m + 1) := by ring
    omega
  · have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    exact Nat.mul_div_cancel' heven
  · by_cases h : o ≤ 1
    · have : o = 0 ∨ o = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    · have hmax : max (0 : ℤ) ((o : ℤ) - 2) = (o : ℤ) - 2 := max_eq_right (by omega)
      rw [hmax]; omega

/-- Young's-inequality mean-order bound expanded around `o = 2`. -/
theorem young_mean_order_bound {α : Type*}
    (S : Finset α) (p o : α → ℝ) (n : ℕ) (s w d σ2 I c θ : ℝ)
    (hS : S.card = n) (hn : 0 < n) (hθ : 0 < θ)
    (hmean_p : (∑ x ∈ S, p x) / (n : ℝ) = s)
    (hvar_p : (∑ x ∈ S, (p x - s) ^ 2) / (n : ℝ) ≤ σ2)
    (hpo : (∑ x ∈ S, p x * o x) / (n : ℝ) ≤ s + (w - d + 1) / (n : ℝ))
    (ho2 : (∑ x ∈ S, (o x - 2) ^ 2) / (n : ℝ) ≤ I + 4) :
    (s + θ * (c - 2)) * ((∑ x ∈ S, o x) / (n : ℝ)) ≤
      s + (w - d + 1) / (n : ℝ) + σ2 / (2 * θ) +
        (θ / 2) * (I + 4 + 4 * (c - 2) + (c - 2) ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_ps : ∑ x ∈ S, (p x - s) = 0 := by
    rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul]
    have hp := (div_eq_iff hnpos.ne').mp hmean_p
    linarith
  have hpt_young : ∀ x ∈ S,
      s * o x ≤ p x * o x - c * (p x - s) +
        (p x - s) ^ 2 / (2 * θ) + (θ / 2) * (o x - c) ^ 2 := by
    intro x _
    have hsq : 0 ≤ ((p x - s) + θ * (o x - c)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left
      (show 0 ≤ ((p x - s) + θ * (o x - c)) ^ 2 from hsq)
      (show 0 ≤ (1 : ℝ) / (2 * θ) by positivity)
    have hsimp : (1 : ℝ) / (2 * θ) * ((p x - s) + θ * (o x - c)) ^ 2 =
        (p x - s) ^ 2 / (2 * θ) + (p x - s) * (o x - c) +
          (θ / 2) * (o x - c) ^ 2 := by
      field_simp [hθ.ne']; ring
    linarith
  have hsum_y : s * ∑ x ∈ S, o x ≤
      (∑ x ∈ S, p x * o x) + (∑ x ∈ S, (p x - s) ^ 2) / (2 * θ) +
        (θ / 2) * ∑ x ∈ S, (o x - c) ^ 2 := by
    have h1 := sum_le_sum hpt_young
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
        ← mul_sum, hsum_ps, mul_zero, sub_zero, ← sum_div, ← mul_sum] at h1
    exact h1
  have hoc_id : ∑ x ∈ S, (o x - c) ^ 2 =
      (∑ x ∈ S, (o x - 2) ^ 2) - 2 * (c - 2) * (∑ x ∈ S, o x) +
        (n : ℝ) * (4 * (c - 2) + (c - 2) ^ 2) := by
    have hpt : ∀ x ∈ S, (o x - c) ^ 2 =
        (o x - 2) ^ 2 - 2 * (c - 2) * o x + (4 * (c - 2) + (c - 2) ^ 2) := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        sum_const, hS, nsmul_eq_mul]
  rw [hoc_id] at hsum_y
  have hdiv : s * ((∑ x ∈ S, o x) / (n : ℝ)) ≤
      (∑ x ∈ S, p x * o x) / (n : ℝ) +
        ((∑ x ∈ S, (p x - s) ^ 2) / (n : ℝ)) / (2 * θ) +
        (θ / 2) * ((∑ x ∈ S, (o x - 2) ^ 2) / (n : ℝ) -
          2 * (c - 2) * ((∑ x ∈ S, o x) / (n : ℝ)) +
          (4 * (c - 2) + (c - 2) ^ 2)) := by
    have hstep := div_le_div_of_nonneg_right hsum_y hnpos.le
    have hL : (s * ∑ x ∈ S, o x) / (n : ℝ) = s * ((∑ x ∈ S, o x) / (n : ℝ)) := by ring
    have hR : ((∑ x ∈ S, p x * o x) + (∑ x ∈ S, (p x - s) ^ 2) / (2 * θ) +
        (θ / 2) * ((∑ x ∈ S, (o x - 2) ^ 2) - 2 * (c - 2) * (∑ x ∈ S, o x) +
          (n : ℝ) * (4 * (c - 2) + (c - 2) ^ 2))) / (n : ℝ) =
        (∑ x ∈ S, p x * o x) / (n : ℝ) +
        ((∑ x ∈ S, (p x - s) ^ 2) / (n : ℝ)) / (2 * θ) +
        (θ / 2) * ((∑ x ∈ S, (o x - 2) ^ 2) / (n : ℝ) -
          2 * (c - 2) * ((∑ x ∈ S, o x) / (n : ℝ)) +
          (4 * (c - 2) + (c - 2) ^ 2)) := by
      field_simp [hnpos.ne', hθ.ne']
    linarith
  have hvar_div : ((∑ x ∈ S, (p x - s) ^ 2) / (n : ℝ)) / (2 * θ) ≤ σ2 / (2 * θ) :=
    div_le_div_of_nonneg_right hvar_p (by positivity)
  have hθ2 : (θ / 2) * ((∑ x ∈ S, (o x - 2) ^ 2) / (n : ℝ)) ≤ (θ / 2) * (I + 4) :=
    mul_le_mul_of_nonneg_left ho2 (by positivity)
  linarith

/-- Adjusting a pointwise row evaluated at a slightly larger mean `s0 ≥ s`. -/
theorem shifted_mean_row_adjustment {α : Type*}
    (S : Finset α) (Q : α → ℝ) (n : ℕ) (s s0 Qmax : ℝ)
    (hS : S.card = n) (hs : s ≤ s0) (hQ : ∀ x ∈ S, Q x ≤ Qmax) :
    ∑ x ∈ S, (s0 - s) * Q x ≤ (n : ℝ) * (s0 - s) * Qmax := by
  have hnn : 0 ≤ s0 - s := by linarith
  calc ∑ x ∈ S, (s0 - s) * Q x
      ≤ ∑ _x ∈ S, (s0 - s) * Qmax := sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hQ x hx) hnn
    _ = (n : ℝ) * (s0 - s) * Qmax := by rw [sum_const, hS, nsmul_eq_mul]; ring

/-- Interpolation rank function matching `probe_sixteenth_list_adaptive_quotient.py`. -/
def interpRank (order cap : ℕ) : ℕ :=
  if order = 0 then 0 else
  let a := min (order / 2) cap
  let savings :=
    a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) / 2 +
      a * (a - 1) * (2 * a - 1) / 3
  (cap + 1) * order * (order + 1) / 2 - savings

/-- Exact slot count for derivative cap `cap ≤ 2`. -/
def slotsSmall (w cap d : ℕ) : ℕ :=
  ∑ p ∈ range (cap + 1),
    if w ≤ (d - 1) * p then 0 else
      let room := w - (d - 1) * p
      let h := (room + d - 1) / d
      h * room - d * h * (h - 1) / 2

/-- Exact parameter checks for `half-list-quadratic-variance.md`. -/
theorem half_quad_var_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 2 - 1
    let t : ℕ := 758350124
    let t0 : ℕ := t + 900000
    let L : ℕ := 900000
    let P : ℕ := 11 * t
    let b0 : ℕ := (P - 1) / (d - 1)
    let cutQ : List ℕ :=
      ((List.range (P / d + 2)).flatMap (fun j =>
        if 2 ≤ j then [j * d - 2, j * d] else [])).filter
        (fun x => 2 * (d - 1) ≤ x && x ≤ P)
    t0 * t0 ≤ n * d ∧ n * d < (t0 + 1) * (t0 + 1) ∧
    n - t = 315391700 ∧
    b0 = 15 ∧
    2 * L + b0 = 1800015 ∧
    slotsSmall P 2 d - n * interpRank 11 2 = 110544294 ∧
    b0 * ((40000 * t - 1) / (d - 1)) = 847515 ∧
    b0 * ((40000 * t - 1) / (d - 1)) < L ∧
    (2 * (d - 1) :: P :: cutQ).eraseDups.length - 1 = 28 := by
  have hs : slotsSmall (11 * 758350124) 2 (2 ^ 30 / 2 - 1) =
      110544294 + 2 ^ 30 * interpRank 11 2 := by decide
  dsimp only
  rw [hs]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have h2 : (2 * (2 ^ 30 / 2 - 1 - 1) :: 11 * 758350124 ::
      ((List.range (11 * 758350124 / (2 ^ 30 / 2 - 1) + 2)).flatMap (fun j =>
        if 2 ≤ j then [j * (2 ^ 30 / 2 - 1) - 2, j * (2 ^ 30 / 2 - 1)] else [])).filter
        (fun x => 2 * (2 ^ 30 / 2 - 1 - 1) ≤ x && x ≤ 11 * 758350124)).eraseDups.length = 29 := by
    decide
  rw [h2]

end ProximityGap.HalfListQuadraticVariance
