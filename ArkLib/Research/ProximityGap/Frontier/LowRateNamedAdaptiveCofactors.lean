/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Four low-rate list bounds at the named budgets (`low-rate-named-adaptive-cofactors.md`)

Standalone Mathlib-only formalization of the variance envelope, exterior-word Cauchy-Schwarz
bound, normalized curve budget comparisons, and exact rational certificates in
`docs/research/proximity-gap/low-rate-named-adaptive-cofactors.md`:

1. **`degree_six_variance_cap`:** from `Var(o) ≤ K + 1 + ō - ō^2` and `K + 7 - 4 ō ≤ J`,
   prove `Var(o) ≤ J + 1/4` (via `(5/2 - ō)^2 ≥ 0`).
2. **`exterior_word_cauchy_schwarz`:** averaging `∑_x p_x o_x ≤ D` over `n` sites with mean
   occupancy `s`, occupancy variance `≤ v_p`, and order floor `Z ≤ ō` with variance `≤ v_o`
   yields `s * Z - √(v_o * v_p) ≤ D / n` (so `s * Z - D / n > √(v_o * v_p)` excludes `1000`
   exterior words).
3. **`curve_bound_budget_checks`:** exact verification of the four named closed endpoints
   (`705,448,378`, `708,669,603`, `818,728,140`, `819,265,011`), all residual product and
   linear population budgets (`curveBound` and `max(deg + (2 deg - 2) d, (n - d) / (t - d))`),
   and mixed Bezout inequalities from `probe_low_rate_named_adaptive_cofactors.py`.
4. **`first_eighth_primary_and_cofactor_params`:** exact checks for the first-prime eighth-rate
   primary surplus `8,591,214`, quartic/degree-six Bezout prerequisites, cofactor rank
   `≤ 1,058,494,473`, nullity `≥ 15,246,351`, first-integral degree `m = 70`, split-fiber cap
   `5,185 < nullity + 1`, Riccati section count, and `6 d M^2 < 2^157`.

Note: Standalone inequalities and parameter checks only. They do not formalize scalarization,
the adaptive order-5000/10000/20000 interpolation boards, the plane-intersection estimate,
the tame-cover good-reduction theorem, the Riccati bound itself, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.LowRateNamedAdaptiveCofactors

open Finset
open scoped BigOperators

/-- Variance envelope `Var(o) ≤ J + 1/4` from `K + 7 - 4 ō ≤ J`. -/
theorem degree_six_variance_cap {K J m var : ℝ}
    (hvar : var ≤ K + 1 + m - m ^ 2)
    (hJ : K + 7 - 4 * m ≤ J) :
    var ≤ J + (1 : ℝ) / 4 := by
  nlinarith [sq_nonneg (m - (5 : ℝ) / 2)]

private lemma cauchy_cov_sq {α : Type*} (S : Finset α) (a b : α → ℝ) :
    (∑ x ∈ S, a x * b x) ^ 2 ≤ (∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2) := by
  have hnn : ∀ t : ℝ, 0 ≤ ∑ x ∈ S, (a x - t * b x) ^ 2 :=
    fun t => sum_nonneg fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ,
      0 ≤ (∑ x ∈ S, a x ^ 2) - 2 * t * (∑ x ∈ S, a x * b x) +
        t ^ 2 * (∑ x ∈ S, b x ^ 2) := by
    intro t
    have hid : ∑ x ∈ S, (a x - t * b x) ^ 2 =
        (∑ x ∈ S, a x ^ 2) - 2 * t * (∑ x ∈ S, a x * b x) +
          t ^ 2 * (∑ x ∈ S, b x ^ 2) := by
      have : ∀ x ∈ S, (a x - t * b x) ^ 2 =
          a x ^ 2 - 2 * t * (a x * b x) + t ^ 2 * b x ^ 2 := fun _ _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    linarith [hnn t]
  by_cases hB : ∑ x ∈ S, b x ^ 2 = 0
  · have hb0 : ∀ x ∈ S, b x = 0 := fun x hx => by
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hB x hx
      exact sq_eq_zero_iff.mp this
    have hab : ∑ x ∈ S, a x * b x = 0 := sum_eq_zero fun x hx => by rw [hb0 x hx, mul_zero]
    simp [hab, hB]
  · have hBpos : 0 < ∑ x ∈ S, b x ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hB)
    have hq := hquad ((∑ x ∈ S, a x * b x) / (∑ x ∈ S, b x ^ 2))
    have hmul := mul_le_mul_of_nonneg_right hq hBpos.le
    have hsimp : ((∑ x ∈ S, a x ^ 2) -
        2 * ((∑ x ∈ S, a x * b x) / (∑ x ∈ S, b x ^ 2)) * (∑ x ∈ S, a x * b x) +
        ((∑ x ∈ S, a x * b x) / (∑ x ∈ S, b x ^ 2)) ^ 2 * (∑ x ∈ S, b x ^ 2)) *
        (∑ x ∈ S, b x ^ 2) =
        (∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2) - (∑ x ∈ S, a x * b x) ^ 2 := by
      field_simp [hBpos.ne']; ring
    linarith

/-- Exterior-word Cauchy-Schwarz bound: `s * Z - √(v_o * v_p) ≤ D / n`. -/
theorem exterior_word_cauchy_schwarz {α : Type*}
    (S : Finset α) (p o : α → ℝ) (n : ℕ) (s Z vp vo D : ℝ)
    (hS : S.card = n) (hn : 0 < n)
    (hmean_p : (∑ x ∈ S, p x) / (n : ℝ) = s)
    (hmean_o : Z ≤ (∑ x ∈ S, o x) / (n : ℝ))
    (hs_nn : 0 ≤ s)
    (hvp : (∑ x ∈ S, (p x - s) ^ 2) / (n : ℝ) ≤ vp)
    (hvo : (∑ x ∈ S, (o x - (∑ y ∈ S, o y) / (n : ℝ)) ^ 2) / (n : ℝ) ≤ vo)
    (hdeg : ∑ x ∈ S, p x * o x ≤ D) :
    s * Z - Real.sqrt (vo * vp) ≤ D / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let om : ℝ := (∑ y ∈ S, o y) / (n : ℝ)
  have hsum_p : ∑ x ∈ S, p x = (n : ℝ) * s := (div_eq_iff hnpos.ne').mp hmean_p |>.trans
    (mul_comm _ _)
  have hsum_o : ∑ x ∈ S, o x = (n : ℝ) * om := by
    dsimp only [om]; field_simp [hnpos.ne']
  have hcov_id : ∑ x ∈ S, (p x - s) * (o x - om) =
      (∑ x ∈ S, p x * o x) - (n : ℝ) * s * om := by
    have hpt : ∀ x ∈ S, (p x - s) * (o x - om) =
        p x * o x - om * p x - s * o x + s * om := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
        ← mul_sum, ← mul_sum, sum_const, hS, nsmul_eq_mul, hsum_p, hsum_o]
    ring
  have hcs := cauchy_cov_sq S (fun x => o x - om) (fun x => p x - s)
  have hswap : ∑ x ∈ S, (o x - om) * (p x - s) = ∑ x ∈ S, (p x - s) * (o x - om) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [hswap] at hcs
  have hvo_nn : 0 ≤ vo := le_trans
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hnpos.le) hvo
  have hvp_nn : 0 ≤ vp := le_trans
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hnpos.le) hvp
  have hvo_m : ∑ x ∈ S, (o x - om) ^ 2 ≤ (n : ℝ) * vo :=
    (div_le_iff₀ hnpos).mp hvo |>.trans_eq (mul_comm _ _)
  have hvp_m : ∑ x ∈ S, (p x - s) ^ 2 ≤ (n : ℝ) * vp :=
    (div_le_iff₀ hnpos).mp hvp |>.trans_eq (mul_comm _ _)
  have hprod : (∑ x ∈ S, (p x - s) * (o x - om)) ^ 2 ≤
      ((n : ℝ) * Real.sqrt (vo * vp)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hvo_nn hvp_nn)]
    calc (∑ x ∈ S, (p x - s) * (o x - om)) ^ 2
        ≤ (∑ x ∈ S, (o x - om) ^ 2) * (∑ x ∈ S, (p x - s) ^ 2) := hcs
      _ ≤ ((n : ℝ) * vo) * ((n : ℝ) * vp) :=
          mul_le_mul hvo_m hvp_m (sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg hnpos.le hvo_nn)
      _ = (n : ℝ) ^ 2 * (vo * vp) := by ring
  have hlower : -(n : ℝ) * Real.sqrt (vo * vp) ≤ ∑ x ∈ S, (p x - s) * (o x - om) := by
    nlinarith [mul_nonneg hnpos.le (Real.sqrt_nonneg (vo * vp))]
  have hdeg_div : s * om - Real.sqrt (vo * vp) ≤ D / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]; linarith
  have hsZ : s * Z ≤ s * om := mul_le_mul_of_nonneg_left hmean_o hs_nn
  linarith

/-- Normalized differential curve bound `2bv - v^2 + b + d(4bv - 2b - 2v^2) + v(n - d)/(t - d)`. -/
def curveBound (b v d t n : ℚ) : ℚ :=
  2 * b * v - v ^ 2 + b + d * (4 * b * v - 2 * b - 2 * v ^ 2) + v * (n - d) / (t - d)

/-- Exact endpoints, residual product/linear budgets, and Bezout checks for all four rows in
`low-rate-named-adaptive-cofactors.md`. -/
theorem curve_bound_budget_checks :
    let n : ℕ := 2 ^ 30
    -- Row 1: first prime, 1/8, s = 343/1000, budget n
    let d8 : ℕ := n / 8 - 1
    let t1 : ℕ := 368293446
    let L1 : ℕ := n / 40
    let b1 : ℕ := (8 * t1 - 1) / (d8 - 1)
    -- Row 2: second prime, 1/8, s = 17/50, budget 2n
    let t2 : ℕ := 365072221
    let L2 : ℕ := n / 16
    let b2 : ℕ := (9 * t2 - 1) / (d8 - 1)
    -- Row 3: first prime, 1/16, s = 19/80, budget n
    let d16 : ℕ := n / 16 - 1
    let t3 : ℕ := 255013684
    let L3 : ℕ := n / 13
    let b3 : ℕ := (8 * t3 - 1) / (d16 - 1)
    -- Row 4: second prime, 1/16, s = 237/1000, budget 2n
    let t4 : ℕ := 254476813
    let L4 : ℕ := n / 9
    let b4 : ℕ := (8 * t4 - 1) / (d16 - 1)
    -- Endpoints & ceiling checks
    (343 : ℚ) / 1000 * n ≤ t1 ∧ (t1 : ℚ) < 343 / 1000 * n + 1 ∧ n - t1 = 705448378 ∧
    (17 : ℚ) / 50 * n ≤ t2 ∧ (t2 : ℚ) < 17 / 50 * n + 1 ∧ n - t2 = 708669603 ∧
    (19 : ℚ) / 80 * n ≤ t3 ∧ (t3 : ℚ) < 19 / 80 * n + 1 ∧ n - t3 = 818728140 ∧
    (237 : ℚ) / 1000 * n ≤ t4 ∧ (t4 : ℚ) < 237 / 1000 * n + 1 ∧ n - t4 = 819265011 ∧
    -- Row 1 residual budgets
    b1 = 21 ∧ curveBound 2 2 d8 t1 n + L1 + b1 ≤ n ∧ 3 * L1 + b1 ≤ n ∧
    b1 * ((3000 * t1 - 1) / (d8 - 1)) < L1 ∧
    5 + 7 * d8 + 2 * L1 + b1 ≤ n ∧ (n - d8 : ℚ) / (t1 - d8) + 2 * L1 + b1 ≤ n ∧
    -- Row 2 residual budgets
    4 * L2 + b2 ≤ 2 * n ∧ curveBound 3 2 d8 t2 n + 2 * L2 + b2 ≤ 2 * n ∧
    b2 * ((3000 * t2 - 1) / (d8 - 1)) < L2 ∧
    6 + 10 * d8 + 3 * L2 + b2 ≤ 2 * n ∧ (n - d8 : ℚ) / (t2 - d8) + 3 * L2 + b2 ≤ 2 * n ∧
    -- Row 3 residual budgets
    4 * L3 + b3 ≤ n ∧ curveBound 3 2 d16 t3 n + 2 * L3 + b3 ≤ n ∧
    curveBound 3 3 d16 t3 n + L3 + b3 ≤ n ∧
    b3 * ((3000 * t3 - 1) / (d16 - 1)) < L3 ∧
    7 + 12 * d16 + 3 * L3 + b3 ≤ n ∧ (n - d16 : ℚ) / (t3 - d16) + 3 * L3 + b3 ≤ n ∧
    -- Row 4 residual budgets
    4 * L4 + b4 ≤ 2 * n ∧ curveBound 6 2 d16 t4 n + 2 * L4 + b4 ≤ 2 * n ∧
    curveBound 4 3 d16 t4 n + L4 + b4 ≤ 2 * n ∧
    b4 * ((3000 * t4 - 1) / (d16 - 1)) < L4 ∧
    7 + 12 * d16 + 3 * L4 + b4 ≤ 2 * n ∧ (n - d16 : ℚ) / (t4 - d16) + 3 * L4 + b4 ≤ 2 * n := by
  norm_num [curveBound]

/-- Interpolation rank function matching `probe_sixteenth_list_adaptive_quotient.py`. -/
def interpRank (order cap : ℕ) : ℕ :=
  if order = 0 then 0 else
  let a := min (order / 2) cap
  let savings :=
    a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) / 2 +
      a * (a - 1) * (2 * a - 1) / 3
  (cap + 1) * order * (order + 1) / 2 - savings

/-- Exact slot count for derivative cap `cap ≤ 3` at order `8` (`t = 368,293,446`). -/
def slotsSmall (w cap d : ℕ) : ℕ :=
  ∑ p ∈ range (cap + 1),
    if w ≤ (d - 1) * p then 0 else
      let room := w - (d - 1) * p
      let h := (room + d - 1) / d
      h * room - d * h * (h - 1) / 2

/-- First-prime eighth-rate primary surplus, Bezout, and cofactor rank/split-fiber certificate. -/
theorem first_eighth_primary_and_cofactor_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let s : ℚ := 343 / 1000
    let t : ℕ := 368293446
    let L : ℕ := n / 40
    let J : ℚ := 53 / 1000
    let M : ℕ := n - 1000
    let R : ℚ := (d : ℚ) / n
    let mu : ℚ := 176776695297 / 500000000000
    let eta : ℚ := R - s ^ 2 + (1 + J) / M
    let q2 : ℚ := 19738363727 / 1000000000000
    let dim : ℕ := 1058494473
    let nullity : ℕ := 15246351
    let m : ℕ := 70
    slotsSmall (8 * t) 3 d - n * interpRank 8 3 = 8591214 ∧
    (12000 * t - 1) / d + 5 * 6000 < L ∧
    (20000 * t - 1) / d + 6 * 20000 < L ∧
    R + 1 / (M : ℚ) ≤ mu ^ 2 ∧
    J * eta ≤ q2 ^ 2 ∧
    (n : ℚ) * (1 - (1 - mu) ^ 5 + 10 / M + 5 * q2) + 6 < (dim + 1 : ℚ) ∧
    M - dim = nullity ∧
    (M - 1) / (nullity - 1) = m ∧
    2 * m + 5 + 12 * m * 6 = 5185 ∧
    5185 < nullity + 1 ∧
    6 * d * M ^ 2 < 2 ^ 157 ∧
    (n : ℚ) / M + ((M - 1 : ℚ) / (M - 2)) * d < t := by
  have hs : slotsSmall (8 * 368293446) 3 (2 ^ 30 / 8 - 1) =
      8591214 + 2 ^ 30 * interpRank 8 3 := by decide
  dsimp only
  rw [hs]
  norm_num

end ProximityGap.LowRateNamedAdaptiveCofactors
