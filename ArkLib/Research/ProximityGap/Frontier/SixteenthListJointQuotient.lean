/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A common second interpolant for the large components (`sixteenth-list-joint-quotient.md`)

Standalone Mathlib-only formalization of the convex-hull minimum-norm projection inequality,
convex averaging of variance/order/support bounds, common-occupancy eligible-word lower bound,
and exact parameter/table checks from `docs/research/proximity-gap/sixteenth-list-joint-quotient.md`
(`scripts/probes/probe_sixteenth_list_joint_quotient.py`):

1. **`convex_hull_min_norm_proj`:** if `p` satisfies the first-order optimality condition along
   every segment `(1 - theta) p + theta p_j` (`0 <= theta <= 1`) for the normalized squared
   deviation `z = E[(p - s)^2]`, then `z <= E[(p_j - s)(p - s)]` (pure algebra, no calculus).
2. **`convex_variance_and_order_bounds`:** proves Jensen variance preservation `E[(p - s)^2] <= V0`
   together with convex preservation of `E[p o] <= B_o` and `sum_{x in S} p(x) <= B_S`.
3. **`common_occupancy_eligible_bound`:** proves that for every large retained group of size
   `M_j >= M_0 > 0` with average weighted agreement `>= (r - 1) t + lam n z`, individual upper
   bound `<= r t + lam n V0`, and global cutoff `w <= (r - 3) t + lam n z` with `w >= ... - 1`,
   at least `M_0 * (2 t) / (3 t + 1 + lam n V0)` words achieve weighted agreement `>= w`.
4. **`sixteenth_joint_quotient_params`:** verifies `n = 2^30`, `d = n/16 - 1`,
   `t = n/4 - 13,000,000`, closed radius `n - t = 818,306,368`, `b = 30 < 32`,
   `4 * floor(n/25) + b < 2n + 1`, all four `(v, h, lam, low_factor)` rows' exact eligible-word
   floors `(198975, 198075, 198052, 198029)` and mixed Bezout bounds
   `(155651, 93818, 114477, 135136)`, positive `first = floor(r - lam s)`, and the normalized
   differential-curve budget checks for `v in {1, 2, 3}`.

This file does NOT formalize scalarization, the 32-bin secondary quotient source/rank tables,
the finite local multiplicity checks for `base`/`inc`, the normalized differential-curve theorem,
or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthListJointQuotient

open Finset

/-! ### 1. Minimum-norm projection directional inequality -/

theorem convex_hull_min_norm_proj {α : Type*} (X : Finset α)
    (p pj : α → ℝ) (s : ℝ) (hn : 0 < X.card)
    (hmin : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (∑ x ∈ X, (p x - s) ^ 2) / (X.card : ℝ) ≤
      (∑ x ∈ X, (((1 - θ) * p x + θ * pj x) - s) ^ 2) / (X.card : ℝ)) :
    (∑ x ∈ X, (p x - s) ^ 2) / (X.card : ℝ) ≤
    (∑ x ∈ X, (pj x - s) * (p x - s)) / (X.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hn
  set A : ℝ := ∑ x ∈ X, (pj x - s) * (p x - s) - ∑ x ∈ X, (p x - s) ^ 2
  set B : ℝ := ∑ x ∈ X, (pj x - p x) ^ 2
  have hB_nn : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∀ θ : ℝ,
      ∑ x ∈ X, (((1 - θ) * p x + θ * pj x) - s) ^ 2 - ∑ x ∈ X, (p x - s) ^ 2 =
      2 * θ * A + θ ^ 2 * B := by
    intro θ
    have hterm : ∀ x ∈ X,
        (((1 - θ) * p x + θ * pj x) - s) ^ 2 - (p x - s) ^ 2 =
        2 * θ * ((pj x - s) * (p x - s) - (p x - s) ^ 2) + θ ^ 2 * (pj x - p x) ^ 2 := by
      intro x _; ring
    rw [← sum_sub_distrib, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_sub_distrib]
  have hpos : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ 2 * θ * A + θ ^ 2 * B := by
    intro θ h0 h1
    have h := (div_le_div_iff_of_pos_right hn_pos).mp (hmin θ h0 h1)
    linarith [hexp θ]
  have hA_nn : 0 ≤ A := by
    by_contra hneg
    push Not at hneg
    set θ : ℝ := min 1 (-A / (B + 1))
    have hB1 : 0 < B + 1 := by linarith
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) hB1)
    have hθ_le1 : θ ≤ 1 := min_le_left _ _
    have hθ_le : θ ≤ -A / (B + 1) := min_le_right _ _
    have hθB : θ * B < -A := by
      have h1 : θ * (B + 1) ≤ -A := (le_div_iff₀ hB1).mp hθ_le
      nlinarith
    have hbad := hpos θ hθ_pos.le hθ_le1
    nlinarith
  exact (div_le_div_iff_of_pos_right hn_pos).mpr (by linarith)

/-! ### 2. Convex preservation of variance, weighted order, and support sums -/

private lemma sq_weighted_sum_le {ι : Type*} (J : Finset ι) (w f : ι → ℝ)
    (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1) :
    (∑ j ∈ J, w j * f j) ^ 2 ≤ ∑ j ∈ J, w j * f j ^ 2 := by
  have hnn : 0 ≤ ∑ j ∈ J, w j * (f j - ∑ k ∈ J, w k * f k) ^ 2 :=
    sum_nonneg fun j hj => mul_nonneg (hw_nn j hj) (sq_nonneg _)
  set m : ℝ := ∑ k ∈ J, w k * f k
  have hid : ∑ j ∈ J, w j * (f j - m) ^ 2 = ∑ j ∈ J, w j * f j ^ 2 - m ^ 2 := by
    have hterm : ∀ j ∈ J, w j * (f j - m) ^ 2 =
        w j * f j ^ 2 - 2 * m * (w j * f j) + m ^ 2 * w j := fun j _ => by ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hw_sum]
    change ∑ j ∈ J, w j * f j ^ 2 - 2 * m * m + m ^ 2 * 1 = ∑ j ∈ J, w j * f j ^ 2 - m ^ 2
    ring
  linarith

theorem convex_variance_and_order_bounds {α ι : Type*}
    (X S : Finset α) (J : Finset ι) (w : ι → ℝ) (pj : ι → α → ℝ) (o : α → ℝ)
    (s V0 Bo BS : ℝ)
    (hn : 0 < X.card) (hw_nn : ∀ j ∈ J, 0 ≤ w j) (hw_sum : ∑ j ∈ J, w j = 1)
    (hvar : ∀ j ∈ J, (∑ x ∈ X, (pj j x - s) ^ 2) / (X.card : ℝ) ≤ V0)
    (hord : ∀ j ∈ J, (∑ x ∈ X, pj j x * o x) / (X.card : ℝ) ≤ Bo)
    (hsup : ∀ j ∈ J, ∑ x ∈ S, pj j x ≤ BS) :
    let p : α → ℝ := fun x => ∑ j ∈ J, w j * pj j x
    (∑ x ∈ X, (p x - s) ^ 2) / (X.card : ℝ) ≤ V0 ∧
    (∑ x ∈ X, p x * o x) / (X.card : ℝ) ≤ Bo ∧
    ∑ x ∈ S, p x ≤ BS := by
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_, ?_⟩
  · have hpt : ∀ x ∈ X,
        ((∑ j ∈ J, w j * pj j x) - s) ^ 2 ≤ ∑ j ∈ J, w j * (pj j x - s) ^ 2 := by
      intro x _
      have hshift : (∑ j ∈ J, w j * pj j x) - s = ∑ j ∈ J, w j * (pj j x - s) := by
        have h1 : ∑ j ∈ J, w j * (pj j x - s) =
            ∑ j ∈ J, w j * pj j x - s * ∑ j ∈ J, w j := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
        rw [h1, hw_sum, mul_one]
      rw [hshift]
      exact sq_weighted_sum_le J w (fun j => pj j x - s) hw_nn hw_sum
    have hsum :
        ∑ x ∈ X, ((∑ j ∈ J, w j * pj j x) - s) ^ 2 ≤ (X.card : ℝ) * V0 := by
      calc
        ∑ x ∈ X, ((∑ j ∈ J, w j * pj j x) - s) ^ 2
          ≤ ∑ x ∈ X, ∑ j ∈ J, w j * (pj j x - s) ^ 2 := sum_le_sum hpt
        _ = ∑ j ∈ J, w j * ∑ x ∈ X, (pj j x - s) ^ 2 := by
            rw [sum_comm]
            exact sum_congr rfl fun j _ => by rw [← mul_sum]
        _ ≤ ∑ j ∈ J, w j * ((X.card : ℝ) * V0) := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw_nn j hj)
            exact (div_le_iff₀ hn_pos).mp (hvar j hj) |> fun h => by linarith
        _ = (X.card : ℝ) * V0 := by rw [← sum_mul, hw_sum, one_mul]
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  · have hsum : ∑ x ∈ X, (∑ j ∈ J, w j * pj j x) * o x ≤ (X.card : ℝ) * Bo := by
      calc
        ∑ x ∈ X, (∑ j ∈ J, w j * pj j x) * o x
          = ∑ x ∈ X, ∑ j ∈ J, w j * (pj j x * o x) := by
              refine sum_congr rfl fun x _ => ?_
              rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
        _ = ∑ j ∈ J, w j * ∑ x ∈ X, pj j x * o x := by
            rw [sum_comm]
            exact sum_congr rfl fun j _ => by rw [← mul_sum]
        _ ≤ ∑ j ∈ J, w j * ((X.card : ℝ) * Bo) := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw_nn j hj)
            exact (div_le_iff₀ hn_pos).mp (hord j hj) |> fun h => by linarith
        _ = (X.card : ℝ) * Bo := by rw [← sum_mul, hw_sum, one_mul]
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  · calc
      ∑ x ∈ S, ∑ j ∈ J, w j * pj j x
        = ∑ j ∈ J, w j * ∑ x ∈ S, pj j x := by
            rw [sum_comm]
            exact sum_congr rfl fun j _ => by rw [← mul_sum]
      _ ≤ ∑ j ∈ J, w j * BS := sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hsup j hj) (hw_nn j hj)
      _ = BS := by rw [← sum_mul, hw_sum, one_mul]

/-! ### 3. Common-occupancy eligible-word lower bound -/

theorem common_occupancy_eligible_bound {ι : Type*}
    (G : Finset ι) (a : ι → ℝ) (M0 r t lam n z V0 w : ℝ)
    (hM0 : 0 < M0) (hMj : M0 ≤ (G.card : ℝ)) (ht : 0 ≤ t) (hlam : 0 ≤ lam) (hn : 0 ≤ n)
    (hz0 : 0 ≤ z) (hzV : z ≤ V0)
    (hw_hi : w ≤ (r - 3) * t + lam * n * z)
    (hw_lo : (r - 3) * t + lam * n * z - 1 ≤ w)
    (hmean : (G.card : ℝ) * ((r - 1) * t + lam * n * z) ≤ ∑ i ∈ G, a i)
    (hcap : ∀ i ∈ G, a i ≤ r * t + lam * n * V0) :
    let E := (G.filter (fun i => w ≤ a i)).card
    M0 * (2 * t) / (3 * t + 1 + lam * n * V0) ≤ (E : ℝ) := by
  classical
  dsimp only
  set U : ℝ := r * t + lam * n * V0
  set hi : Finset ι := G.filter (fun i => w ≤ a i)
  set lo : Finset ι := G.filter (fun i => ¬ w ≤ a i)
  have hpart : ∑ i ∈ hi, a i + ∑ i ∈ lo, a i = ∑ i ∈ G, a i :=
    sum_filter_add_sum_filter_not G (fun i => w ≤ a i) a
  have hcard : (hi.card : ℝ) + (lo.card : ℝ) = (G.card : ℝ) := by
    have : hi.card + lo.card = G.card := by
      simpa [hi, lo] using card_filter_add_card_filter_not (s := G) (p := fun i => w ≤ a i)
    exact_mod_cast this
  have hhi_le : ∑ i ∈ hi, a i ≤ (hi.card : ℝ) * U := by
    calc
      ∑ i ∈ hi, a i ≤ ∑ _i ∈ hi, U := sum_le_sum fun i hi' => hcap i (mem_filter.mp hi').1
      _ = (hi.card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
  have hlo_le : ∑ i ∈ lo, a i ≤ (lo.card : ℝ) * w := by
    calc
      ∑ i ∈ lo, a i ≤ ∑ _i ∈ lo, w := sum_le_sum fun i hi' => le_of_not_ge (mem_filter.mp hi').2
      _ = (lo.card : ℝ) * w := by rw [sum_const, nsmul_eq_mul]
  have hdenom_pos : 0 < 3 * t + 1 + lam * n * V0 := by
    have hV0_nn : 0 ≤ V0 := le_trans hz0 hzV
    have : 0 ≤ lam * n * V0 := mul_nonneg (mul_nonneg hlam hn) hV0_nn
    linarith
  have hUw : U - w ≤ 3 * t + 1 + lam * n * V0 := by
    have : 0 ≤ lam * n * z := mul_nonneg (mul_nonneg hlam hn) hz0
    dsimp only [U]; linarith
  have hgap : 2 * t ≤ (r - 1) * t + lam * n * z - w := by linarith
  have hmul : (G.card : ℝ) * (2 * t) ≤ (hi.card : ℝ) * (U - w) := by
    have h1 : (G.card : ℝ) * ((r - 1) * t + lam * n * z) ≤
        (hi.card : ℝ) * U + (lo.card : ℝ) * w := by linarith
    have h2 : (lo.card : ℝ) = (G.card : ℝ) - (hi.card : ℝ) := by linarith
    rw [h2] at h1
    have h3 : (G.card : ℝ) * (((r - 1) * t + lam * n * z) - w) ≤ (hi.card : ℝ) * (U - w) := by
      linarith
    have hG_nn : 0 ≤ (G.card : ℝ) := le_trans hM0.le hMj
    exact le_trans (mul_le_mul_of_nonneg_left hgap hG_nn) h3
  have hfin : M0 * (2 * t) ≤ (hi.card : ℝ) * (3 * t + 1 + lam * n * V0) := by
    have hL : M0 * (2 * t) ≤ (G.card : ℝ) * (2 * t) := mul_le_mul_of_nonneg_right hMj (by linarith)
    have hR : (hi.card : ℝ) * (U - w) ≤ (hi.card : ℝ) * (3 * t + 1 + lam * n * V0) :=
      mul_le_mul_of_nonneg_left hUw (Nat.cast_nonneg _)
    linarith
  exact (div_le_iff₀ hdenom_pos).mpr hfin

/-! ### 4. Exact second-prime sixteenth-rate parameter and table checks -/

private def rowOk (v h lam lowF eligFloor maxW bezout : ℕ) : Bool :=
  let n : ℚ := (2 ^ 30 : ℚ)
  let d : ℚ := n / 16 - 1
  let t : ℚ := n / 4 - 13000000
  let s : ℚ := t / n
  let b : ℕ := (8 * (2 ^ 28 - 13000000) - 1) / (2 ^ 26 - 2)
  let stock : ℕ := 2 ^ 30 / 25
  let m0 : ℚ := (stock - b ^ 2 : ℕ)
  let vmax : ℚ := d / n - s ^ 2 + (s - d / n) / m0
  let r : ℚ := 5000
  let elig : ℚ := m0 * (2 * t) / (3 * t + 1 + (lam : ℚ) * n * vmax)
  let wVal : ℚ := (r - 3) * t + (lam : ℚ) * n * vmax
  let mixedB : ℕ := v * ((maxW - 1) / (2 ^ 26 - 1)) + h * b
  let normBudget : Bool :=
    if lowF > v then
      let B : ℚ := (lowF - 1 : ℕ)
      let normC : ℚ := 2 * B * v - v ^ 2 + B + d * (4 * B * v - 2 * B - 2 * v ^ 2) +
        (v : ℚ) * (n - d) / (t - d)
      decide (normC + 4 * (stock : ℚ) + (b : ℚ) < 2 * n + 1)
    else true
  decide ((eligFloor : ℚ) ≤ elig ∧ elig < (eligFloor : ℚ) + 1 ∧
    (maxW : ℚ) ≤ wVal ∧ wVal < (maxW : ℚ) + 1 ∧
    mixedB = bezout ∧ bezout < eligFloor ∧ (lam : ℚ) * s < r) && normBudget

theorem sixteenth_joint_quotient_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 16 - 1
    let t : ℕ := n / 4 - 13000000
    let b : ℕ := (8 * t - 1) / (d - 1)
    let stock : ℕ := n / 25
    n - t = 818306368 ∧
    b = 30 ∧
    b < 32 ∧
    4 * stock + b < 2 * n + 1 ∧
    rowOk 1 4500 17265 16 198975 1385916133034 155651 = true ∧
    rowOk 2 1750 17344 7 198075 1386417199213 93818 = true ∧
    rowOk 3 1750 17346 5 198052 1386429884433 114477 = true ∧
    rowOk 4 1750 17348 4 198029 1386442569653 135136 = true := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    (unfold rowOk; norm_num)

end ArkLib.Research.ProximityGap.Frontier.SixteenthListJointQuotient
