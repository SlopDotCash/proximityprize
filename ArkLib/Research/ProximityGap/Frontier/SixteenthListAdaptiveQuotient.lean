/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Site-dependent multiplicities in the second jet interpolation
(`sixteenth-list-adaptive-quotient.md`)

Standalone Mathlib-only formalization of the adaptive multiplicity averaging bounds,
floor-interval quadratic reduction, expected local-cost ceiling, and exact parameter checks from
`docs/research/proximity-gap/sixteenth-list-adaptive-quotient.md`
(`scripts/probes/probe_sixteenth_list_adaptive_quotient.py`):

1. **`adaptive_agreement_mean_and_eligible`:** for `q_x = floor(r + lam (p_x - s))`, proves
   the mean weighted agreement count is at least `(r - 1) t` (using
   `sum p_x (p_x - s) = sum (p_x - s)^2 >= 0`), and given individual cap `<= r t + lam n V0`,
   at least `M t / (2 t + lam n V0)` words achieve weighted agreement `>= (r - 2) t`.
2. **`adaptive_floor_reduction`:** for `lam > 0`, `a = floor(r + lam (p - s)) - r`, proves
   `a / lam <= p - s` and `(min |a| |a + 1|)^2 / lam^2 <= (p - s)^2` for every real `p`.
3. **`adaptive_expectation_upper_bound`:** averages the two quadratic upper bounds on
   `B(q_x)` and `J(q_x)` over `n` sites to yield the exact local-cost bound
   `B_r + r/2 + b2 r^2 V0 + L (s + (Dg - d + 1)/n) + (r/2 + j2 r^2 V0) (Dg/d + v)`.
4. **`sixteenth_adaptive_params`:** exact checks at `n = 2^30`, `d = n/16 - 1`,
   `t = n/4 - 5,100,000`, closed radius `n - t = 810,406,368`, `b = 27`, `M0 = n - 1000`,
   `2 * 1,073,741,805 + b < 2n + 1`, and both `(v, h, lam)` rows `(1, 4400, 16694)` and
   `(2, 1400, 17537)` (positive `first`, eligible-word lower bound strictly exceeding the
   product of total degrees `b * floor((w - 1)/d) + h * b` and `b * (floor((w - 1)/d) + h)`).

This file does NOT formalize scalarization, the local rank/source tables, the finite per-integer
verification of `B(q)` and `J(q)`, the Bezout resultant argument, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthListAdaptiveQuotient

open Finset

/-! ### 1. Mean weighted agreement and eligible-word lower bound -/

theorem adaptive_agreement_mean_and_eligible {α ι : Type*} [DecidableEq α]
    (X : Finset α) (G : Finset ι) (S : ι → Finset α)
    (p : α → ℝ) (q : α → ℝ) (r t lam s V0 : ℝ)
    (hG : 0 < G.card) (ht : 0 < t) (hlam : 0 ≤ lam) (hV0 : 0 ≤ V0)
    (hSX : ∀ i ∈ G, S i ⊆ X)
    (hcard : ∀ i ∈ G, ((S i).card : ℝ) = t)
    (hcount : ∀ x ∈ X, (∑ i ∈ G, if x ∈ S i then (1 : ℝ) else 0) = (G.card : ℝ) * p x)
    (hp_sum : ∑ x ∈ X, p x = (X.card : ℝ) * s)
    (hq_lo : ∀ x ∈ X, r - 1 + lam * (p x - s) ≤ q x)
    (hcap : ∀ i ∈ G, ∑ x ∈ S i, q x ≤ r * t + lam * (X.card : ℝ) * V0) :
    (G.card : ℝ) * ((r - 1) * t) ≤ ∑ i ∈ G, ∑ x ∈ S i, q x ∧
    (G.card : ℝ) * t / (2 * t + lam * (X.card : ℝ) * V0) ≤
      ((G.filter (fun i => (r - 2) * t ≤ ∑ x ∈ S i, q x)).card : ℝ) := by
  classical
  set a : ι → ℝ := fun i => ∑ x ∈ S i, q x
  set M : ℝ := (G.card : ℝ)
  set n : ℝ := (X.card : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hG
  have hsum_swap : ∑ i ∈ G, a i = M * ∑ x ∈ X, p x * q x := by
    have h1 : ∀ i ∈ G, a i = ∑ x ∈ X, (if x ∈ S i then (1 : ℝ) else 0) * q x := by
      intro i hi
      dsimp only [a]
      have hite : ∀ x ∈ X, (if x ∈ S i then (1 : ℝ) else 0) * q x =
          if x ∈ S i then q x else 0 := fun x _ => by split_ifs <;> simp
      rw [sum_congr rfl hite, ← sum_filter]
      have hf : X.filter (fun x => x ∈ S i) = S i := by
        ext x; simp only [mem_filter, and_iff_right_iff_imp]; intro hx; exact hSX i hi hx
      rw [hf]
    rw [sum_congr rfl h1, sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_mul, hcount x hx]; ring
  have hvar_nn : 0 ≤ ∑ x ∈ X, p x * (p x - s) := by
    have heq : ∑ x ∈ X, p x * (p x - s) = ∑ x ∈ X, (p x - s) ^ 2 := by
      have hsub : ∑ x ∈ X, (p x - s) = 0 := by
        rw [sum_sub_distrib, hp_sum, sum_const, nsmul_eq_mul]; ring
      have hexp : ∀ x ∈ X, (p x - s) ^ 2 = p x * (p x - s) - s * (p x - s) := fun _ _ => by ring
      rw [sum_congr rfl hexp, sum_sub_distrib, ← mul_sum, hsub, mul_zero, sub_zero]
    rw [heq]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hp_nn : ∀ x ∈ X, 0 ≤ p x := by
    intro x hx
    have h1 : 0 ≤ ∑ i ∈ G, if x ∈ S i then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rw [hcount x hx] at h1
    exact nonneg_of_mul_nonneg_right h1 hM_pos
  have hp_tot : ∑ x ∈ X, p x = t := by
    have h1 : ∑ i ∈ G, ((S i).card : ℝ) = M * ∑ x ∈ X, p x := by
      have h2 : ∀ i ∈ G, ((S i).card : ℝ) = ∑ x ∈ X, if x ∈ S i then (1 : ℝ) else 0 := by
        intro i hi
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext x; simp only [mem_filter]; exact ⟨fun h => ⟨hSX i hi h, h⟩, And.right⟩
      rw [sum_congr rfl h2, sum_comm, mul_sum]
      exact sum_congr rfl fun x hx => hcount x hx
    have hL : ∑ i ∈ G, ((S i).card : ℝ) = M * t := by
      rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul]
    exact mul_left_cancel₀ (ne_of_gt hM_pos) (h1.symm.trans hL)
  have hmean : M * ((r - 1) * t) ≤ ∑ i ∈ G, a i := by
    rw [hsum_swap]
    have hlow : ∑ x ∈ X, p x * (r - 1 + lam * (p x - s)) ≤ ∑ x ∈ X, p x * q x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hq_lo x hx) (hp_nn x hx)
    have hsplit : ∑ x ∈ X, p x * (r - 1 + lam * (p x - s)) =
        (r - 1) * ∑ x ∈ X, p x + lam * ∑ x ∈ X, p x * (p x - s) := by
      have : ∀ x ∈ X, p x * (r - 1 + lam * (p x - s)) =
          (r - 1) * p x + lam * (p x * (p x - s)) := fun _ _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum]
    rw [hsplit, hp_tot] at hlow
    have hlam_var : 0 ≤ lam * ∑ x ∈ X, p x * (p x - s) := mul_nonneg hlam hvar_nn
    nlinarith
  refine ⟨hmean, ?_⟩
  set w : ℝ := (r - 2) * t
  set U : ℝ := r * t + lam * n * V0
  set hi : Finset ι := G.filter (fun i => w ≤ a i)
  set lo : Finset ι := G.filter (fun i => ¬ w ≤ a i)
  have hpart : ∑ i ∈ hi, a i + ∑ i ∈ lo, a i = ∑ i ∈ G, a i :=
    sum_filter_add_sum_filter_not G (fun i => w ≤ a i) a
  have hcard_p : (hi.card : ℝ) + (lo.card : ℝ) = M := by
    have : hi.card + lo.card = G.card := by
      simpa [hi, lo] using card_filter_add_card_filter_not (s := G) (p := fun i => w ≤ a i)
    dsimp only [M]; exact_mod_cast this
  have hhi_le : ∑ i ∈ hi, a i ≤ (hi.card : ℝ) * U := by
    calc ∑ i ∈ hi, a i ≤ ∑ _i ∈ hi, U := sum_le_sum fun i hi' => hcap i (mem_filter.mp hi').1
      _ = (hi.card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
  have hlo_le : ∑ i ∈ lo, a i ≤ (lo.card : ℝ) * w := by
    calc ∑ i ∈ lo, a i ≤ ∑ _i ∈ lo, w := sum_le_sum fun i hi' => le_of_not_ge (mem_filter.mp hi').2
      _ = (lo.card : ℝ) * w := by rw [sum_const, nsmul_eq_mul]
  have hdenom_pos : 0 < 2 * t + lam * n * V0 := by
    have : 0 ≤ lam * n * V0 := mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) hV0
    linarith
  have hUw : U - w = 2 * t + lam * n * V0 := by dsimp only [U, w]; ring
  have hmul : M * t ≤ (hi.card : ℝ) * (2 * t + lam * n * V0) := by
    have h1 : M * ((r - 1) * t) ≤ (hi.card : ℝ) * U + (M - (hi.card : ℝ)) * w := by
      have hlo' : (lo.card : ℝ) = M - (hi.card : ℝ) := by linarith
      rw [hlo'] at hlo_le; linarith
    have h2 : M * ((r - 1) * t - w) = M * t := by dsimp only [w]; ring
    linarith
  exact (div_le_iff₀ hdenom_pos).mpr hmul

/-! ### 2. Floor-interval quadratic reduction -/

theorem adaptive_floor_reduction (r : ℤ) (lam p s : ℝ) (hlam : 0 < lam) :
    let a : ℤ := ⌊(r : ℝ) + lam * (p - s)⌋ - r
    (a : ℝ) / lam ≤ p - s ∧
    (min |(a : ℝ)| |(a : ℝ) + 1|) ^ 2 / lam ^ 2 ≤ (p - s) ^ 2 := by
  dsimp only
  set x : ℝ := lam * (p - s)
  set a : ℤ := ⌊(r : ℝ) + x⌋ - r
  have hlo : (a : ℝ) ≤ x := by
    have h := Int.floor_le ((r : ℝ) + x); dsimp only [a]; push_cast; linarith
  have hhi : x < (a : ℝ) + 1 := by
    have h := Int.lt_floor_add_one ((r : ℝ) + x); dsimp only [a]; push_cast; linarith
  constructor
  · exact (div_le_iff₀ hlam).mpr (by dsimp only [x] at hlo; linarith)
  · have hmin_le : min |(a : ℝ)| |(a : ℝ) + 1| ≤ |x| := by
      by_cases ha0 : (0 : ℤ) ≤ a
      · have ha0' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
        calc min |(a : ℝ)| |(a : ℝ) + 1| ≤ |(a : ℝ)| := min_le_left _ _
          _ = (a : ℝ) := abs_of_nonneg ha0'
          _ ≤ x := hlo
          _ ≤ |x| := le_abs_self x
      · have ha1 : a + 1 ≤ 0 := by omega
        have ha1' : (a : ℝ) + 1 ≤ 0 := by exact_mod_cast ha1
        calc min |(a : ℝ)| |(a : ℝ) + 1| ≤ |(a : ℝ) + 1| := min_le_right _ _
            _ = -((a : ℝ) + 1) := abs_of_nonpos ha1'
            _ ≤ -x := by linarith
            _ ≤ |x| := neg_le_abs x
    have hsq : (min |(a : ℝ)| |(a : ℝ) + 1|) ^ 2 ≤ x ^ 2 := by
      have hnn : 0 ≤ min |(a : ℝ)| |(a : ℝ) + 1| := le_min (abs_nonneg _) (abs_nonneg _)
      calc (min |(a : ℝ)| |(a : ℝ) + 1|) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ hnn hmin_le 2
        _ = x ^ 2 := sq_abs x
    exact (div_le_iff₀ (sq_pos_of_pos hlam)).mpr (by dsimp only [x] at hsq; linarith)

/-! ### 3. Averaged local-cost upper bound -/

theorem adaptive_expectation_upper_bound {α : Type*}
    (X : Finset α) (p o B J : α → ℝ)
    (r Br b1 lam s V0 b2 L j2 Dg d v : ℝ)
    (hn : 0 < X.card) (hr : 0 ≤ r) (hb2 : 0 ≤ b2) (hj2 : 0 ≤ j2) (hL : 0 ≤ L)
    (hDg_nn : 0 ≤ Dg / d + v)
    (ho_nn : ∀ x ∈ X, 0 ≤ o x) (ho_hi : ∀ x ∈ X, o x ≤ Dg / d + v)
    (hp_sum : ∑ x ∈ X, p x = (X.card : ℝ) * s)
    (hvar : ∑ x ∈ X, (p x - s) ^ 2 ≤ (X.card : ℝ) * V0)
    (hpo : ∑ x ∈ X, p x * o x ≤ (X.card : ℝ) * (s + (Dg - d + 1) / (X.card : ℝ)))
    (hB : ∀ x ∈ X, B x ≤ Br + b1 * lam * (p x - s) + r / 2 + b2 * r ^ 2 * (p x - s) ^ 2)
    (hJ : ∀ x ∈ X, J x ≤ L * p x + r / 2 + j2 * r ^ 2 * (p x - s) ^ 2) :
    (∑ x ∈ X, (B x + J x * o x)) / (X.card : ℝ) ≤
      Br + r / 2 + b2 * r ^ 2 * V0 +
      L * (s + (Dg - d + 1) / (X.card : ℝ)) +
      (r / 2 + j2 * r ^ 2 * V0) * (Dg / d + v) := by
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hn
  have hdev0 : ∑ x ∈ X, (p x - s) = 0 := by
    rw [sum_sub_distrib, hp_sum, sum_const, nsmul_eq_mul]; ring
  have hBsum : ∑ x ∈ X, B x ≤ (X.card : ℝ) * (Br + r / 2 + b2 * r ^ 2 * V0) := by
    calc ∑ x ∈ X, B x
      ≤ ∑ x ∈ X, (Br + b1 * lam * (p x - s) + r / 2 + b2 * r ^ 2 * (p x - s) ^ 2) :=
          sum_le_sum hB
      _ = (X.card : ℝ) * (Br + r / 2) + b1 * lam * ∑ x ∈ X, (p x - s) +
            b2 * r ^ 2 * ∑ x ∈ X, (p x - s) ^ 2 := by
            simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ (X.card : ℝ) * (Br + r / 2 + b2 * r ^ 2 * V0) := by
            rw [hdev0]; nlinarith [mul_nonneg hb2 (sq_nonneg r)]
  have hJsum : ∑ x ∈ X, J x * o x ≤
      (X.card : ℝ) * (L * (s + (Dg - d + 1) / (X.card : ℝ)) +
        (r / 2 + j2 * r ^ 2 * V0) * (Dg / d + v)) := by
    have hpt : ∀ x ∈ X,
        J x * o x ≤ L * (p x * o x) + (r / 2 + j2 * r ^ 2 * (p x - s) ^ 2) * (Dg / d + v) := by
      intro x hx
      have h1 := mul_le_mul_of_nonneg_right (hJ x hx) (ho_nn x hx)
      have h2 : 0 ≤ r / 2 + j2 * r ^ 2 * (p x - s) ^ 2 := by
        have := mul_nonneg (mul_nonneg hj2 (sq_nonneg r)) (sq_nonneg (p x - s))
        linarith
      have h3 := mul_le_mul_of_nonneg_left (ho_hi x hx) h2
      linarith
    calc ∑ x ∈ X, J x * o x
      ≤ ∑ x ∈ X, (L * (p x * o x) + (r / 2 + j2 * r ^ 2 * (p x - s) ^ 2) * (Dg / d + v)) :=
          sum_le_sum hpt
      _ = L * ∑ x ∈ X, p x * o x +
            ((X.card : ℝ) * (r / 2) + j2 * r ^ 2 * ∑ x ∈ X, (p x - s) ^ 2) * (Dg / d + v) := by
            rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul,
              ← mul_sum]
      _ ≤ (X.card : ℝ) * (L * (s + (Dg - d + 1) / (X.card : ℝ)) +
            (r / 2 + j2 * r ^ 2 * V0) * (Dg / d + v)) := by
            have h1 : L * ∑ x ∈ X, p x * o x ≤
                L * ((X.card : ℝ) * (s + (Dg - d + 1) / (X.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hpo hL
            have h2 : j2 * r ^ 2 * ∑ x ∈ X, (p x - s) ^ 2 ≤
                j2 * r ^ 2 * ((X.card : ℝ) * V0) :=
              mul_le_mul_of_nonneg_left hvar (mul_nonneg hj2 (sq_nonneg r))
            have h3 := mul_le_mul_of_nonneg_right h2 hDg_nn
            linarith
  rw [sum_add_distrib]
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-! ### 4. Exact second-prime sixteenth-rate adaptive parameters -/

theorem sixteenth_adaptive_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 16 - 1
    let t : ℕ := n / 4 - 5100000
    let b : ℕ := (7 * t - 1) / (d - 1)
    let M0 : ℕ := n - 1000
    let s : ℚ := (t : ℚ) / (n : ℚ)
    let V0 : ℚ := (d : ℚ) / (n : ℚ) - s ^ 2 + (s - (d : ℚ) / (n : ℚ)) / (M0 : ℚ)
    let w : ℕ := 4998 * t
    let bez1 : ℕ := b * ((w - 1) / d) + 4400 * b
    let bez2 : ℕ := b * ((w - 1) / d) + 1400 * b
    n - t = 810406368 ∧
    b = 27 ∧
    2 * 1073741805 + b < 2 * n + 1 ∧
    16694 * s < 5000 ∧
    17537 * s < 5000 ∧
    (bez1 : ℚ) < (M0 : ℚ) * (t : ℚ) / (2 * (t : ℚ) + 16694 * (n : ℚ) * V0) ∧
    (bez2 : ℚ) < (M0 : ℚ) * (t : ℚ) / (2 * (t : ℚ) + 17537 * (n : ℚ) * V0) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SixteenthListAdaptiveQuotient
