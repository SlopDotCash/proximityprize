/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Quarter-rate list safety from logarithmic differential forms (`quarter-list-darboux-cofactors.md`)

Standalone Mathlib-only formalization of the quadratic moment/variance inequalities, collision
tangent inequalities, four-anchor without-replacement gap, Riemann-Hurwitz split-fiber cap, and
exact rational certificate in `docs/research/proximity-gap/quarter-list-darboux-cofactors.md`:

1. **`darboux_quad_moment_ineq` & `darboux_quad_variance_bound`:** for `0 ≤ o ≤ q + 2` and
   `2 ≤ c ≤ q`, `(o - 2)^2 ≤ (c - 2)(o - 2) + q (o - c)_+ + 2c · 1_{o ≤ 1}`, yielding
   `(c - 2)^2 + q (q - c) + 8 c α ≤ (q - 1)^2` whenever `α ≤ 1/16` (and `4 ≤ q`).
2. **`darboux_collision_tangents`:** for all `o : ℕ`, the two tangents `4o - 7` and `6o - 13`
   lie below `max(0, o^2 - o - 1)` with `1 - (slope · o - intercept) ≥ o + 1` for `o ≤ 1`, and
   `o^2 - (o^2 - o - 1) = o + 1` for `o ≥ 2`.
3. **`darboux_falling_pow_four_gap`:** exact without-replacement gap
   `(1 - k/M)^4 - (M - k)_4 / M_4 ≤ 6 / M` for `4 ≤ M`, `k ≤ M`.
4. **`darboux_riemann_hurwitz_split_cap`:** from `(l - b - 3) H_b ≤ 2(2g - 2 + 2 H_b) + |S_b|`,
   `2g - 2 ≤ 2(b + 2) u H_b`, and `|S_b| ≤ 2(b + 2) u H_b` (`H_b ≥ 1`), deduce
   `l ≤ b + 7 + 6(b + 2) u`.
5. **`quarter_darboux_params`:** exact rational checks for `n = 2^30`, `R = 1/4`,
   `s = 4977/10000`, `STOCK = 250,000`, `M = n - 250,100`, `J = 1/10`, cofactor rank
   `≤ 1,071,694,440`, nullity `1,797,284 > 800,000`, primitive first-integral degree `m = 597`,
   `branches = 1192`, split-fiber cap `37,019 < nullity + 1`, Riccati agreement count, stock
   deduction, `6 (n / 4) M^2 < 2^157`, and safe error count `539,340,518`.

Note: Standalone inequalities and parameter checks only. They do not formalize scalarization,
the order-6000/50000 quotient boards, the logarithmic differential-form construction, the
Romagny-Wewers tame-cover good-reduction theorem, the Riccati bound itself, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterListDarbouxCofactors

open Finset
open scoped BigOperators

/-- Pointwise quadratic moment bound on `0 ≤ o ≤ q + 2` for `2 ≤ c ≤ q`. -/
theorem darboux_quad_moment_ineq (o c q : ℤ)
    (ho0 : 0 ≤ o) (hoq : o ≤ q + 2) (hc2 : 2 ≤ c) (_hcq : c ≤ q) :
    (o - 2) ^ 2 ≤ (c - 2) * (o - 2) + q * max 0 (o - c) + 2 * c * (if o ≤ 1 then 1 else 0) := by
  by_cases h1 : o ≤ 1
  · simp only [h1, ↓reduceIte, mul_one]
    have hmax : max (0 : ℤ) (o - c) = 0 := max_eq_left (by omega)
    rw [hmax, mul_zero, add_zero]
    have hcase : o = 0 ∨ o = 1 := by omega
    rcases hcase with rfl | rfl <;> nlinarith
  · simp only [h1, ↓reduceIte, mul_zero, add_zero]
    by_cases h2 : o ≤ c
    · have hmax : max (0 : ℤ) (o - c) = 0 := max_eq_left (by omega)
      rw [hmax, mul_zero, add_zero]
      nlinarith
    · have hmax : max (0 : ℤ) (o - c) = o - c := max_eq_right (by omega)
      rw [hmax]
      nlinarith

/-- Variance envelope bound `(c - 2)^2 + q (q - c) + 8 c α ≤ (q - 1)^2` for `2 ≤ c ≤ q`,
`q ≥ 4`, and `α ≤ 1/16`. -/
theorem darboux_quad_variance_bound (c q α : ℝ)
    (hc2 : 2 ≤ c) (hcq : c ≤ q) (_hq4 : 4 ≤ q) (hα : α ≤ (1 : ℝ) / 16) :
    (c - 2) ^ 2 + q * (q - c) + 8 * c * α ≤ (q - 1) ^ 2 := by
  have h1 : 8 * c * α ≤ c / 2 := by nlinarith
  have hquad : (c - 2) ^ 2 + q * (q - c) + c / 2 - (q - 1) ^ 2 =
      (c - 2) * (c - q) - (3 / 2) * (c - 2) := by ring
  have hterm : (c - 2) * (c - q) - (3 / 2) * (c - 2) ≤ 0 := by nlinarith
  linarith

/-- The two tangents `(4, 7)` and `(6, 13)` lie below `(o^2 - o - 1)_+` with the required
small-order and missing-initial-form identities. -/
theorem darboux_collision_tangents (o : ℕ) :
    4 * (o : ℤ) - 7 ≤ max 0 ((o : ℤ) ^ 2 - (o : ℤ) - 1) ∧
    6 * (o : ℤ) - 13 ≤ max 0 ((o : ℤ) ^ 2 - (o : ℤ) - 1) ∧
    (o ≤ 1 → (o : ℤ) + 1 ≤ 1 - (4 * (o : ℤ) - 7) ∧ (o : ℤ) + 1 ≤ 1 - (6 * (o : ℤ) - 13)) ∧
    (2 ≤ o → (o : ℤ) ^ 2 - ((o : ℤ) ^ 2 - (o : ℤ) - 1) = (o : ℤ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (le_max_right _ _)
    have : (o : ℤ) ^ 2 - (o : ℤ) - 1 - (4 * (o : ℤ) - 7) =
        ((o : ℤ) - 2) * ((o : ℤ) - 3) := by ring
    by_cases h : (o : ℤ) = 2 ∨ (o : ℤ) = 3
    · rcases h with h | h <;> nlinarith
    · have : 0 ≤ ((o : ℤ) - 2) * ((o : ℤ) - 3) := by
        rcases lt_or_gt_of_ne (show (o : ℤ) ≠ 2 by omega) with hlt | hgt
        · nlinarith
        · have hge3 : 3 ≤ (o : ℤ) := by omega
          nlinarith
      linarith
  · refine le_trans ?_ (le_max_right _ _)
    have : (o : ℤ) ^ 2 - (o : ℤ) - 1 - (6 * (o : ℤ) - 13) =
        ((o : ℤ) - 3) * ((o : ℤ) - 4) := by ring
    have : 0 ≤ ((o : ℤ) - 3) * ((o : ℤ) - 4) := by
      by_cases h : o ≤ 3
      · nlinarith
      · have : (4 : ℤ) ≤ (o : ℤ) := by omega
        nlinarith
    linarith
  · intro ho; constructor <;> omega
  · intro _; ring

private lemma prod_gap_le_sum {a b : ℕ → ℝ} : ∀ r : ℕ,
    (∀ i < r, 0 ≤ b i ∧ b i ≤ a i ∧ a i ≤ 1) →
    0 ≤ ∏ i ∈ range r, b i ∧
    ∏ i ∈ range r, b i ≤ ∏ i ∈ range r, a i ∧
    ∏ i ∈ range r, a i ≤ 1 ∧
    (∏ i ∈ range r, a i) - (∏ i ∈ range r, b i) ≤ ∑ i ∈ range r, (a i - b i)
  | 0, _ => by simp
  | r + 1, h => by
    have hr := h r (Nat.lt_succ_self r)
    have hsub : ∀ i < r, 0 ≤ b i ∧ b i ≤ a i ∧ a i ≤ 1 := fun i hi => h i (Nat.lt_succ_of_lt hi)
    have ⟨hb_nn, hba, ha_le1, ih⟩ := prod_gap_le_sum r hsub
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    refine ⟨mul_nonneg hb_nn hr.1,
      mul_le_mul hba hr.2.1 hr.1 (le_trans hb_nn hba),
      by nlinarith [le_trans hb_nn hba, ha_le1, le_trans hr.1 hr.2.1, hr.2.2],
      by nlinarith [hr.1, hr.2.1, hr.2.2]⟩

/-- Exact falling-factorial gap for `4` anchors sampled without replacement (`4 ≤ M`). -/
theorem darboux_falling_pow_four_gap (M k : ℕ) (hM : 4 ≤ M) (hk : k ≤ M) :
    (1 - (k : ℝ) / (M : ℝ)) ^ 4 -
      ((M - k).descFactorial 4 : ℝ) / (M.descFactorial 4 : ℝ) ≤ 6 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hbig : M - 3 < k
  · have hzero : (M - k).descFactorial 4 = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero, Nat.cast_zero, zero_div, sub_zero]
    have hnum : (1 - (k : ℝ) / (M : ℝ)) ≤ 2 / (M : ℝ) := by
      have h1 : ((M - k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show M - k ≤ 2 by omega)
      rw [show 1 - (k : ℝ) / (M : ℝ) = ((M : ℝ) - (k : ℝ)) / (M : ℝ) by field_simp [hMpos.ne'],
          ← Nat.cast_sub hk]
      exact div_le_div_of_nonneg_right h1 hMpos.le
    have hnn : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
      have hkr : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      have : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hkr
      linarith
    have hpow : (1 - (k : ℝ) / (M : ℝ)) ^ 4 ≤ (2 / (M : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hnn hnum 4
    have h2 : (2 / (M : ℝ)) ^ 4 ≤ 6 / (M : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hMpos 4) hMpos]
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM2 : (16 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact hpow.trans h2
  · push Not at hbig
    have hdesc_eq : ∀ n : ℕ, (n.descFactorial 4 : ℝ) =
        ∏ i ∈ range 4, ((n - i : ℕ) : ℝ) := by
      intro n
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast; ring
    have hprod_b : ((M - k).descFactorial 4 : ℝ) / (M.descFactorial 4 : ℝ) =
        ∏ i ∈ range 4, ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) := by
      rw [hdesc_eq, hdesc_eq, Finset.prod_div_distrib]
    have hprod_a : (1 - (k : ℝ) / (M : ℝ)) ^ 4 =
        ∏ _i ∈ range 4, (1 - (k : ℝ) / (M : ℝ)) := by simp
    rw [hprod_a, hprod_b]
    have hgap := (prod_gap_le_sum (a := fun _ => 1 - (k : ℝ) / (M : ℝ))
      (b := fun i => ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) 4 fun i hi => by
        have hMi_pos : (0 : ℝ) < ((M - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        refine ⟨by positivity, ?_, ?_⟩
        · rw [show 1 - (k : ℝ) / (M : ℝ) = ((M : ℝ) - (k : ℝ)) / (M : ℝ) by
            field_simp [hMpos.ne']]
          rw [div_le_div_iff₀ hMi_pos hMpos]
          rw [Nat.cast_sub (by omega : i ≤ M - k), Nat.cast_sub hk,
              Nat.cast_sub (by omega : i ≤ M)]
          nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity,
            show (0 : ℝ) ≤ (k : ℝ) by positivity]
        · have : 0 ≤ (k : ℝ) / (M : ℝ) := by positivity
          linarith).2.2.2
    have hterm : ∀ i ∈ range 4,
        (1 - (k : ℝ) / (M : ℝ)) - ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) ≤
          (i : ℝ) / (M : ℝ) := by
      intro i hi
      have hilt : i < 4 := mem_range.mp hi
      have hMi_pos : (0 : ℝ) < ((M - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show 1 - (k : ℝ) / (M : ℝ) = ((M : ℝ) - (k : ℝ)) / (M : ℝ) by field_simp [hMpos.ne']]
      rw [Nat.cast_sub (by omega : i ≤ M - k), Nat.cast_sub hk,
          Nat.cast_sub (by omega : i ≤ M)]
      have hlhs : ((M : ℝ) - (k : ℝ)) / (M : ℝ) -
          ((M : ℝ) - (k : ℝ) - (i : ℝ)) / ((M : ℝ) - (i : ℝ)) =
          (i : ℝ) * (k : ℝ) / ((M : ℝ) * ((M : ℝ) - (i : ℝ))) := by
        have hne : (M : ℝ) - (i : ℝ) ≠ 0 := by
          rw [← Nat.cast_sub (by omega : i ≤ M)]; exact hMi_pos.ne'
        field_simp [hMpos.ne', hne]; ring
      rw [hlhs, div_le_div_iff₀ (mul_pos hMpos (by
        rw [← Nat.cast_sub (by omega : i ≤ M)]; exact hMi_pos)) hMpos]
      have hk_le_Mi : (k : ℝ) ≤ (M : ℝ) - (i : ℝ) := by
        rw [← Nat.cast_sub (by omega : i ≤ M)]; exact_mod_cast (show k ≤ M - i by omega)
      have hik : (i : ℝ) * (k : ℝ) ≤ (i : ℝ) * ((M : ℝ) - (i : ℝ)) :=
        mul_le_mul_of_nonneg_left hk_le_Mi (by positivity)
      nlinarith
    calc (∏ _i ∈ range 4, (1 - (k : ℝ) / (M : ℝ))) -
            (∏ i ∈ range 4, ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ))
        ≤ ∑ i ∈ range 4,
            ((1 - (k : ℝ) / (M : ℝ)) - ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) := hgap
      _ ≤ ∑ i ∈ range 4, (i : ℝ) / (M : ℝ) := sum_le_sum hterm
      _ = 6 / (M : ℝ) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
          push_cast; ring

/-- Riemann-Hurwitz split-fiber bound `l ≤ b + 7 + 6 (b + 2) u`. -/
theorem darboux_riemann_hurwitz_split_cap (l b u g Sb Hb : ℤ)
    (hHb : 0 < Hb)
    (hg : 2 * g - 2 ≤ 2 * (b + 2) * u * Hb)
    (hSb : Sb ≤ 2 * (b + 2) * u * Hb)
    (hRH : (l - b - 3) * Hb ≤ 2 * (2 * g - 2 + 2 * Hb) + Sb) :
    l ≤ b + 7 + 6 * (b + 2) * u := by
  have hmul : (l - b - 3) * Hb ≤ (4 + 6 * (b + 2) * u) * Hb := by linarith
  have hdiv : l - b - 3 ≤ 4 + 6 * (b + 2) * u := le_of_mul_le_mul_right hmul hHb
  omega

/-- Exact rational parameters from `probe_quarter_darboux_cofactors.py`. -/
theorem quarter_darboux_params :
    let n : ℕ := 2 ^ 30
    let R : ℚ := 1 / 4
    let S : ℚ := 4977 / 10000
    let stock : ℕ := 250000
    let M : ℕ := n - 250100
    let deg : ℕ := 15
    let J : ℚ := 1 / 10
    let eta : ℚ := R - S ^ 2 + (1 + J) / M
    let mu : ℚ := 125000000233 / 250000000000
    let q2 : ℚ := 15148303617 / 1000000000000
    let rankCap : ℕ := 1071694440
    let nullity : ℕ := 1797284
    let m : ℕ := 597
    let branches : ℕ := 1192
    let splitCap : ℕ := 37019
    R + 1 / (M : ℚ) ≤ mu ^ 2 ∧
    J * eta ≤ q2 ^ 2 ∧
    (n : ℚ) * (1 - (1 - mu) ^ 4 + 6 / M + 4 * q2) + 5 < (rankCap + 1 : ℚ) ∧
    M - rankCap = nullity ∧
    800000 < nullity ∧
    (M - 1) / (nullity - 1) = m ∧
    2 * m - 2 = branches ∧
    4 + branches + 3 + 6 * (branches + 2) * 5 = splitCap ∧
    splitCap < nullity + 1 ∧
    (n : ℚ) / M + ((M - 1 : ℚ) / (M - 2)) * R * n < n * S ∧
    M + stock + deg ≤ n + 1 ∧
    6 * (n / 4) * M ^ 2 < 2 ^ 157 ∧
    n * (1 - S) < 539340519 ∧ (539340518 : ℚ) ≤ n * (1 - S) := by
  norm_num

end ProximityGap.QuarterListDarbouxCofactors
