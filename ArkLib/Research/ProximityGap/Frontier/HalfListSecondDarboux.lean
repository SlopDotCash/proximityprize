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
# Second-prime half-rate list safety at 701/1000 agreement (`half-list-second-darboux.md`)

Standalone Mathlib-only formalization of the collision-slope lower bound, general `r`-anchor
without-replacement gap, quadratic first-integral Riemann-Hurwitz bound, and exact rational
certificate in `docs/research/proximity-gap/half-list-second-darboux.md`:

1. **`general_collision_tangent`:** for all `o : ℕ` and `j ≥ 2`,
   `2 * j * o - j * (j + 1) - 1 ≤ max 0 (o^2 - o - 1)` (proved via `(o - j)(o - (j + 1)) ≥ 0`),
   and at `o = 1` the negative right side pays for both exceptional slopes
   (`1 - (2 * j - j * (j + 1) - 1) ≥ 2`).
2. **`falling_pow_r_gap`:** for all `r M k : ℕ` with `1 ≤ r`, `r ≤ M`, and `k ≤ M`,
   `(1 - k / M)^r - (M - k)_r / M_r ≤ r * (r - 1) / (2 * M)`.
3. **`degree_two_riemann_hurwitz_cap`:** from `2g - 2 ≤ 4 H` and
   `(l - 4) * H ≤ 2 * (2g - 2 + 2 H) + 6 H` (`H > 0`), deduce `l ≤ 22`.
4. **`half_second_darboux_params`:** exact checks for `n = 2^30`, `d = n/2 - 1`, `s = 701/1000`,
   `t = 752,693,019`, `n - t = 321,048,805`, `DEG = 22`, `STOCK = n/64`, `M = 2n - 4 STOCK - DEG =
   2,080,374,762`, quartic primary surplus `193,275,615`, residual degree-2 and linear mixed
   Bezout budgets, all four cofactor rank/nullity/degree-2 bounds (`b = 3, 4, 5, 6`),
   `6 d M^2 < 2^157`, `M - dim > 21`, and the Riccati agreement inequality.

Note: Standalone inequalities and exact rational checks only. They do not formalize scalarization,
the adaptive order-10000/20000 boards, logarithmic differential-form descent, the quadratic
branch-discriminant square-class test, the Riccati bound itself, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.HalfListSecondDarboux

open Finset
open scoped BigOperators

/-- General collision-class tangent: `2 j o - j (j + 1) - 1 ≤ (o^2 - o - 1)_+` for `j ≥ 2`,
and `o + 1 ≤ 1 - (2 j o - j (j + 1) - 1)` for `o ≤ 1`. -/
theorem general_collision_tangent (o j : ℕ) (hj : 2 ≤ j) :
    2 * (j : ℤ) * (o : ℤ) - (j : ℤ) * ((j : ℤ) + 1) - 1 ≤
      max 0 ((o : ℤ) ^ 2 - (o : ℤ) - 1) ∧
    (o ≤ 1 →
      (o : ℤ) + 1 ≤ 1 - (2 * (j : ℤ) * (o : ℤ) - (j : ℤ) * ((j : ℤ) + 1) - 1)) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (le_max_right _ _)
    have hid : (o : ℤ) ^ 2 - (o : ℤ) - 1 -
        (2 * (j : ℤ) * (o : ℤ) - (j : ℤ) * ((j : ℤ) + 1) - 1) =
        ((o : ℤ) - (j : ℤ)) * ((o : ℤ) - ((j : ℤ) + 1)) := by ring
    have hnn : 0 ≤ ((o : ℤ) - (j : ℤ)) * ((o : ℤ) - ((j : ℤ) + 1)) := by
      by_cases h : o ≤ j
      · have h1 : (o : ℤ) - (j : ℤ) ≤ 0 := by omega
        have h2 : (o : ℤ) - ((j : ℤ) + 1) ≤ 0 := by omega
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 : 0 ≤ (o : ℤ) - (j : ℤ) := by omega
        have h2 : 0 ≤ (o : ℤ) - ((j : ℤ) + 1) := by omega
        exact mul_nonneg h1 h2
    linarith
  · intro ho
    have ho_cases : o = 0 ∨ o = 1 := by omega
    have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    rcases ho_cases with rfl | rfl <;> (push_cast; nlinarith)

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

private lemma sum_range_eq_tri (r : ℕ) :
    ∑ i ∈ range r, (i : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih]; push_cast; ring

/-- General `r`-anchor without-replacement gap:
`(1 - k / M)^r - (M - k)_r / M_r ≤ r * (r - 1) / (2 * M)` for `1 ≤ r ≤ M` and `k ≤ M`. -/
theorem falling_pow_r_gap (r M k : ℕ) (hr : 1 ≤ r) (hM : r ≤ M) (hk : k ≤ M) :
    (1 - (k : ℝ) / (M : ℝ)) ^ r -
      ((M - k).descFactorial r : ℝ) / (M.descFactorial r : ℝ) ≤
        (r : ℝ) * ((r : ℝ) - 1) / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hbig : M - r + 1 < k
  · have hzero : (M - k).descFactorial r = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero, Nat.cast_zero, zero_div, sub_zero]
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exfalso; omega
    · have hnum : 1 - (k : ℝ) / (M : ℝ) ≤ ((r - 1 : ℕ) : ℝ) / (M : ℝ) := by
        have h1 : ((M - k : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show M - k ≤ r - 1 by omega)
        rw [show 1 - (k : ℝ) / (M : ℝ) = ((M : ℝ) - (k : ℝ)) / (M : ℝ) by
            field_simp [hMpos.ne'], ← Nat.cast_sub hk]
        exact div_le_div_of_nonneg_right h1 hMpos.le
      have hnn : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
        have hkr : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
        linarith [(div_le_one hMpos).mpr hkr]
      have hpow : (1 - (k : ℝ) / (M : ℝ)) ^ r ≤ (((r - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r :=
        pow_le_pow_left₀ hnn hnum r
      have hle1 : ((r - 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 :=
        (div_le_one hMpos).mpr (by exact_mod_cast (show r - 1 ≤ M by omega))
      have hpow_le : (((r - 1 : ℕ) : ℝ) / (M : ℝ)) ^ r ≤ ((r - 1 : ℕ) : ℝ) / (M : ℝ) := by
        have hsub : r = (r - 1) + 1 := by omega
        have hpr : (((r - 1 : ℕ) : ℝ) / (M : ℝ)) ^ (r - 1) ≤ 1 :=
          pow_le_one₀ (by positivity) hle1
        have hbase_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
        conv_lhs => rw [hsub, pow_succ']
        simp only [Nat.add_sub_cancel]
        nlinarith
      have htri : ((r - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 1) / (2 * (M : ℝ)) := by
        rw [Nat.cast_sub hr, Nat.cast_one]
        have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        rw [div_le_div_iff₀ hMpos (by positivity)]
        have hprod_nn : 0 ≤ ((r : ℝ) - 1) * (M : ℝ) := mul_nonneg (by linarith) hMpos.le
        nlinarith
      exact (hpow.trans hpow_le).trans htri
  · push Not at hbig
    have hdesc_eq : ∀ (n m : ℕ), (n.descFactorial m : ℝ) =
        ∏ i ∈ range m, ((n - i : ℕ) : ℝ) := by
      intro n m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ih, mul_comm]
    have hprod_b : ((M - k).descFactorial r : ℝ) / (M.descFactorial r : ℝ) =
        ∏ i ∈ range r, ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) := by
      rw [hdesc_eq, hdesc_eq, Finset.prod_div_distrib]
    have hprod_a : (1 - (k : ℝ) / (M : ℝ)) ^ r =
        ∏ _i ∈ range r, (1 - (k : ℝ) / (M : ℝ)) := by simp
    rw [hprod_a, hprod_b]
    have hgap := (prod_gap_le_sum (a := fun _ => 1 - (k : ℝ) / (M : ℝ))
      (b := fun i => ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) r fun i hi => by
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
    have hterm : ∀ i ∈ range r,
        (1 - (k : ℝ) / (M : ℝ)) - ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) ≤
          (i : ℝ) / (M : ℝ) := by
      intro i hi
      have hilt : i < r := mem_range.mp hi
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
    calc (∏ _i ∈ range r, (1 - (k : ℝ) / (M : ℝ))) -
            (∏ i ∈ range r, ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ))
        ≤ ∑ i ∈ range r,
            ((1 - (k : ℝ) / (M : ℝ)) - ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) := hgap
      _ ≤ ∑ i ∈ range r, (i : ℝ) / (M : ℝ) := sum_le_sum hterm
      _ = (∑ i ∈ range r, (i : ℝ)) / (M : ℝ) := (sum_div _ _ _).symm
      _ = (r : ℝ) * ((r : ℝ) - 1) / (2 * (M : ℝ)) := by rw [sum_range_eq_tri, div_div]

/-- Degree-two first-integral Riemann-Hurwitz bound: `l ≤ 22`. -/
theorem degree_two_riemann_hurwitz_cap (l g H : ℤ)
    (hH : 0 < H) (hg : 2 * g - 2 ≤ 4 * H)
    (hRH : (l - 4) * H ≤ 2 * (2 * g - 2 + 2 * H) + 6 * H) :
    l ≤ 22 := by
  have hmul : (l - 4) * H ≤ 18 * H := by linarith
  have hdiv : l - 4 ≤ 18 := le_of_mul_le_mul_right hmul hH
  omega

/-- Interpolation rank function matching `probe_sixteenth_list_adaptive_quotient.py`. -/
def interpRank (order cap : ℕ) : ℕ :=
  if order = 0 then 0 else
  let a := min (order / 2) cap
  let savings :=
    a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) / 2 +
      a * (a - 1) * (2 * a - 1) / 3
  (cap + 1) * order * (order + 1) / 2 - savings

/-- Exact slot count for small derivative cap `cap ≤ 4`. -/
def slotsSmall (w cap d : ℕ) : ℕ :=
  ∑ p ∈ range (cap + 1),
    if w ≤ (d - 1) * p then 0 else
      let room := w - (d - 1) * p
      let h := (room + d - 1) / d
      h * room - d * h * (h - 1) / 2

/-- Exact rational parameters for `half-list-second-darboux.md` (`n = 2^30`, `s = 701/1000`). -/
theorem half_second_darboux_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 2 - 1
    let s : ℚ := 701 / 1000
    let t : ℕ := 752693019
    let deg : ℕ := (16 * t - 1) / (d - 1)
    let stock : ℕ := n / 64
    let M : ℕ := 2 * n - 4 * stock - deg
    let mu : ℚ := 176776695217 / 250000000000
    let checkB := fun (b : ℕ) (J q : ℚ) (dim : ℕ) =>
      let r : ℕ := b - 1
      let eta : ℚ := (d : ℚ) / n - s ^ 2 + (1 + J) / M
      J * eta ≤ q ^ 2 ∧
      (n : ℚ) * (1 - (1 - mu) ^ r + (r * (r - 1) : ℚ) / (2 * M) + r * q) + r + 1 <
        (dim + 1 : ℚ) ∧
      (M - 1) / (M - dim - 1) ≤ 2 ∧
      21 < M - dim
    s * n ≤ t ∧ (t : ℚ) < s * n + 1 ∧ n - t = 321048805 ∧
    deg = 22 ∧ M = 2080374762 ∧
    slotsSmall (16 * t) 4 d - n * interpRank 16 4 = 193275615 ∧
    stock - deg ^ 2 > deg * ((6000 * t - 1) / d) ∧
    (2 + 2 * d : ℚ) + 4 * stock + deg ≤ 2 * n ∧
    (n - d : ℚ) / (t - d) + 4 * stock + deg ≤ 2 * n ∧
    M > (20000 * t - 1) / d + deg * 20000 ∧
    (d : ℚ) / n + 1 / M ≤ mu ^ 2 ∧
    checkB 3 (9 / 10) (43986077297 / 500000000000) 1170548104 ∧
    checkB 4 1 (46365396661 / 500000000000) 1345469500 ∧
    checkB 5 (63 / 100) (73602784641 / 1000000000000) 1381961382 ∧
    checkB 6 (15 / 100) (35914480969 / 1000000000000) 1264241793 ∧
    6 * d * M ^ 2 < 2 ^ 157 ∧
    (n : ℚ) / M + ((M - 1 : ℚ) / (M - 2)) * d < t := by
  have hs : slotsSmall (16 * 752693019) 4 (2 ^ 30 / 2 - 1) =
      193275615 + 2 ^ 30 * interpRank 16 4 := by decide
  dsimp only
  rw [hs]
  norm_num

end ProximityGap.HalfListSecondDarboux
