/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Individual exterior words and coupled cofactor counts (`eighth-list-coupled-cofactor.md`)

Standalone Mathlib-only formalization of the algebraic, combinatorial, probabilistic, and exact
rational parameter bounds in `docs/research/proximity-gap/eighth-list-coupled-cofactor.md`:

1. **`quartic_exterior_slack_ineq` & `quartic_exterior_sum_and_hit_floor`:** local discriminant
   order inequality `(2 - o)_+ ≤ 3 + a - 2o`, summed slack bound `∑ (2 - o_x)_+ ≤ 2n E`, and
   resulting total hit-order lower bound `∑_{x ∈ T} o_x ≥ 2t - 2n E` on any `t`-subset `T`.
2. **`cofactor_pair_sum_sq_bound`:** double-counting pair-root budget plus diagonal restoration
   and Cauchy-Schwarz yields `n⁻¹ ∑_C q_C^2 ≤ d / n + (1 + J) / M - μ^2`.
3. **`falling_pow_five_gap` & `five_anchor_expected_union_bound`:** exact without-replacement
   gap `(1 - k/M)^5 - (M-k)_5 / M_5 ≤ 10 / M` for `5 ≤ M`, tangent-line Jensen bound
   `n⁻¹ ∑_x (1 - (M - k_x)_5 / M_5) ≤ 1 - (1 - μ)^5 + 10 / M`, and Cauchy-Schwarz incidence
   bound `5 ∑_C q_C ≤ 5 n √(J (C₀ - μ^2))`.
4. **`coupled_cofactor_rank_antitone`:** direct algebraic (calculus-free) proof that
   `u ↦ 1 - (1 - u)^5 + 5 √(J (C₀ - u^2))` is maximized at `u = s` on `[s, √C₀]` whenever
   `(1 - s)^8 (C₀ - s^2) ≤ J s^2`.
5. **`eighth_coupled_cofactor_params` & `eighth_coupled_cofactor_side_budgets`:** exact rational
   verification for `n = 2^30`, `d = n/8 - 1`, `s = 137/400`, `t = 367,756,575`,
   `n - t = 705,985,249`, `J = 77/1000`, `M = n - 1000`: rank bound `≤ 1,072,473,701`,
   nullity `1,267,123`, primitive first-integral degree `m ≤ 847`, tame split-fiber gap
   `nullity + 1 > 2m + 5 + 72m`, Riccati count, quartic/sextic mixed Bezout, and population caps.

Note: Standalone bounds only. They do not formalize the adaptive order-2000/12000/20000
interpolation boards, the quartic discriminant degree/local-order theorem, scalarization,
the tame-cover extension theorem, the Riccati bound itself, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.EighthListCoupledCofactor

open Finset
open scoped BigOperators

/-- Local radial-order slack inequality for a squarefree quartic factor. -/
theorem quartic_exterior_slack_ineq (o a : ℕ) (h : 2 * o ≤ a + 3) :
    (max 0 (2 - (o : ℤ))) ≤ 3 + (a : ℤ) - 2 * (o : ℤ) := by
  omega

private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]
    ring
  linarith

/-- Global slack bound and `t`-subset total radial-order floor from a mean-order floor `Z`. -/
theorem quartic_exterior_sum_and_hit_floor {α : Type*}
    (S T : Finset α) (o a : α → ℕ) (n t discDeg : ℕ) (Z : ℝ)
    (hn : S.card = n) (hT_sub : T ⊆ S) (hT_card : T.card = t)
    (hloc : ∀ x ∈ S, 2 * o x ≤ a x + 3)
    (hdisc : ∑ x ∈ S, a x ≤ discDeg)
    (hZ : Z * (n : ℝ) ≤ ∑ x ∈ S, (o x : ℝ)) :
    let E : ℝ := (3 : ℝ) / 2 + (discDeg : ℝ) / (2 * (n : ℝ)) - Z
    (∑ x ∈ S, max (0 : ℝ) (2 - (o x : ℝ))) ≤ 2 * (n : ℝ) * E ∧
    (2 * (t : ℝ) - 2 * (n : ℝ) * E ≤ ∑ x ∈ T, (o x : ℝ)) := by
  dsimp only
  have hsum_slack : ∑ x ∈ S, max (0 : ℝ) (2 - (o x : ℝ)) ≤
      ∑ x ∈ S, (3 + (a x : ℝ) - 2 * (o x : ℝ)) := by
    refine sum_le_sum fun x hx => ?_
    have hZ_loc : (2 * o x : ℝ) ≤ (a x : ℝ) + 3 := by exact_mod_cast hloc x hx
    have hZ_o : (o x : ℝ) ≤ (a x : ℝ) + 1 := by
      exact_mod_cast (show o x ≤ a x + 1 by have := hloc x hx; omega)
    exact max_le (by linarith) (by linarith)
  have hRHS_eq : ∑ x ∈ S, (3 + (a x : ℝ) - 2 * (o x : ℝ)) =
      3 * (n : ℝ) + (∑ x ∈ S, (a x : ℝ)) - 2 * (∑ x ∈ S, (o x : ℝ)) := by
    rw [sum_sub_distrib, sum_add_distrib, sum_const, hn, nsmul_eq_mul, ← mul_sum]
    ring
  have hdisc_r : ∑ x ∈ S, (a x : ℝ) ≤ (discDeg : ℝ) := by exact_mod_cast hdisc
  have hn_bound : ∑ x ∈ S, max (0 : ℝ) (2 - (o x : ℝ)) ≤
      2 * (n : ℝ) * ((3 : ℝ) / 2 + (discDeg : ℝ) / (2 * (n : ℝ)) - Z) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hS0 : S = ∅ := card_eq_zero.mp hn
      subst hS0; simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hcancel : 2 * (n : ℝ) * ((discDeg : ℝ) / (2 * (n : ℝ))) = (discDeg : ℝ) := by
        field_simp [hnpos.ne']
      linarith [hsum_slack, hRHS_eq, hdisc_r, hZ, hcancel]
  refine ⟨hn_bound, ?_⟩
  have hT_slack : ∑ x ∈ T, (2 - (o x : ℝ)) ≤ ∑ x ∈ T, max (0 : ℝ) (2 - (o x : ℝ)) :=
    sum_le_sum fun _ _ => le_max_right _ _
  have hT_le_S : ∑ x ∈ T, max (0 : ℝ) (2 - (o x : ℝ)) ≤
      ∑ x ∈ S, max (0 : ℝ) (2 - (o x : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ => le_max_left _ _
  have hT_eq : ∑ x ∈ T, (2 - (o x : ℝ)) = 2 * (t : ℝ) - ∑ x ∈ T, (o x : ℝ) := by
    rw [sum_sub_distrib, sum_const, hT_card, nsmul_eq_mul]; ring
  linarith

/-- Coupled covariance bound: restoring diagonals and applying Cauchy-Schwarz to `p_x`. -/
theorem cofactor_pair_sum_sq_bound {α β : Type*}
    (X : Finset α) (Exc : Finset β) (k : α → ℕ) (c : β → ℕ)
    (n M d : ℕ) (J : ℝ)
    (hX : X.card = n) (hn : 0 < n) (hM : 0 < M)
    (hExc : (Exc.card : ℝ) ≤ J * (n : ℝ))
    (hk_le : ∀ x ∈ X, k x ≤ M) (hc_le : ∀ C ∈ Exc, c C ≤ M)
    (hpair : (∑ x ∈ X, k x * (k x - 1)) + (∑ C ∈ Exc, c C * (c C - 1)) ≤
      d * M * (M - 1)) :
    let p : α → ℝ := fun x => (k x : ℝ) / (M : ℝ)
    let q : β → ℝ := fun C => (c C : ℝ) / (M : ℝ)
    let μ : ℝ := (∑ x ∈ X, p x) / (n : ℝ)
    (∑ C ∈ Exc, q C ^ 2) / (n : ℝ) ≤
      (d : ℝ) / (n : ℝ) + (1 + J) / (M : ℝ) - (∑ x ∈ X, p x ^ 2) / (n : ℝ) ∧
    (∑ C ∈ Exc, q C ^ 2) / (n : ℝ) ≤
      (d : ℝ) / (n : ℝ) + (1 + J) / (M : ℝ) - μ ^ 2 := by
  dsimp only
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpair_r : (∑ x ∈ X, ((k x : ℝ) ^ 2 - (k x : ℝ))) +
      (∑ C ∈ Exc, ((c C : ℝ) ^ 2 - (c C : ℝ))) ≤ (d : ℝ) * (M : ℝ) * (M : ℝ) := by
    have h1 : ∀ m : ℕ, (m : ℝ) * ((m - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) := fun m => by
      cases m with
      | zero => norm_num
      | succ m => push_cast; ring
    have hcast : ((∑ x ∈ X, k x * (k x - 1) + ∑ C ∈ Exc, c C * (c C - 1) : ℕ) : ℝ) ≤
        ((d * M * (M - 1) : ℕ) : ℝ) := by exact_mod_cast hpair
    push_cast at hcast
    simp_rw [h1] at hcast
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have hdm : (d : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) ≤ (d : ℝ) * (M : ℝ) * (M : ℝ) := by
      gcongr
    linarith
  have hsum_k : ∑ x ∈ X, (k x : ℝ) ≤ (n : ℝ) * (M : ℝ) := by
    calc ∑ x ∈ X, (k x : ℝ) ≤ ∑ _x ∈ X, (M : ℝ) :=
          sum_le_sum fun x hx => by exact_mod_cast hk_le x hx
      _ = (n : ℝ) * (M : ℝ) := by rw [sum_const, hX, nsmul_eq_mul]
  have hsum_c : ∑ C ∈ Exc, (c C : ℝ) ≤ J * (n : ℝ) * (M : ℝ) := by
    calc ∑ C ∈ Exc, (c C : ℝ) ≤ ∑ _C ∈ Exc, (M : ℝ) :=
          sum_le_sum fun C hC => by exact_mod_cast hc_le C hC
      _ = (Exc.card : ℝ) * (M : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ J * (n : ℝ) * (M : ℝ) := by gcongr
  rw [sum_sub_distrib, sum_sub_distrib] at hpair_r
  have hsq_sum : (∑ x ∈ X, (k x : ℝ) ^ 2) + (∑ C ∈ Exc, (c C : ℝ) ^ 2) ≤
      (d : ℝ) * (M : ℝ) ^ 2 + (1 + J) * (n : ℝ) * (M : ℝ) := by nlinarith
  have hdiv : (∑ x ∈ X, ((k x : ℝ) / (M : ℝ)) ^ 2) + (∑ C ∈ Exc, ((c C : ℝ) / (M : ℝ)) ^ 2) ≤
      (d : ℝ) + (1 + J) * (n : ℝ) / (M : ℝ) := by
    have hrew_x : ∑ x ∈ X, ((k x : ℝ) / (M : ℝ)) ^ 2 =
        (∑ x ∈ X, (k x : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun _ _ => div_pow _ _ 2
    have hrew_c : ∑ C ∈ Exc, ((c C : ℝ) / (M : ℝ)) ^ 2 =
        (∑ C ∈ Exc, (c C : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun _ _ => div_pow _ _ 2
    rw [hrew_x, hrew_c, ← add_div, div_le_iff₀ (pow_pos hMpos 2)]
    have hcancel : (1 + J) * (n : ℝ) / (M : ℝ) * (M : ℝ) ^ 2 = (1 + J) * (n : ℝ) * (M : ℝ) := by
      field_simp [hMpos.ne']
    linarith
  have hfirst : (∑ C ∈ Exc, ((c C : ℝ) / (M : ℝ)) ^ 2) / (n : ℝ) ≤
      (d : ℝ) / (n : ℝ) + (1 + J) / (M : ℝ) -
        (∑ x ∈ X, ((k x : ℝ) / (M : ℝ)) ^ 2) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hdiv hnpos.le
    rw [add_div, add_div] at h1
    have hcancel : (1 + J) * (n : ℝ) / (M : ℝ) / (n : ℝ) = (1 + J) / (M : ℝ) := by
      field_simp [hnpos.ne', hMpos.ne']
    linarith
  refine ⟨hfirst, ?_⟩
  have hcs : (∑ x ∈ X, (k x : ℝ) / (M : ℝ)) ^ 2 ≤
      (n : ℝ) * ∑ x ∈ X, ((k x : ℝ) / (M : ℝ)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq' X (fun x => (k x : ℝ) / (M : ℝ))
    rwa [hX] at h
  have hmu : ((∑ x ∈ X, (k x : ℝ) / (M : ℝ)) / (n : ℝ)) ^ 2 ≤
      (∑ x ∈ X, ((k x : ℝ) / (M : ℝ)) ^ 2) / (n : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hnpos 2) hnpos]
    nlinarith
  linarith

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
    refine ⟨mul_nonneg hb_nn hr.1, ?_, ?_, ?_⟩
    · exact mul_le_mul hba hr.2.1 hr.1 (le_trans hb_nn hba)
    · nlinarith [le_trans hb_nn hba, ha_le1, le_trans hr.1 hr.2.1, hr.2.2]
    · nlinarith [hr.1, hr.2.1, hr.2.2]

/-- Exact falling-factorial gap for `5` anchors sampled without replacement (`5 ≤ M`). -/
theorem falling_pow_five_gap (M k : ℕ) (hM : 5 ≤ M) (hk : k ≤ M) :
    (1 - (k : ℝ) / (M : ℝ)) ^ 5 -
      ((M - k).descFactorial 5 : ℝ) / (M.descFactorial 5 : ℝ) ≤ 10 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hbig : M - 4 < k
  · have hzero : (M - k).descFactorial 5 = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero, Nat.cast_zero, zero_div, sub_zero]
    have hnum : (1 - (k : ℝ) / (M : ℝ)) ≤ 3 / (M : ℝ) := by
      have h1 : ((M - k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show M - k ≤ 3 by omega)
      rw [show 1 - (k : ℝ) / (M : ℝ) = ((M : ℝ) - (k : ℝ)) / (M : ℝ) by field_simp [hMpos.ne'],
          ← Nat.cast_sub hk]
      exact div_le_div_of_nonneg_right h1 hMpos.le
    have hnn : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
      have hkr : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      have : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hkr
      linarith
    have hpow : (1 - (k : ℝ) / (M : ℝ)) ^ 5 ≤ (3 / (M : ℝ)) ^ 5 :=
      pow_le_pow_left₀ hnn hnum 5
    have h3 : (3 / (M : ℝ)) ^ 5 ≤ 10 / (M : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hMpos 5) hMpos]
      have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM2 : (25 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have hM4 : (625 : ℝ) ≤ (M : ℝ) ^ 4 := by nlinarith
      nlinarith
    exact hpow.trans h3
  · push Not at hbig
    have hdesc_eq : ∀ n : ℕ, (n.descFactorial 5 : ℝ) =
        ∏ i ∈ range 5, ((n - i : ℕ) : ℝ) := by
      intro n
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast; ring
    have hprod_b : ((M - k).descFactorial 5 : ℝ) / (M.descFactorial 5 : ℝ) =
        ∏ i ∈ range 5, ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) := by
      rw [hdesc_eq, hdesc_eq, Finset.prod_div_distrib]
    have hprod_a : (1 - (k : ℝ) / (M : ℝ)) ^ 5 =
        ∏ _i ∈ range 5, (1 - (k : ℝ) / (M : ℝ)) := by simp
    rw [hprod_a, hprod_b]
    have hgap := (prod_gap_le_sum (a := fun _ => 1 - (k : ℝ) / (M : ℝ))
      (b := fun i => ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) 5 fun i hi => by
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
    have hterm : ∀ i ∈ range 5,
        (1 - (k : ℝ) / (M : ℝ)) - ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ) ≤
          (i : ℝ) / (M : ℝ) := by
      intro i hi
      have hilt : i < 5 := mem_range.mp hi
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
    calc (∏ _i ∈ range 5, (1 - (k : ℝ) / (M : ℝ))) -
            (∏ i ∈ range 5, ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ))
        ≤ ∑ i ∈ range 5,
            ((1 - (k : ℝ) / (M : ℝ)) - ((M - k - i : ℕ) : ℝ) / ((M - i : ℕ) : ℝ)) := hgap
      _ ≤ ∑ i ∈ range 5, (i : ℝ) / (M : ℝ) := sum_le_sum hterm
      _ = 10 / (M : ℝ) := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
          push_cast; ring

/-- Five-anchor expected true-hit union fraction and exceptional-class incidence bound. -/
theorem five_anchor_expected_union_bound {α β : Type*}
    (X : Finset α) (Exc : Finset β) (k : α → ℕ) (q : β → ℝ)
    (n M : ℕ) (J C0 : ℝ)
    (hX : X.card = n) (hn : 0 < n) (hM : 5 ≤ M)
    (hk_le : ∀ x ∈ X, k x ≤ M)
    (hExc : (Exc.card : ℝ) ≤ J * (n : ℝ)) (hJ : 0 ≤ J)
    (hq_nn : ∀ C ∈ Exc, 0 ≤ q C)
    (hcov : (∑ C ∈ Exc, q C ^ 2) / (n : ℝ) ≤ C0 - ((∑ x ∈ X, (k x : ℝ) / (M : ℝ)) / (n : ℝ)) ^ 2) :
    let μ : ℝ := (∑ x ∈ X, (k x : ℝ) / (M : ℝ)) / (n : ℝ)
    (∑ x ∈ X, (1 - ((M - k x).descFactorial 5 : ℝ) / (M.descFactorial 5 : ℝ))) / (n : ℝ) ≤
      1 - (1 - μ) ^ 5 + 10 / (M : ℝ) ∧
    5 * (∑ C ∈ Exc, q C) ≤ 5 * (n : ℝ) * Real.sqrt (J * (C0 - μ ^ 2)) := by
  dsimp only
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : α → ℝ := fun x => (k x : ℝ) / (M : ℝ)
  let μ : ℝ := (∑ x ∈ X, p x) / (n : ℝ)
  have hp_mem : ∀ x ∈ X, 0 ≤ p x ∧ p x ≤ 1 := fun x hx =>
    ⟨by dsimp [p]; positivity,
     (div_le_one hMpos).mpr (by exact_mod_cast hk_le x hx)⟩
  have hμ_le1 : μ ≤ 1 := by
    rw [show μ = (∑ x ∈ X, p x) / (n : ℝ) from rfl, div_le_one hnpos]
    calc ∑ x ∈ X, p x ≤ ∑ _x ∈ X, (1 : ℝ) := sum_le_sum fun x hx => (hp_mem x hx).2
      _ = (n : ℝ) := by rw [sum_const, hX, nsmul_eq_mul, mul_one]
  have htang : ∀ x ∈ X, 1 - (1 - p x) ^ 5 ≤ 1 - (1 - μ) ^ 5 + 5 * (1 - μ) ^ 4 * (p x - μ) := by
    intro x hx
    have hpx : 0 ≤ 1 - p x := by linarith [(hp_mem x hx).2]
    have hμx : 0 ≤ 1 - μ := by linarith
    have hid : (1 - (1 - μ) ^ 5 + 5 * (1 - μ) ^ 4 * (p x - μ)) - (1 - (1 - p x) ^ 5) =
        (p x - μ) ^ 2 * ((1 - p x) ^ 3 + 2 * (1 - p x) ^ 2 * (1 - μ) +
          3 * (1 - p x) * (1 - μ) ^ 2 + 4 * (1 - μ) ^ 3) := by ring
    nlinarith [sq_nonneg (p x - μ),
      show 0 ≤ (1 - p x) ^ 3 + 2 * (1 - p x) ^ 2 * (1 - μ) +
        3 * (1 - p x) * (1 - μ) ^ 2 + 4 * (1 - μ) ^ 3 by positivity]
  have hunion :
      (∑ x ∈ X, (1 - ((M - k x).descFactorial 5 : ℝ) / (M.descFactorial 5 : ℝ))) / (n : ℝ) ≤
      1 - (1 - μ) ^ 5 + 10 / (M : ℝ) := by
    have hstep1 : ∑ x ∈ X, (1 - ((M - k x).descFactorial 5 : ℝ) / (M.descFactorial 5 : ℝ)) ≤
        ∑ x ∈ X, (1 - (1 - μ) ^ 5 + 5 * (1 - μ) ^ 4 * (p x - μ) + 10 / (M : ℝ)) := by
      refine sum_le_sum fun x hx => ?_
      have hg := falling_pow_five_gap M (k x) hM (hk_le x hx)
      have ht := htang x hx
      dsimp only [p] at ht
      linarith
    have hsum_zero : ∑ x ∈ X, (p x - μ) = 0 := by
      rw [sum_sub_distrib, sum_const, hX, nsmul_eq_mul]
      dsimp only [μ]; field_simp [hnpos.ne']; ring
    have hRHS : ∑ x ∈ X, (1 - (1 - μ) ^ 5 + 5 * (1 - μ) ^ 4 * (p x - μ) + 10 / (M : ℝ)) =
        (n : ℝ) * (1 - (1 - μ) ^ 5 + 10 / (M : ℝ)) := by
      have hre : ∑ x ∈ X, (1 - (1 - μ) ^ 5 + 5 * (1 - μ) ^ 4 * (p x - μ) + 10 / (M : ℝ)) =
          ∑ x ∈ X, ((1 - (1 - μ) ^ 5 + 10 / (M : ℝ)) + 5 * (1 - μ) ^ 4 * (p x - μ)) :=
        sum_congr rfl fun _ _ => by ring
      rw [hre, sum_add_distrib, sum_const, hX, nsmul_eq_mul, ← mul_sum, hsum_zero, mul_zero,
          add_zero]
    rw [hRHS] at hstep1
    exact (div_le_iff₀ hnpos).mpr (by linarith)
  refine ⟨hunion, ?_⟩
  have hcs := sq_sum_le_card_mul_sum_sq' Exc q
  have hsum_q_nn : 0 ≤ ∑ C ∈ Exc, q C := sum_nonneg hq_nn
  have hsum_sq_nn : 0 ≤ ∑ C ∈ Exc, q C ^ 2 := sum_nonneg fun C _ => sq_nonneg (q C)
  have hsq_bound : (∑ C ∈ Exc, q C) ^ 2 ≤ ((n : ℝ) * Real.sqrt (J * (C0 - μ ^ 2))) ^ 2 := by
    have hprod_nn : 0 ≤ J * (C0 - μ ^ 2) := by
      have hcov_nn : 0 ≤ C0 - μ ^ 2 := le_trans (div_nonneg hsum_sq_nn hnpos.le) hcov
      exact mul_nonneg hJ hcov_nn
    rw [mul_pow, Real.sq_sqrt hprod_nn]
    have hcov_mul : ∑ C ∈ Exc, q C ^ 2 ≤ (n : ℝ) * (C0 - μ ^ 2) :=
      (div_le_iff₀ hnpos).mp hcov |>.trans_eq (mul_comm _ _)
    calc (∑ C ∈ Exc, q C) ^ 2
        ≤ (Exc.card : ℝ) * ∑ C ∈ Exc, q C ^ 2 := hcs
      _ ≤ (J * (n : ℝ)) * ((n : ℝ) * (C0 - μ ^ 2)) :=
          mul_le_mul hExc hcov_mul hsum_sq_nn (mul_nonneg hJ hnpos.le)
      _ = (n : ℝ) ^ 2 * (J * (C0 - μ ^ 2)) := by ring
  have hlin : ∑ C ∈ Exc, q C ≤ (n : ℝ) * Real.sqrt (J * (C0 - μ ^ 2)) := by
    nlinarith [mul_nonneg hnpos.le (Real.sqrt_nonneg (J * (C0 - μ ^ 2)))]
  linarith

/-- Calculus-free proof that `u ↦ 1 - (1 - u)^5 + 5 √(J (C₀ - u^2))` is maximized at `u = s`
on `[s, √C₀]` when `(1 - s)^8 (C₀ - s^2) ≤ J s^2`. -/
theorem coupled_cofactor_rank_antitone {s u J C0 : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsu : s ≤ u) (hu1 : u ≤ 1)
    (hJ : 0 ≤ J) (hsC : s ^ 2 < C0) (huC : u ^ 2 ≤ C0)
    (hderiv : (1 - s) ^ 8 * (C0 - s ^ 2) ≤ J * s ^ 2) :
    1 - (1 - u) ^ 5 + 5 * Real.sqrt (J * (C0 - u ^ 2)) ≤
      1 - (1 - s) ^ 5 + 5 * Real.sqrt (J * (C0 - s ^ 2)) := by
  have hd_pos : 0 < C0 - s ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (C0 - s ^ 2) := Real.sqrt_pos.mpr hd_pos
  have hpoly : 1 - (1 - u) ^ 5 - (1 - (1 - s) ^ 5) ≤ 5 * (1 - s) ^ 4 * (u - s) := by
    have h1u : 0 ≤ 1 - u := by linarith
    have h1s : 0 ≤ 1 - s := by linarith
    have hid : 5 * (1 - s) ^ 4 * (u - s) - (1 - (1 - u) ^ 5 - (1 - (1 - s) ^ 5)) =
        (u - s) ^ 2 * ((1 - u) ^ 3 + 2 * (1 - u) ^ 2 * (1 - s) +
          3 * (1 - u) * (1 - s) ^ 2 + 4 * (1 - s) ^ 3) := by ring
    nlinarith [sq_nonneg (u - s),
      show 0 ≤ (1 - u) ^ 3 + 2 * (1 - u) ^ 2 * (1 - s) +
        3 * (1 - u) * (1 - s) ^ 2 + 4 * (1 - s) ^ 3 by positivity]
  have hsqrt_tang : Real.sqrt (C0 - u ^ 2) ≤
      Real.sqrt (C0 - s ^ 2) - s * (u - s) / Real.sqrt (C0 - s ^ 2) := by
    have hrhs_nn : 0 ≤ Real.sqrt (C0 - s ^ 2) - s * (u - s) / Real.sqrt (C0 - s ^ 2) := by
      have : Real.sqrt (C0 - s ^ 2) - s * (u - s) / Real.sqrt (C0 - s ^ 2) =
          (C0 - s * u) / Real.sqrt (C0 - s ^ 2) := by
        field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hd_pos.le]; ring
      rw [this]
      exact div_nonneg (by nlinarith) hsq_pos.le
    have hsq_le : C0 - u ^ 2 ≤
        (Real.sqrt (C0 - s ^ 2) - s * (u - s) / Real.sqrt (C0 - s ^ 2)) ^ 2 := by
      have hdiff : (Real.sqrt (C0 - s ^ 2) - s * (u - s) / Real.sqrt (C0 - s ^ 2)) ^ 2 -
          (C0 - u ^ 2) = (u - s) ^ 2 * (1 + s ^ 2 / (C0 - s ^ 2)) := by
        field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hd_pos.le]; ring
      nlinarith [sq_nonneg (u - s), div_nonneg (sq_nonneg s) hd_pos.le]
    nlinarith [Real.sq_sqrt (show 0 ≤ C0 - u ^ 2 by linarith),
      Real.sqrt_nonneg (C0 - u ^ 2)]
  have hsqrt_mul : Real.sqrt (J * (C0 - u ^ 2)) - Real.sqrt (J * (C0 - s ^ 2)) ≤
      -(Real.sqrt J * s / Real.sqrt (C0 - s ^ 2)) * (u - s) := by
    rw [Real.sqrt_mul hJ, Real.sqrt_mul hJ]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_tang (Real.sqrt_nonneg J)
    rw [mul_sub] at hmul
    have hrw : Real.sqrt J * (s * (u - s) / Real.sqrt (C0 - s ^ 2)) =
        (Real.sqrt J * s / Real.sqrt (C0 - s ^ 2)) * (u - s) := by ring
    linarith
  have hslope : (1 - s) ^ 4 ≤ Real.sqrt J * s / Real.sqrt (C0 - s ^ 2) := by
    rw [le_div_iff₀ hsq_pos]
    have hlhs_nn : 0 ≤ (1 - s) ^ 4 * Real.sqrt (C0 - s ^ 2) := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt J * s := by positivity
    have hsq : ((1 - s) ^ 4 * Real.sqrt (C0 - s ^ 2)) ^ 2 ≤ (Real.sqrt J * s) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hJ]
      linarith
    nlinarith
  nlinarith

/-- Exact rational parameters for the first-prime eighth-rate coupled cofactor proof. -/
theorem eighth_coupled_cofactor_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let s : ℚ := 137 / 400
    let t : ℕ := 367756575
    let J : ℚ := 77 / 1000
    let M : ℕ := n - 1000
    let C0 : ℚ := (d : ℚ) / n + (1 + J) / M
    let q : ℚ := 24339653973 / 10 ^ 12
    let dim : ℕ := 1072473701
    let nullity : ℕ := 1267123
    let m : ℕ := 847
    s * n ≤ t ∧ (t : ℚ) < s * n + 1 ∧
    n - t = 705985249 ∧
    (1 - s) ^ 8 * (C0 - s ^ 2) ≤ J * s ^ 2 ∧
    J * (C0 - s ^ 2) ≤ q ^ 2 ∧
    (n : ℚ) * (1 - (1 - s) ^ 5 + 10 / M + 5 * q) + 6 < (dim + 1 : ℚ) ∧
    M - dim = nullity ∧
    (M - 1) / (nullity - 1) = m ∧
    6 * d * M ^ 2 < 2 ^ 157 ∧
    2 * m + 5 + 72 * m < nullity + 1 ∧
    (n : ℚ) / M + ((M - 1 : ℚ) / (M - 2)) * d < t := by
  norm_num

/-- Product, quartic, and sextic side-budget checks from `probe_eighth_coupled_cofactor.py`. -/
theorem eighth_coupled_cofactor_side_budgets :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t : ℕ := 367756575
    let L : ℕ := n / 25
    let deg : ℕ := (9 * t - 1) / (d - 1)
    5 + 8 * d = n - 3 ∧
    (n - d : ℚ) / (t - d) < n ∧
    5 + 7 * d + 3 * L + deg ≤ n ∧
    4 * L + deg ≤ n ∧
    (12000 * t - 1) / d + 5 * 12000 < L ∧
    (20000 * t - 1) / d + 6 * 20000 < L ∧
    deg * ((3000 * t - 1) / (d - 1)) < L := by
  norm_num

end ProximityGap.EighthListCoupledCofactor
