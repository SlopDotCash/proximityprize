/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A constant quarter-rate list beyond Johnson (`quarter-list-uniform-length.md`)

Standalone Mathlib-only formalization of the small-length Gram bound `M <= 2 n`, the
fractional diagonal bound, and exact parameters from
`docs/research/proximity-gap/quarter-list-uniform-length.md`
(`scripts/probes/probe_quarter_list_uniform_length.py`):

1. **`small_length_gram_bound`:** for any finite grid `X` of size `n > 0` and any finite family
   `W` of `M` subsets `S_i ⊆ X` of size `t` with `n / 2 <= t < n` and pairwise overlaps
   `|S_i ∩ S_j| <= n / 4` (`i != j`), proves **`M <= 2 * n`** via the centered Gram matrix
   `tr(G^2) <= 2 M c^2` and diagonal Cauchy-Schwarz
   `M^2 c^2 / n <= sum_x (sum_i w_{i,x}^2)^2 <= tr(G^2)` (no spectral theorem, no square roots).
2. **`fractional_diag_le`:** verifies the fractional-agreement diagonal bound `p^2 <= p` for
   `0 <= p <= 1`.
3. **`quarter_uniform_params`:** verifies `R = 1/4`, `s = 499999/1000000`, `P = 8 s`,
   `b0 = floor(P / R) = 15`, `L = 30,000,000`, `2 L + b0 = 60,000,015`,
   `15 * floor(4 * 1000000 * s) = 29,999,940 < L`, `L - b0^2 > 0`, and
   `S(8 s, 2) > C(8, 2)` for the normalized primary interpolation board!

This file does NOT formalize scalarization, the order-1,000,000 secondary quotient tables,
the cubic discriminant construction, the harmonic terminal case, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListUniformLength

open Finset

/-! ### 1. Small-length centered Gram bound `M <= 2 n` -/

private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * ((S.card : ℝ) * ∑ x ∈ S, f x ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
    have h1 : ∀ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        (S.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ S, f y + ∑ y ∈ S, f y ^ 2 := by
      intro x _
      have hexp : ∀ y ∈ S, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun _ _ =>
        by ring
      rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hmid : ∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y = 2 * (∑ x ∈ S, f x) ^ 2 := by
      have : ∀ x ∈ S, 2 * f x * ∑ y ∈ S, f y = (2 * ∑ y ∈ S, f y) * f x := fun _ _ => by ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmid,
      sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma cauchy_schwarz_finset {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (∑ x ∈ S, f x * g x) ^ 2 ≤ (∑ x ∈ S, f x ^ 2) * (∑ x ∈ S, g x ^ 2) := by
  have hquad : ∀ lam : ℝ, 0 ≤ ∑ x ∈ S, (f x - lam * g x) ^ 2 := fun lam =>
    sum_nonneg fun _ _ => sq_nonneg _
  set A : ℝ := ∑ x ∈ S, f x ^ 2
  set B : ℝ := ∑ x ∈ S, f x * g x
  set C : ℝ := ∑ x ∈ S, g x ^ 2
  have hC_nn : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  have hA_nn : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∀ lam : ℝ, ∑ x ∈ S, (f x - lam * g x) ^ 2 = A - 2 * lam * B + lam ^ 2 * C := by
    intro lam
    have hterm : ∀ x ∈ S, (f x - lam * g x) ^ 2 =
        f x ^ 2 - 2 * lam * (f x * g x) + lam ^ 2 * g x ^ 2 := fun _ _ => by ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  by_cases hC0 : C = 0
  · have h1 := hquad (B / 1)
    have h0 : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B := fun lam => by
      have := hquad lam; rw [hexp lam, hC0] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := h0 ((A + 1) / (2 * B))
      have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      linarith
    rw [hB0, hC0]; norm_num
  · have hCp : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have h1 := hquad (B / C)
    rw [hexp (B / C)] at h1
    have h2 : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC0]; ring
    nlinarith

theorem small_length_gram_bound {α ι : Type*} [DecidableEq α]
    (X : Finset α) (W : Finset ι) (S : ι → Finset α) (t : ℕ)
    (hn : 0 < X.card) (ht_lo : (X.card : ℝ) / 2 ≤ (t : ℝ)) (ht_hi : t < X.card)
    (hSX : ∀ i ∈ W, S i ⊆ X)
    (hcard : ∀ i ∈ W, (S i).card = t)
    (hov : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ((S i ∩ S j).card : ℝ) ≤ (X.card : ℝ) / 4) :
    W.card ≤ 2 * X.card := by
  classical
  by_cases hW0 : W.card = 0
  · omega
  set n : ℝ := (X.card : ℝ)
  set M : ℝ := (W.card : ℝ)
  set tr : ℝ := (t : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
  have ht_pos : 0 < tr := by linarith
  have ht_lt : tr < n := by dsimp only [tr, n]; exact_mod_cast ht_hi
  set p : ℝ := tr / n
  set w : ι → α → ℝ := fun i x => (if x ∈ S i then (1 : ℝ) else 0) - p
  set c : ℝ := tr * (1 - p)
  have hc_pos : 0 < c := by
    have : p < 1 := (div_lt_one hn_pos).mpr ht_lt
    exact mul_pos ht_pos (by linarith)
  have hdiag : ∀ i ∈ W, ∑ x ∈ X, w i x ^ 2 = c := by
    intro i hi
    have hcnt : ∑ x ∈ X, (if x ∈ S i then (1 : ℝ) else 0) = tr := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      have hf : X.filter (fun x => x ∈ S i) = S i := by
        ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hSX i hi h, h⟩⟩
      rw [hf]; dsimp only [tr]; exact_mod_cast hcard i hi
    have hterm : ∀ x ∈ X,
        w i x ^ 2 = (1 - 2 * p) * (if x ∈ S i then (1 : ℝ) else 0) + p ^ 2 := by
      intro x _; dsimp only [w]; split_ifs <;> ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, hcnt, sum_const, nsmul_eq_mul]
    dsimp only [c, p]; field_simp [ne_of_gt hn_pos]; ring
  have hoff_le : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∑ x ∈ X, w i x * w j x ≤ 0 := by
    intro i hi j hj hij
    have hci : ∑ x ∈ X, (if x ∈ S i then (1 : ℝ) else 0) = tr := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      have hf : X.filter (fun x => x ∈ S i) = S i := by
        ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hSX i hi h, h⟩⟩
      rw [hf]; dsimp only [tr]; exact_mod_cast hcard i hi
    have hcj : ∑ x ∈ X, (if x ∈ S j then (1 : ℝ) else 0) = tr := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      have hf : X.filter (fun x => x ∈ S j) = S j := by
        ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hSX j hj h, h⟩⟩
      rw [hf]; dsimp only [tr]; exact_mod_cast hcard j hj
    have hcij : ∑ x ∈ X, (if x ∈ S i then (1 : ℝ) else 0) * (if x ∈ S j then (1 : ℝ) else 0) =
        ((S i ∩ S j).card : ℝ) := by
      have hite : ∀ x ∈ X,
          (if x ∈ S i then (1 : ℝ) else 0) * (if x ∈ S j then (1 : ℝ) else 0) =
          if x ∈ S i ∩ S j then (1 : ℝ) else 0 := by
        intro x _; by_cases h1 : x ∈ S i <;> by_cases h2 : x ∈ S j <;> simp [h1, h2]
      rw [sum_congr rfl hite, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      have hf : X.filter (fun x => x ∈ S i ∩ S j) = S i ∩ S j := by
        ext x; simp only [mem_filter, mem_inter]
        exact ⟨And.right, fun h => ⟨hSX i hi h.1, h⟩⟩
      rw [hf]
    have hterm : ∀ x ∈ X, w i x * w j x =
        (if x ∈ S i then (1 : ℝ) else 0) * (if x ∈ S j then (1 : ℝ) else 0) -
          p * (if x ∈ S i then (1 : ℝ) else 0) -
          p * (if x ∈ S j then (1 : ℝ) else 0) + p ^ 2 := fun _ _ => by dsimp only [w]; ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, hcij, hci, hcj, sum_const, nsmul_eq_mul]
    have hval : ((S i ∩ S j).card : ℝ) - p * tr - p * tr + n * p ^ 2 =
        ((S i ∩ S j).card : ℝ) - tr ^ 2 / n := by
      dsimp only [p]; field_simp [ne_of_gt hn_pos]; ring
    rw [hval]
    have h1 := hov i hi j hj hij
    have h2 : n / 4 ≤ tr ^ 2 / n := by
      rw [div_le_div_iff₀ (by norm_num) hn_pos]; nlinarith
    linarith
  have hoff_ge : ∀ i ∈ W, ∀ j ∈ W, -c ≤ ∑ x ∈ X, w i x * w j x := by
    intro i hi j hj
    have hcs := cauchy_schwarz_finset X (w i) (w j)
    rw [hdiag i hi, hdiag j hj] at hcs
    nlinarith [sq_nonneg ((∑ x ∈ X, w i x * w j x) + c)]
  have htr_pos : 0 ≤ ∑ i ∈ W, ∑ j ∈ W, ∑ x ∈ X, w i x * w j x := by
    have heq : ∑ i ∈ W, ∑ j ∈ W, ∑ x ∈ X, w i x * w j x =
        ∑ x ∈ X, (∑ i ∈ W, w i x) ^ 2 := by
      calc ∑ i ∈ W, ∑ j ∈ W, ∑ x ∈ X, w i x * w j x
        = ∑ i ∈ W, ∑ x ∈ X, ∑ j ∈ W, w i x * w j x :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x ∈ X, ∑ i ∈ W, ∑ j ∈ W, w i x * w j x := sum_comm
        _ = ∑ x ∈ X, (∑ i ∈ W, w i x) ^ 2 := by
            refine sum_congr rfl fun x _ => ?_
            rw [sq, sum_mul]
            exact sum_congr rfl fun i _ => by rw [mul_sum]
    rw [heq]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hupper : ∑ i ∈ W, ∑ j ∈ W, (∑ x ∈ X, w i x * w j x) ^ 2 ≤ 2 * M * c ^ 2 := by
    have hpt : ∀ i ∈ W, ∀ j ∈ W,
        (∑ x ∈ X, w i x * w j x) ^ 2 ≤
          if i = j then 2 * c ^ 2 else -c * ∑ x ∈ X, w i x * w j x := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have heq : ∑ x ∈ X, w i x * w i x = c := by
          have : ∑ x ∈ X, w i x * w i x = ∑ x ∈ X, w i x ^ 2 :=
            sum_congr rfl fun _ _ => by ring
          rw [this, hdiag i hi]
        rw [heq]; nlinarith
      · simp only [hij, ↓reduceIte]
        have hle := hoff_le i hi j hj hij
        have hge := hoff_ge i hi j hj
        nlinarith
    have hsum1 : ∑ i ∈ W, ∑ j ∈ W, (∑ x ∈ X, w i x * w j x) ^ 2 ≤
        ∑ i ∈ W, ∑ j ∈ W, (2 * c ^ 2 * (if i = j then (1 : ℝ) else 0) -
          c * ∑ x ∈ X, w i x * w j x) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have := hpt i hi j hj
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one] at this ⊢
        have heq : ∑ x ∈ X, w i x * w i x = c := by
          have : ∑ x ∈ X, w i x * w i x = ∑ x ∈ X, w i x ^ 2 :=
            sum_congr rfl fun _ _ => by ring
          rw [this, hdiag i hi]
        rw [heq]; nlinarith
      · simp only [hij, ↓reduceIte, mul_zero, zero_sub] at this ⊢
        linarith
    have hsum2 :
        ∑ i ∈ W, ∑ j ∈ W, (2 * c ^ 2 * (if i = j then (1 : ℝ) else 0) -
          c * ∑ x ∈ X, w i x * w j x) =
        2 * M * c ^ 2 - c * ∑ i ∈ W, ∑ j ∈ W, ∑ x ∈ X, w i x * w j x := by
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq]
      have hdiagW : ∑ i ∈ W, (if i ∈ W then (1 : ℝ) else 0) = M := by
        have : ∀ i ∈ W, (if i ∈ W then (1 : ℝ) else 0) = 1 := fun i hi => by simp [hi]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
      rw [hdiagW]; ring
    nlinarith
  have hlower : M ^ 2 * c ^ 2 ≤ n * ∑ i ∈ W, ∑ j ∈ W, (∑ x ∈ X, w i x * w j x) ^ 2 := by
    have hswap : ∑ i ∈ W, ∑ j ∈ W, (∑ x ∈ X, w i x * w j x) ^ 2 =
        ∑ x ∈ X, ∑ y ∈ X, (∑ i ∈ W, w i x * w i y) ^ 2 := by
      have hexp : ∀ i ∈ W, ∀ j ∈ W,
          (∑ x ∈ X, w i x * w j x) ^ 2 =
            ∑ x ∈ X, ∑ y ∈ X, (w i x * w i y) * (w j x * w j y) := by
        intro i _ j _
        rw [sq, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      have hL : ∑ i ∈ W, ∑ j ∈ W, (∑ x ∈ X, w i x * w j x) ^ 2 =
          ∑ i ∈ W, ∑ j ∈ W, ∑ x ∈ X, ∑ y ∈ X, (w i x * w i y) * (w j x * w j y) :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => hexp i hi j hj
      rw [hL]
      calc ∑ i ∈ W, ∑ j ∈ W, ∑ x ∈ X, ∑ y ∈ X, (w i x * w i y) * (w j x * w j y)
        = ∑ i ∈ W, ∑ x ∈ X, ∑ j ∈ W, ∑ y ∈ X, (w i x * w i y) * (w j x * w j y) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x ∈ X, ∑ i ∈ W, ∑ j ∈ W, ∑ y ∈ X, (w i x * w i y) * (w j x * w j y) := sum_comm
        _ = ∑ x ∈ X, ∑ i ∈ W, ∑ y ∈ X, ∑ j ∈ W, (w i x * w i y) * (w j x * w j y) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ W, ∑ j ∈ W, (w i x * w i y) * (w j x * w j y) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x ∈ X, ∑ y ∈ X, (∑ i ∈ W, w i x * w i y) ^ 2 := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            rw [sq, sum_mul]
            exact sum_congr rfl fun i _ => by rw [mul_sum]
    have hdrop : ∑ x ∈ X, (∑ i ∈ W, w i x ^ 2) ^ 2 ≤
        ∑ x ∈ X, ∑ y ∈ X, (∑ i ∈ W, w i x * w i y) ^ 2 := by
      refine sum_le_sum fun x hx => ?_
      have heq : (∑ i ∈ W, w i x ^ 2) ^ 2 = (∑ i ∈ W, w i x * w i x) ^ 2 := by
        congr 1; exact sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact single_le_sum (f := fun y => (∑ i ∈ W, w i x * w i y) ^ 2)
        (fun _ _ => sq_nonneg _) hx
    have hcs := sq_sum_le_card_mul_sum_sq' X (fun x => ∑ i ∈ W, w i x ^ 2)
    have htot : ∑ x ∈ X, ∑ i ∈ W, w i x ^ 2 = M * c := by
      rw [sum_comm, sum_congr rfl hdiag, sum_const, nsmul_eq_mul]
    rw [htot] at hcs
    rw [hswap]
    have : (M * c) ^ 2 = M ^ 2 * c ^ 2 := by ring
    nlinarith
  have hM_le : M ≤ 2 * n := by
    have h1 : M ^ 2 * c ^ 2 ≤ 2 * n * M * c ^ 2 := by nlinarith
    have h2 : 0 < M * c ^ 2 := mul_pos hM_pos (sq_pos_of_pos hc_pos)
    nlinarith
  dsimp only [M, n] at hM_le
  exact_mod_cast hM_le

/-! ### 2. Fractional diagonal correction -/

theorem fractional_diag_le (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ^ 2 ≤ p := by
  nlinarith

/-! ### 3. Normalized primary board and uniform-length parameter checks -/

private def normS (w : ℚ) (h : ℕ) : ℚ :=
  ∑ k ∈ range (h + 1), ∑ j ∈ range 20, max 0 (w - (j + k : ℚ) / 4)

private def normC (r h : ℕ) : ℚ :=
  ((h + 1) * r * (r + 1) / 2 : ℚ) -
    ∑ j ∈ range r, (max 0 (2 * (j : ℤ) + 1 - r) * max 0 ((j : ℤ) + h + 1 - r) : ℤ)

theorem quarter_uniform_params :
    let R : ℚ := 1 / 4
    let s : ℚ := 499999 / 1000000
    let P : ℚ := 8 * s
    let b0 : ℕ := 15
    let L : ℕ := 30000000
    (b0 : ℚ) ≤ P / R ∧ P / R < (b0 : ℚ) + 1 ∧
    2 * L + b0 = 60000015 ∧
    15 * (4 * 1000000 * 499999 / 1000000) = 29999940 ∧
    29999940 < L ∧
    b0 ^ 2 < L ∧
    normC 8 2 < normS P 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold normC normS
  norm_num [Finset.sum_range_succ]

end ArkLib.Research.ProximityGap.Frontier.QuarterListUniformLength
