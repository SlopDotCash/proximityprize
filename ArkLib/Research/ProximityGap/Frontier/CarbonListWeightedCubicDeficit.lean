/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.SupportDeficitMatrix

/-!
# Weighted Cubic-Matrix Deficit Bounds and Production List Floors at Budget `2n`

This module formalizes in kernel-checked Lean the normalized cubic-matrix refinement of the
agreement-support fourth-moment method (`docs/research/proximity-gap/spectral-deficit-list.md`,
§"Controlling large deficits by the cubic matrix") together with the quarter-rate low-overlap pair
extraction theorem at `536,870,914` errors.

## Main Results

1. **Normalized Cubic-Matrix Entrywise Fourth-Moment Bound (`weighted_fourth_matrix_bound`)**:
   For any symmetric nonnegative zero-diagonal matrix `D : Matrix ι ι ℝ` (`m = |ι|`) with entry cap
   `D i j ≤ cap < 1`, rank condition `2 * (1 - D).rank ≤ m`, and quadratic form
   `form D x ≤ ∑ x_i^2 + eps * (∑ x_i)^2` (`L = 1 + m * eps`, `C = (L - 1) * (L + 1)^2`),
   defining the row-normalized weight matrix `W i j = D i j ^ 3 / max 1 (max r_i r_j)`
   (`r_i = ∑_k D i k ^ 2`) yields row sums `≤ cap`, quadratic form `|form W x| ≤ cap ‖x‖^2`,
   returning `3`-walk bound `(D^3) i j ≥ D i j (r_i + r_j - D i j ^ 2)`, eigenbasis Schur–Jensen
   bound `∑_i max 0 (1 - r_i) ≤ ∑_l max 0 (1 - e_l^2)`, and the square-root-free polynomial
   certificate inequality: for every `R ≥ 0` with `C * (m - 1 + L) ≤ R ^ 2`,
   `(1 - cap^2) * m ≤ (1 - cap^2) * (2 * L * (L - 1) * (L + 1)^2) +`
   `cap * (L * (L^2 - 1) + C + R) + cap^2 * (R + L^2 - 1)`.

2. **Upgraded All-Field, All-Domain, All-Width Production Bounds (`production_weighted_at_errors`
   and `second_prime_upgraded_four_rates`)**:
   At length `n = 2^30 = 1,073,741,824` and closed-ball budget `2n = 2,147,483,648`, upgrades the
   kernel-checked `Code.Lambda` safety bounds of `SupportDeficitMatrix.production_at_errors`
   (`694,116,789` and `805,306,402`) at **rate `1/8`** to **`694,116,790`** and **`694,116,791`**
   errors (`+29` past strict Johnson) and at **rate `1/16`** to **`805,306,403`** errors (`+33` past
   strict Johnson), over every field, every injective domain, and every interleaving width, plus
   downward monotonicity to all smaller integer error counts (`atErrors_mono`). The rate-`1/2`
   entry is reused unchanged from `SupportDeficitMatrix` (`314,491,712`).
   These are the kernel-checked forms of the written floors `694,116,792` and `805,306,404` of
   `spectral-deficit-list.md`. They no longer move the benchmark table: the current list floors in
   `full-prize-review.md` (`709,206,475` at rate `1/8` on the second prime, `819,801,883` at rate
   `1/16`) are higher and rest on written arguments with exact verifiers, not on this module.

3. **Quarter-Rate Low-Overlap Pair Theorem (`quarter_over_budget_forces_low_overlap_pair`)**:
   At `n = 2^30`, `k = 2^28`, and `536,870,914` errors (`t = 536,870,910` agreements), any family of
   `2n + 1` pairwise `≤ (k - 1)`-overlapping `t`-sets must contain two distinct sets meeting in at
   most `900` coordinates and covering at least `1,073,740,920 = n - 904` coordinates.
-/

set_option autoImplicit false

namespace ProximityGap.CarbonListWeightedCubicDeficit

open Matrix Finset ProximityGap.SupportDeficitMatrix

section MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cube_apply (D : Matrix ι ι ℝ) (i j : ι) :
    (D ^ 3) i j = ∑ a, ∑ b, D i a * D a b * D b j := by
  rw [show D ^ 3 = D * D * D by noncomm_ring]
  simp only [Matrix.mul_apply, sum_mul]
  exact sum_comm

private lemma cube_entry_ge_returning_walks {D : Matrix ι ι ℝ}
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0)
    (hpos : ∀ i j, 0 ≤ D i j) (i j : ι) :
    D i j * ((∑ a, D i a ^ 2) + (∑ b, D j b ^ 2) - D i j ^ 2) ≤ (D ^ 3) i j := by
  rw [cube_apply]
  by_cases hij : i = j
  · subst j
    rw [hdiag i, zero_mul]
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hpos i a) (hpos a b)) (hpos b i)
  · have hpt (a b : ι) :
        (if i = b then D i a * D a b * D b j else 0) +
          (if j = a ∧ i ≠ b then D i a * D a b * D b j else 0) ≤
          D i a * D a b * D b j := by
      by_cases hbi : i = b <;> by_cases haj : j = a
      · simp only [hbi, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero, le_rfl]
      · simp only [hbi, ↓reduceIte, haj, false_and, add_zero, le_rfl]
      · simp only [hbi, ↓reduceIte, haj, ne_eq, not_false_eq_true, and_self, zero_add, le_rfl]
      · simp only [hbi, ↓reduceIte, haj, false_and, add_zero]
        exact mul_nonneg (mul_nonneg (hpos i a) (hpos a b)) (hpos b j)
    have hsum := sum_le_sum (s := (univ : Finset ι)) fun a _ =>
      sum_le_sum (s := (univ : Finset ι)) fun b _ => hpt a b
    simp only [sum_add_distrib] at hsum
    have hs1 : (∑ a, ∑ b, if i = b then D i a * D a b * D b j else 0) =
        D i j * ∑ a, D i a ^ 2 := by
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hsym a i]
      ring
    have hs2_split (a b : ι) :
        (if j = a ∧ i ≠ b then D i a * D a b * D b j else 0) =
          (if j = a then D i a * D a b * D b j else 0) -
            (if j = a then (if i = b then D i a * D a b * D b j else 0) else 0) := by
      by_cases haj : j = a <;> by_cases hbi : i = b <;> simp [haj, hbi]
    have hs2 : (∑ a, ∑ b, if j = a ∧ i ≠ b then D i a * D a b * D b j else 0) =
        D i j * ∑ b, D j b ^ 2 - D i j ^ 3 := by
      have e1 : (∑ a, ∑ b, if j = a then D i a * D a b * D b j else 0) =
          D i j * ∑ b, D j b ^ 2 := by
        rw [Finset.sum_eq_single j (fun a _ ha => by simp [Ne.symm ha])
          (fun h => absurd (mem_univ j) h)]
        simp only [↓reduceIte]
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [hsym b j]
        ring
      have e2 : (∑ a, ∑ b, if j = a then (if i = b then D i a * D a b * D b j else 0) else 0) =
          D i j ^ 3 := by
        rw [Finset.sum_eq_single j (fun a _ ha => by simp [Ne.symm ha])
          (fun h => absurd (mem_univ j) h)]
        simp only [↓reduceIte, sum_ite_eq, mem_univ]
        rw [hsym j i]
        ring
      calc
        (∑ a, ∑ b, if j = a ∧ i ≠ b then D i a * D a b * D b j else 0) =
            (∑ a, ∑ b, if j = a then D i a * D a b * D b j else 0) -
              ∑ a, ∑ b, if j = a then (if i = b then D i a * D a b * D b j else 0) else 0 := by
          simp only [hs2_split, sum_sub_distrib]
        _ = D i j * ∑ b, D j b ^ 2 - D i j ^ 3 := by rw [e1, e2]
    rw [hs1, hs2] at hsum
    linarith [show D i j * ((∑ a, D i a ^ 2) + (∑ b, D j b ^ 2) - D i j ^ 2) =
      D i j * ∑ a, D i a ^ 2 + (D i j * ∑ b, D j b ^ 2 - D i j ^ 3) by ring]

omit [Fintype ι] [DecidableEq ι] in
private lemma normalized_defect_mul_le (ri rj v : ℝ) (hv : 0 ≤ v) :
    (1 - v - max 0 (1 - ri) - max 0 (1 - rj)) * max 1 (max ri rj) ≤
      ri + rj - 1 - v := by
  rcases le_total ri 1 with hri | hri <;> rcases le_total rj 1 with hrj | hrj
  · have hm : max 1 (max ri rj) = 1 := max_eq_left (max_le hri hrj)
    have hbi : max 0 (1 - ri) = 1 - ri := max_eq_right (by linarith)
    have hbj : max 0 (1 - rj) = 1 - rj := max_eq_right (by linarith)
    rw [hm, hbi, hbj]
    linarith
  · have hm : max 1 (max ri rj) = rj := by
      rw [max_eq_right (hri.trans hrj), max_eq_right hrj]
    have hbi : max 0 (1 - ri) = 1 - ri := max_eq_right (by linarith)
    have hbj : max 0 (1 - rj) = 0 := max_eq_left (by linarith)
    rw [hm, hbi, hbj]
    nlinarith
  · have hm : max 1 (max ri rj) = ri := by
      rw [max_eq_left (hrj.trans hri), max_eq_right hri]
    have hbi : max 0 (1 - ri) = 0 := max_eq_left (by linarith)
    have hbj : max 0 (1 - rj) = 1 - rj := max_eq_right (by linarith)
    rw [hm, hbi, hbj]
    nlinarith
  · rcases le_total ri rj with hle | hle
    · have hm : max 1 (max ri rj) = rj := by
        rw [max_eq_right hle, max_eq_right hrj]
      have hbi : max 0 (1 - ri) = 0 := max_eq_left (by linarith)
      have hbj : max 0 (1 - rj) = 0 := max_eq_left (by linarith)
      rw [hm, hbi, hbj]
      nlinarith
    · have hm : max 1 (max ri rj) = ri := by
        rw [max_eq_left hle, max_eq_right hri]
      have hbi : max 0 (1 - ri) = 0 := max_eq_left (by linarith)
      have hbj : max 0 (1 - rj) = 0 := max_eq_left (by linarith)
      rw [hm, hbi, hbj]
      nlinarith

omit [DecidableEq ι] in
private lemma abs_form_le_of_row_sum {W : Matrix ι ι ℝ} {cap : ℝ}
    (hsym : ∀ i j, W i j = W j i) (hpos : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j ≤ cap) (x : ι → ℝ) :
    |form W x| ≤ cap * ∑ i, x i ^ 2 := by
  have habs : |form W x| ≤ ∑ i, ∑ j, |x i * W i j * x j| := by
    unfold form
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
  have hpt (i j : ι) :
      2 * |x i * W i j * x j| ≤ (x i ^ 2 + x j ^ 2) * W i j := by
    have hmul : |x i * W i j * x j| = (|x i| * |x j|) * W i j := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hpos i j)]
      ring
    rw [hmul]
    have h2 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (hpos i j)]
  have hsum2 := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun j _ => hpt i j
  simp only [ ← mul_sum] at hsum2
  have hsplit : (∑ i, ∑ j, (x i ^ 2 + x j ^ 2) * W i j) =
      (∑ i, x i ^ 2 * ∑ j, W i j) + ∑ j, x j ^ 2 * ∑ i, W j i := by
    calc
      _ = (∑ i, ∑ j, x i ^ 2 * W i j) + ∑ i, ∑ j, x j ^ 2 * W i j := by
        simp only [add_mul, sum_add_distrib]
      _ = (∑ i, x i ^ 2 * ∑ j, W i j) + ∑ j, ∑ i, x j ^ 2 * W i j := by
        congr 1
        · exact sum_congr rfl fun i _ => (mul_sum univ _ _).symm
        · exact sum_comm
      _ = _ := by
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => hsym i j
  have hrow_sum : (∑ i, x i ^ 2 * ∑ j, W i j) ≤ cap * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (x i), hrow i]
  linarith

private theorem trace_pow_eq {D : Matrix ι ι ℝ} (hD : D.IsHermitian) (k : ℕ) :
    (D ^ k).trace = ∑ i, (hD.eigenvalues i) ^ k := by
  conv_lhs =>
    rw [hD.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem trace_squared_le_rank_mul {D : Matrix ι ι ℝ} (hD : D.IsHermitian) :
    D.trace ^ 2 ≤ D.rank * (D ^ 2).trace := by
  let f := hD.eigenvalues
  let T := univ.filter (fun i => f i ≠ 0)
  have hz (k : ℕ) (hk : 0 < k) : ∑ i ∈ T, f i ^ k = ∑ i, f i ^ k := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h : f i = 0 := by simpa [T] using hi
    simp [h, Nat.ne_of_gt hk]
  have hcount : T.card = D.rank := by
    rw [hD.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h := sum_mul_sq_le_sq_mul_sq T (fun _ : ι => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcount] at h
  have h1 := hz 1 (by decide)
  simp only [pow_one] at h1
  rw [h1, hz 2 (by decide)] at h
  simpa [hD.trace_eq_sum_eigenvalues, trace_pow_eq hD, f] using h

private theorem col_squares {D : Matrix ι ι ℝ} (hD : D.IsHermitian) (l : ι) :
    ∑ i, (hD.eigenvectorBasis l i) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M l l)
    (Unitary.coe_star_mul_self hD.eigenvectorUnitary)
  simpa [Matrix.mul_apply, Matrix.star_apply, hD.eigenvectorUnitary_apply, pow_two] using h

private theorem row_squares {D : Matrix ι ι ℝ} (hD : D.IsHermitian) (i : ι) :
    ∑ l, (hD.eigenvectorBasis l i) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M i i)
    (Unitary.coe_mul_star_self hD.eigenvectorUnitary)
  simpa [Matrix.mul_apply, Matrix.star_apply, hD.eigenvectorUnitary_apply, pow_two] using h

private theorem basis_coord_sum {D : Matrix ι ι ℝ} (hD : D.IsHermitian) :
    ∑ i, (∑ j, hD.eigenvectorBasis i j) ^ 2 = Fintype.card ι := by
  let U := (hD.eigenvectorUnitary : Matrix ι ι ℝ)
  have hr (i j : ι) : ∑ k, U i k * U j k = if i = j then 1 else 0 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j)
      (Unitary.coe_mul_star_self hD.eigenvectorUnitary)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  change (∑ i, (∑ j, U j i) ^ 2) = _
  calc
    _ = ∑ i, ∑ j, ∑ k, U j i * U k i := by simp only [pow_two, sum_mul_sum]
    _ = ∑ j, ∑ i, ∑ k, U j i * U k i := sum_comm
    _ = ∑ j, ∑ k, ∑ i, U j i * U k i := sum_congr rfl fun j _ => sum_comm
    _ = _ := by simp [hr]

private lemma pow_entry_eq_sum_eigenvalues {D : Matrix ι ι ℝ} (hD : D.IsHermitian)
    (k : ℕ) (i j : ι) :
    (D ^ k) i j =
      ∑ l, (hD.eigenvalues l) ^ k * hD.eigenvectorBasis l i * hD.eigenvectorBasis l j := by
  have hspec : D ^ k =
      (hD.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun l => (hD.eigenvalues l) ^ k) *
        star (hD.eigenvectorUnitary : Matrix ι ι ℝ) := by
    conv_lhs =>
      rw [hD.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow]
    rfl
  rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
    mul_ite, mul_zero, hD.eigenvectorUnitary_apply]
  refine sum_congr rfl fun l _ => ?_
  have hinner : (∑ x, if x = l then hD.eigenvectorBasis x i * (hD.eigenvalues x) ^ k else 0) =
      hD.eigenvectorBasis l i * (hD.eigenvalues l) ^ k := by
    simp
  rw [hinner]
  ring

omit [DecidableEq ι] in
private lemma abs_form_le_nonneg {D : Matrix ι ι ℝ} (hD : ∀ i j, 0 ≤ D i j) (x : ι → ℝ) :
    |form D x| ≤ form D (fun i => |x i|) := by
  unfold form
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  simpa only [abs_mul, abs_of_nonneg (hD i _)] using
    (abs_sum_le_sum_abs (fun j : ι => x i * D i j * x j) univ)

omit [DecidableEq ι] in
private lemma sum_sq_cauchy_univ (x : ι → ℝ) :
    (∑ i, x i) ^ 2 ≤ Fintype.card ι * ∑ i, (x i) ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) x

private lemma form_eigenvector {D : Matrix ι ι ℝ} (hD : D.IsHermitian) (i : ι) :
    form D (hD.eigenvectorBasis i) = hD.eigenvalues i := by
  conv_rhs => rw [hD.eigenvalues_eq i]
  simp [form, dotProduct, Matrix.mulVec, mul_sum, mul_assoc]

private lemma trace_two_sym {D : Matrix ι ι ℝ} (hD : ∀ i j, D i j = D j i) :
    (D ^ 2).trace = ∑ i, ∑ j, D i j ^ 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hD j i]

private lemma trace_four_sym {D : Matrix ι ι ℝ} (hD : ∀ i j, D i j = D j i) :
    (D ^ 4).trace = ∑ i, ∑ j, (∑ k, D i k * D j k) ^ 2 := by
  have hM (i j : ι) : (D ^ 2) i j = ∑ k, D i k * D j k := by
    simp only [pow_two, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [hD k j]
  have hsym (i j : ι) : (D ^ 2) i j = (D ^ 2) j i := by
    simp only [hM]
    exact sum_congr rfl fun k _ => mul_comm ..
  rw [show 4 = 2 * 2 by decide, pow_mul, trace_two_sym hsym]
  simp only [hM]

omit [Fintype ι] [DecidableEq ι] in
private lemma weighted_cauchy_schwarz (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, a i * b i ^ 2) := by
  have hdiff : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i * a j * (b i - b j) ^ 2 :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have hid : (∑ i ∈ S, ∑ j ∈ S, a i * a j * (b i - b j) ^ 2) =
      2 * ((∑ i ∈ S, a i) * (∑ j ∈ S, a j * b j ^ 2) - (∑ i ∈ S, a i * b i) ^ 2) := by
    have hexp (i j : ι) :
        a i * a j * (b i - b j) ^ 2 =
          a i * (a j * b j ^ 2) + (a i * b i ^ 2) * a j - (2 * (a i * b i)) * (a j * b j) := by
      ring
    simp only [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

omit [DecidableEq ι] in
private lemma sum_filter_le_univ_of_nonneg (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ univ.filter p, f i ≤ ∑ i, f i := by
  have hpart := sum_filter_add_sum_filter_not (s := (univ : Finset ι)) p f
  have hrem : 0 ≤ ∑ i ∈ univ.filter (fun i => ¬ p i), f i :=
    sum_nonneg fun i _ => hf i
  linarith

omit [DecidableEq ι] in
private lemma spectral_fourth_upper_weighted (e z : ι → ℝ) (eps L : ℝ)
    (heps : 0 ≤ eps) (hL : 1 ≤ L) (hz : ∀ i, 0 ≤ z i)
    (hsum : eps * ∑ i, z i = L - 1)
    (hrange : ∀ i, |e i| ≤ L) (hdiag : ∀ i, e i - 1 ≤ eps * z i)
    (hcubic : ∑ i, (1 - e i) * (1 + e i) ^ 2 ≤ 0) :
    ∑ i, (e i ^ 2 - 1) ^ 2 ≤ 2 * L * (L - 1) * (L + 1) ^ 2 := by
  have hterm (i : ι) : (e i ^ 2 - 1) ^ 2 ≤
      (L + 1) * ((1 - e i) * (1 + e i) ^ 2) + (eps * z i) * (2 * L * (L + 1) ^ 2) := by
    have h1 := (abs_le.mp (hrange i)).1
    have h2 := (abs_le.mp (hrange i)).2
    have hsq : (1 + e i) ^ 2 ≤ (L + 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ L + e i + 2 by linarith)]
    have hnon : 0 ≤ (L + e i) * (1 + e i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hle : (L + e i) * (1 + e i) ^ 2 ≤ 2 * L * (L + 1) ^ 2 :=
      mul_le_mul (by linarith) hsq (sq_nonneg _) (by linarith)
    have h := (mul_le_mul_of_nonneg_right (hdiag i) hnon).trans
      (mul_le_mul_of_nonneg_left hle (mul_nonneg heps (hz i)))
    nlinarith only [h]
  have h := sum_le_sum (s := (univ : Finset ι)) fun i _ => hterm i
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L + 1 by linarith) hcubic
  rw [hsum] at h
  nlinarith only [h, hh]

omit [DecidableEq ι] in
private lemma spectral_cubic_and_defect_bounds (e z : ι → ℝ) (eps L R : ℝ)
    (heps : 0 ≤ eps) (hL : 1 ≤ L) (hR : 0 ≤ R) (hz : ∀ i, 0 ≤ z i)
    (hsum : eps * ∑ i, z i = L - 1)
    (hrange : ∀ i, |e i| ≤ L) (hdiag : ∀ i, e i - 1 ≤ eps * z i)
    (htr1 : ∑ i, e i = 0)
    (htr2 : (Fintype.card ι : ℝ) ≤ ∑ i, e i ^ 2)
    (hcubic : ∑ i, (1 - e i) * (1 + e i) ^ 2 ≤ 0)
    (hRsq : ((L - 1) * (L + 1) ^ 2) * ((Fintype.card ι : ℝ) - 1 + L) ≤ R ^ 2) :
    let C := (L - 1) * (L + 1) ^ 2
    (∑ i, |e i ^ 3 - e i| ≤ L * (L ^ 2 - 1) + C + R) ∧
      (2 * ∑ i, max 0 (1 - e i ^ 2) ≤ R + (L ^ 2 - 1)) := by
  classical
  let m : ℝ := Fintype.card ι
  let C := (L - 1) * (L + 1) ^ 2
  let S_le := univ.filter (fun i : ι => e i ≤ 1)
  let S_gt := univ.filter (fun i : ι => ¬ e i ≤ 1)
  have hS_gt_eq (f : ι → ℝ) :
      (∑ i ∈ univ.filter (fun i => ¬ e i ≤ 1), f i) = ∑ i ∈ S_gt, f i := rfl
  have heps_sum : ∑ i, eps * z i = L - 1 := by rw [← mul_sum, hsum]
  have heps_nonneg (i : ι) : 0 ≤ eps * z i := mul_nonneg heps (hz i)
  have hgt_sub : ∑ i ∈ S_gt, (e i - 1) ≤ L - 1 := by
    calc
      ∑ i ∈ S_gt, (e i - 1) ≤ ∑ i ∈ S_gt, (eps * z i) :=
        sum_le_sum fun i _ => hdiag i
      _ ≤ ∑ i, (eps * z i) := sum_filter_le_univ_of_nonneg _ _ heps_nonneg
      _ = L - 1 := heps_sum
  have hle_lin : ∑ i ∈ S_le, (1 - e i) ≤ m - 1 + L := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset ι))
      (fun i => e i ≤ 1) (fun i => 1 - e i)
    rw [hS_gt_eq] at hsplit
    have htot : (∑ i : ι, (1 - e i)) = m := by
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, htr1, sub_zero, m]
    have hneg : ∑ i ∈ S_gt, (1 - e i) = - ∑ i ∈ S_gt, (e i - 1) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hgt_cub : ∑ i ∈ S_gt, (e i - 1) * (1 + e i) ^ 2 ≤ C := by
    have hpt : ∀ i ∈ S_gt, (e i - 1) * (1 + e i) ^ 2 ≤ (eps * z i) * (L + 1) ^ 2 := by
      intro i hi
      have hgt1 : 1 < e i := not_le.mp (mem_filter.mp hi).2
      have hleL : e i ≤ L := (abs_le.mp (hrange i)).2
      have hsq : (1 + e i) ^ 2 ≤ (L + 1) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hleL) (show 0 ≤ L + e i + 2 by linarith)]
      exact (mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (heps_nonneg i))
    calc
      ∑ i ∈ S_gt, (e i - 1) * (1 + e i) ^ 2 ≤ ∑ i ∈ S_gt, (eps * z i) * (L + 1) ^ 2 :=
        sum_le_sum hpt
      _ ≤ ∑ i, (eps * z i) * (L + 1) ^ 2 :=
        sum_filter_le_univ_of_nonneg _ _ (fun i => mul_nonneg (heps_nonneg i) (sq_nonneg _))
      _ = C := by
        rw [← sum_mul, heps_sum]
  have hle_cub : ∑ i ∈ S_le, (1 - e i) * (1 + e i) ^ 2 ≤ C := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset ι))
      (fun i => e i ≤ 1) (fun i => (1 - e i) * (1 + e i) ^ 2)
    rw [hS_gt_eq] at hsplit
    have hneg : ∑ i ∈ S_gt, (1 - e i) * (1 + e i) ^ 2 =
        - ∑ i ∈ S_gt, (e i - 1) * (1 + e i) ^ 2 := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hcs := weighted_cauchy_schwarz S_le (fun i => 1 - e i) (fun i => |1 + e i|)
    (fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2)
  have hcs_lhs : (∑ i ∈ S_le, (1 - e i) * |1 + e i|) = ∑ i ∈ S_le, |1 - e i ^ 2| := by
    refine sum_congr rfl fun i hi => ?_
    have h1 : 0 ≤ 1 - e i := sub_nonneg.mpr (mem_filter.mp hi).2
    rw [show 1 - e i ^ 2 = (1 - e i) * (1 + e i) by ring, abs_mul, abs_of_nonneg h1]
  have hcs_rhs : (∑ i ∈ S_le, (1 - e i) * |1 + e i| ^ 2) =
      ∑ i ∈ S_le, (1 - e i) * (1 + e i) ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sq_abs]
  rw [hcs_lhs, hcs_rhs] at hcs
  have hlin_nn : 0 ≤ ∑ i ∈ S_le, (1 - e i) :=
    sum_nonneg fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2
  have hcub_nn : 0 ≤ ∑ i ∈ S_le, (1 - e i) * (1 + e i) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (mem_filter.mp hi).2) (sq_nonneg _)
  have hC_nn : 0 ≤ C := mul_nonneg (by linarith) (sq_nonneg _)
  have habs_sq : (∑ i ∈ S_le, |1 - e i ^ 2|) ^ 2 ≤ R ^ 2 := by
    have hprod : (∑ i ∈ S_le, (1 - e i)) * (∑ i ∈ S_le, (1 - e i) * (1 + e i) ^ 2) ≤
        (m - 1 + L) * C :=
      mul_le_mul hle_lin hle_cub hcub_nn (by linarith)
    have hcomm : (m - 1 + L) * C = C * (m - 1 + L) := mul_comm _ _
    exact hcs.trans ((hprod.trans_eq hcomm).trans hRsq)
  have habs_le_R : ∑ i ∈ S_le, |1 - e i ^ 2| ≤ R := by
    have hnn : 0 ≤ ∑ i ∈ S_le, |1 - e i ^ 2| := sum_nonneg fun _ _ => abs_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 0 ≤ R + ∑ i ∈ S_le, |1 - e i ^ 2| by linarith))
      (show 0 ≤ R + ∑ i ∈ S_le, |1 - e i ^ 2| by linarith)]
  have hle_abs_cub : ∑ i ∈ S_le, |e i ^ 3 - e i| ≤ C + R := by
    have hpt : ∀ i ∈ S_le, |e i ^ 3 - e i| ≤ (1 - e i) * (1 + e i) ^ 2 + |1 - e i ^ 2| := by
      intro i hi
      have hei : e i ≤ 1 := (mem_filter.mp hi).2
      by_cases hneg1 : -1 ≤ e i
      · have h1m : 0 ≤ 1 - e i ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hei) (show 0 ≤ 1 + e i by linarith)]
        have habs_ei : |e i| ≤ 1 := abs_le.mpr ⟨hneg1, hei⟩
        rw [show e i ^ 3 - e i = (-e i) * (1 - e i ^ 2) by ring, abs_mul, abs_neg,
          abs_of_nonneg h1m]
        have hmul : |e i| * (1 - e i ^ 2) ≤ 1 * (1 - e i ^ 2) :=
          mul_le_mul_of_nonneg_right habs_ei h1m
        have hc_nn : 0 ≤ (1 - e i) * (1 + e i) ^ 2 :=
          mul_nonneg (sub_nonneg.mpr hei) (sq_nonneg _)
        linarith
      · push Not at hneg1
        have h1m : 1 - e i ^ 2 ≤ 0 := by
          nlinarith [mul_nonneg (show 0 ≤ -1 - e i by linarith) (show 0 ≤ 1 - e i by linarith)]
        have hc3 : e i ^ 3 - e i ≤ 0 := by
          rw [show e i ^ 3 - e i = e i * (e i ^ 2 - 1) by ring]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [abs_of_nonpos hc3, abs_of_nonpos h1m]
        linarith [show -(e i ^ 3 - e i) = (1 - e i) * (1 + e i) ^ 2 + -(1 - e i ^ 2) by ring]
    calc
      ∑ i ∈ S_le, |e i ^ 3 - e i| ≤
          ∑ i ∈ S_le, ((1 - e i) * (1 + e i) ^ 2 + |1 - e i ^ 2|) := sum_le_sum hpt
      _ = (∑ i ∈ S_le, (1 - e i) * (1 + e i) ^ 2) + ∑ i ∈ S_le, |1 - e i ^ 2| := sum_add_distrib
      _ ≤ C + R := add_le_add hle_cub habs_le_R
  have hgt_abs_cub : ∑ i ∈ S_gt, |e i ^ 3 - e i| ≤ L * (L ^ 2 - 1) := by
    have hpt : ∀ i ∈ S_gt, |e i ^ 3 - e i| ≤ (eps * z i) * (L * (L + 1)) := by
      intro i hi
      have hgt1 : 1 < e i := not_le.mp (mem_filter.mp hi).2
      have hleL : e i ≤ L := (abs_le.mp (hrange i)).2
      have hpos3 : 0 ≤ e i ^ 3 - e i := by
        rw [show e i ^ 3 - e i = (e i - 1) * (e i * (e i + 1)) by ring]
        exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      rw [abs_of_nonneg hpos3, show e i ^ 3 - e i = (e i - 1) * (e i * (e i + 1)) by ring]
      have hprodL : e i * (e i + 1) ≤ L * (L + 1) :=
        mul_le_mul hleL (by linarith) (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right (hdiag i)
        (mul_nonneg (by linarith) (by linarith))).trans
        (mul_le_mul_of_nonneg_left hprodL (heps_nonneg i))
    calc
      ∑ i ∈ S_gt, |e i ^ 3 - e i| ≤ ∑ i ∈ S_gt, (eps * z i) * (L * (L + 1)) := sum_le_sum hpt
      _ ≤ ∑ i, (eps * z i) * (L * (L + 1)) :=
        sum_filter_le_univ_of_nonneg _ _
          (fun i => mul_nonneg (heps_nonneg i) (by nlinarith))
      _ = L * (L ^ 2 - 1) := by
        rw [← sum_mul, heps_sum]
        ring
  have hcub_all : ∑ i, |e i ^ 3 - e i| ≤ L * (L ^ 2 - 1) + C + R := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset ι))
      (fun i => e i ≤ 1) (fun i => |e i ^ 3 - e i|)
    rw [hS_gt_eq] at hsplit
    linarith
  have hgt_sq : ∑ i ∈ S_gt, (e i ^ 2 - 1) ≤ L ^ 2 - 1 := by
    have hpt : ∀ i ∈ S_gt, e i ^ 2 - 1 ≤ (eps * z i) * (L + 1) := by
      intro i hi
      have hgt1 : 1 < e i := not_le.mp (mem_filter.mp hi).2
      have hleL : e i ≤ L := (abs_le.mp (hrange i)).2
      rw [show e i ^ 2 - 1 = (e i - 1) * (e i + 1) by ring]
      exact (mul_le_mul_of_nonneg_right (hdiag i) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (heps_nonneg i))
    calc
      ∑ i ∈ S_gt, (e i ^ 2 - 1) ≤ ∑ i ∈ S_gt, (eps * z i) * (L + 1) := sum_le_sum hpt
      _ ≤ ∑ i, (eps * z i) * (L + 1) :=
        sum_filter_le_univ_of_nonneg _ _ (fun i => mul_nonneg (heps_nonneg i) (by linarith))
      _ = L ^ 2 - 1 := by
        rw [← sum_mul, heps_sum]
        ring
  have hle_sq : ∑ i ∈ S_le, (1 - e i ^ 2) ≤ L ^ 2 - 1 := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset ι))
      (fun i => e i ≤ 1) (fun i => 1 - e i ^ 2)
    rw [hS_gt_eq] at hsplit
    have htot : ∑ i : ι, (1 - e i ^ 2) ≤ 0 := by
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      linarith
    have hneg : ∑ i ∈ S_gt, (1 - e i ^ 2) = - ∑ i ∈ S_gt, (e i ^ 2 - 1) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hmax_all : 2 * ∑ i, max 0 (1 - e i ^ 2) ≤ R + (L ^ 2 - 1) := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset ι))
      (fun i => e i ≤ 1) (fun i => max 0 (1 - e i ^ 2))
    rw [hS_gt_eq] at hsplit
    have hgt_zero : ∑ i ∈ S_gt, max 0 (1 - e i ^ 2) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hgt1 : 1 < e i := not_le.mp (mem_filter.mp hi).2
      exact max_eq_left (by nlinarith)
    have hle_max : 2 * ∑ i ∈ S_le, max 0 (1 - e i ^ 2) =
        (∑ i ∈ S_le, |1 - e i ^ 2|) + ∑ i ∈ S_le, (1 - e i ^ 2) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total 0 (1 - e i ^ 2) with hnn | hnp
      · rw [max_eq_right hnn, abs_of_nonneg hnn]
        ring
      · rw [max_eq_left hnp, abs_of_nonpos hnp]
        ring
    linarith
  exact ⟨hcub_all, hmax_all⟩

/-- Normalized cubic-matrix fourth-moment bound for any symmetric nonnegative zero-diagonal matrix
`D` with entry cap `cap < 1` and shift rank `2 * (1 - D).rank ≤ |ι|`. -/
theorem weighted_fourth_matrix_bound (D : Matrix ι ι ℝ) (eps cap R : ℝ)
    (heps : 0 ≤ eps) (hcap : 0 ≤ cap) (hltcap : cap < 1) (hR : 0 ≤ R)
    (hn : 0 < Fintype.card ι)
    (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0)
    (hpos : ∀ i j, 0 ≤ D i j) (hentry : ∀ i j, D i j ≤ cap)
    (hrank : 2 * (1 - D).rank ≤ Fintype.card ι)
    (hform : ∀ x, form D x ≤ (∑ i, x i ^ 2) + eps * (∑ i, x i) ^ 2)
    (hRsq : let m : ℝ := Fintype.card ι
            let L := 1 + m * eps
            ((L - 1) * (L + 1) ^ 2) * (m - 1 + L) ≤ R ^ 2) :
    let m : ℝ := Fintype.card ι
    let L := 1 + m * eps
    let C := (L - 1) * (L + 1) ^ 2
    (1 - cap ^ 2) * m ≤
      (1 - cap ^ 2) * (2 * L * (L - 1) * (L + 1) ^ 2) +
        cap * (L * (L ^ 2 - 1) + C + R) + cap ^ 2 * (R + L ^ 2 - 1) := by
  let m : ℝ := Fintype.card ι
  let L := 1 + m * eps
  let C := (L - 1) * (L + 1) ^ 2
  change (1 - cap ^ 2) * m ≤
    (1 - cap ^ 2) * (2 * L * (L - 1) * (L + 1) ^ 2) +
      cap * (L * (L ^ 2 - 1) + C + R) + cap ^ 2 * (R + L ^ 2 - 1)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp [L]; linarith [mul_nonneg hm.le heps]
  have hherm : D.IsHermitian := Matrix.IsHermitian.ext (fun i j => by simpa using hsym j i)
  have hself : (1 - D).IsHermitian := Matrix.isHermitian_one.sub hherm
  have htrace : D.trace = 0 := by simp [Matrix.trace, Matrix.diag, hdiag]
  have hsecond0 : 0 ≤ (D ^ 2).trace := by rw [trace_two_sym hsym]; positivity
  have htraceI : (1 - D).trace = m := by simp [htrace, m]
  have htraceI2 : ((1 - D) ^ 2).trace = m + (D ^ 2).trace := by
    rw [show (1 - D) ^ 2 = 1 - (D + D) + D ^ 2 by noncomm_ring]
    simp [Matrix.trace_add, Matrix.trace_sub, htrace, m]
  have hsecond : m ≤ (D ^ 2).trace := by
    have hr : 2 * ((1 - D).rank : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hrank
    have h := trace_squared_le_rank_mul hself
    rw [htraceI, htraceI2] at h
    have h' := mul_le_mul_of_nonneg_right hr (show 0 ≤ m + (D ^ 2).trace by linarith)
    nlinarith [hm]
  have hcub_tr : 0 ≤ (D ^ 3).trace := by
    rw [show D ^ 3 = D * D * D by noncomm_ring]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (sum_nonneg fun k _ => mul_nonneg (hpos _ _) (hpos _ _)) (hpos _ _)
  have hwall : ∀ x : ι → ℝ, form D x ≤ L * ∑ i, x i ^ 2 := by
    intro x
    have hw := hform x
    have hc := mul_le_mul_of_nonneg_left (sum_sq_cauchy_univ x) heps
    dsimp [L, m]
    nlinarith only [hw, hc]
  let e := hherm.eigenvalues
  let z := fun i => (∑ j, hherm.eigenvectorBasis i j) ^ 2
  have heig (i : ι) : |e i| ≤ L := by
    have h := (abs_form_le_nonneg hpos (hherm.eigenvectorBasis i)).trans
      (hwall (fun j => |hherm.eigenvectorBasis i j|))
    simpa only [sq_abs, col_squares, form_eigenvector, mul_one] using h
  have hbound (i : ι) : e i - 1 ≤ eps * z i := by
    have h := hform (hherm.eigenvectorBasis i)
    rw [form_eigenvector, col_squares] at h
    dsimp [e, z]
    linarith
  have hpoly : (∑ i, (1 - e i) * (1 + e i) ^ 2) =
      m + D.trace - (D ^ 2).trace - (D ^ 3).trace := by
    rw [trace_pow_eq hherm 2, trace_pow_eq hherm 3, hherm.trace_eq_sum_eigenvalues]
    calc
      _ = ∑ i, (1 + e i - (e i) ^ 2 - (e i) ^ 3) := sum_congr rfl fun i _ => by ring
      _ = _ := by simp [sum_add_distrib, sum_sub_distrib, m, e]
  have hsu : (∑ i, z i) = m := basis_coord_sum hherm
  have hesum : eps * ∑ i, z i = L - 1 := by rw [hsu]; dsimp [L]; ring
  have hcub_le : ∑ i, (1 - e i) * (1 + e i) ^ 2 ≤ 0 := by rw [hpoly, htrace]; linarith
  have hupper := spectral_fourth_upper_weighted e z eps L heps hL (fun _ => sq_nonneg _)
    hesum heig hbound hcub_le
  have hep : (∑ i, (e i ^ 2 - 1) ^ 2) = (D ^ 4).trace - 2 * (D ^ 2).trace + m := by
    rw [trace_pow_eq hherm 2, trace_pow_eq hherm 4]
    calc
      _ = ∑ i, ((e i) ^ 4 - 2 * (e i) ^ 2 + 1) := sum_congr rfl fun i _ => by ring
      _ = _ := by simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, m, e]
  rw [hep] at hupper
  have htr1 : ∑ i, e i = 0 := by
    have h := hherm.trace_eq_sum_eigenvalues
    simpa [htrace, e] using h.symm
  have htr2 : m ≤ ∑ i, e i ^ 2 := by
    have h := trace_pow_eq hherm 2
    dsimp [e]
    linarith
  obtain ⟨hcub_abs, hmax_eig⟩ := spectral_cubic_and_defect_bounds e z eps L R heps hL hR
    (fun _ => sq_nonneg _) hesum heig hbound htr1 htr2 hcub_le hRsq
  -- Construct the row-normalized cubic weight matrix W.
  let r : ι → ℝ := fun i => ∑ j, D i j ^ 2
  let W : Matrix ι ι ℝ := Matrix.of fun i j => D i j ^ 3 / max 1 (max (r i) (r j))
  have hr_nn (i : ι) : 0 ≤ r i := sum_nonneg fun _ _ => sq_nonneg _
  have hM_ge1 (i j : ι) : 1 ≤ max 1 (max (r i) (r j)) := le_max_left _ _
  have hM_pos (i j : ι) : 0 < max 1 (max (r i) (r j)) := by linarith [hM_ge1 i j]
  have hW_sym (i j : ι) : W i j = W j i := by
    simp only [W, Matrix.of_apply, hsym i j, max_comm (r i) (r j)]
  have hW_pos (i j : ι) : 0 ≤ W i j :=
    div_nonneg (pow_nonneg (hpos i j) 3) (hM_pos i j).le
  have hW_row (i : ι) : ∑ j, W i j ≤ cap := by
    have h1_ri : 0 < max 1 (r i) := by linarith [le_max_left 1 (r i)]
    have hpt (j : ι) : W i j ≤ (cap * D i j ^ 2) / max 1 (r i) := by
      simp only [W, Matrix.of_apply]
      have hnum : D i j ^ 3 ≤ cap * D i j ^ 2 := by
        rw [show D i j ^ 3 = D i j * D i j ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (hentry i j) (sq_nonneg _)
      have hden : max 1 (r i) ≤ max 1 (max (r i) (r j)) :=
        max_le_max_left 1 (le_max_left (r i) (r j))
      exact (div_le_div_of_nonneg_left (pow_nonneg (hpos i j) 3) h1_ri hden).trans
        (div_le_div_of_nonneg_right hnum h1_ri.le)
    calc
      ∑ j, W i j ≤ ∑ j, (cap * D i j ^ 2) / max 1 (r i) := sum_le_sum fun j _ => hpt j
      _ = (cap * r i) / max 1 (r i) := by rw [← sum_div, ← mul_sum]
      _ ≤ cap := by
        rw [div_le_iff₀ h1_ri]
        exact mul_le_mul_of_nonneg_left (le_max_right 1 (r i)) hcap
  -- Connect entrywise fourth moment M₄ to W and row-mass defects b_i = max 0 (1 - r_i).
  let b : ι → ℝ := fun i => max 0 (1 - r i)
  have hwalk_entry (i j : ι) :
      D i j ^ 4 - D i j ^ 6 - (b i + b j) * D i j ^ 4 ≤ W i j * ((D ^ 3) i j - D i j) := by
    have hdef := normalized_defect_mul_le (r i) (r j) (D i j ^ 2) (sq_nonneg _)
    have hdiv : 1 - D i j ^ 2 - b i - b j ≤
        (r i + r j - 1 - D i j ^ 2) / max 1 (max (r i) (r j)) :=
      (le_div_iff₀ (hM_pos i j)).mpr hdef
    have hmul4 := mul_le_mul_of_nonneg_left hdiv (pow_nonneg (hpos i j) 4)
    have hwalk := cube_entry_ge_returning_walks hsym hdiag hpos i j
    have hwalk' : D i j * (r i + r j - 1 - D i j ^ 2) ≤ (D ^ 3) i j - D i j := by
      dsimp only [r]
      linarith
    have hWmul := mul_le_mul_of_nonneg_left hwalk' (hW_pos i j)
    have hid_lhs : D i j ^ 4 * (1 - D i j ^ 2 - b i - b j) =
        D i j ^ 4 - D i j ^ 6 - (b i + b j) * D i j ^ 4 := by
      ring
    have hid_mid : D i j ^ 4 * ((r i + r j - 1 - D i j ^ 2) / max 1 (max (r i) (r j))) =
        W i j * (D i j * (r i + r j - 1 - D i j ^ 2)) := by
      simp only [W, Matrix.of_apply]
      ring
    linarith
  have hsum_walk := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun j _ => hwalk_entry i j
  simp only [sum_sub_distrib] at hsum_walk
  let M4 : ℝ := ∑ i, ∑ j, D i j ^ 4
  have hD2_cap (i j : ι) : D i j ^ 2 ≤ cap ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hentry i j))
      (show 0 ≤ cap + D i j by linarith [hpos i j])]
  have hM6 : (∑ i, ∑ j, D i j ^ 6) ≤ cap ^ 2 * M4 := by
    dsimp only [M4]
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [show D i j ^ 6 = D i j ^ 2 * D i j ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (hD2_cap i j) (pow_nonneg (hpos i j) 4)
  have hb_ri (i : ι) : b i * r i ≤ b i := by
    dsimp only [b]
    rcases le_total (r i) 1 with hle1 | hge1
    · have hb_nn : 0 ≤ max 0 (1 - r i) := le_max_left _ _
      nlinarith
    · rw [max_eq_left (by linarith)]
      linarith
  have hb_row (i : ι) : ∑ j, D i j ^ 4 ≤ cap ^ 2 * r i := by
    dsimp only [r]
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [show D i j ^ 4 = D i j ^ 2 * D i j ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hD2_cap i j) (sq_nonneg _)
  have hb_sum : (∑ i, ∑ j, (b i + b j) * D i j ^ 4) ≤ 2 * cap ^ 2 * ∑ i, b i := by
    have hsplit : (∑ i, ∑ j, (b i + b j) * D i j ^ 4) =
        (∑ i, b i * ∑ j, D i j ^ 4) + ∑ j, b j * ∑ i, D j i ^ 4 := by
      calc
        _ = (∑ i, ∑ j, b i * D i j ^ 4) + ∑ i, ∑ j, b j * D i j ^ 4 := by
          simp only [add_mul, sum_add_distrib]
        _ = (∑ i, b i * ∑ j, D i j ^ 4) + ∑ j, ∑ i, b j * D i j ^ 4 := by
          congr 1
          · exact sum_congr rfl fun i _ => (mul_sum univ _ _).symm
          · exact sum_comm
        _ = _ := by
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum]
          congr 1
          exact sum_congr rfl fun i _ => by rw [hsym i j]
    have h1 : (∑ i, b i * ∑ j, D i j ^ 4) ≤ cap ^ 2 * ∑ i, b i := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hbi_nn : 0 ≤ b i := le_max_left _ _
      calc
        b i * ∑ j, D i j ^ 4 ≤ b i * (cap ^ 2 * r i) :=
          mul_le_mul_of_nonneg_left (hb_row i) hbi_nn
        _ = cap ^ 2 * (b i * r i) := by ring
        _ ≤ cap ^ 2 * b i := mul_le_mul_of_nonneg_left (hb_ri i) (sq_nonneg _)
    linarith
  -- Bound ∑ i j, W i j * ((D^3) i j - D i j) and ∑ i, b i in the eigenbasis of D.
  have hW_eig : (∑ i, ∑ j, W i j * ((D ^ 3) i j - D i j)) ≤ cap * ∑ l, |e l ^ 3 - e l| := by
    have hent (i j : ι) : (D ^ 3) i j - D i j =
        ∑ l, (e l ^ 3 - e l) * hherm.eigenvectorBasis l i * hherm.eigenvectorBasis l j := by
      have h3 := pow_entry_eq_sum_eigenvalues hherm 3 i j
      have h1 := pow_entry_eq_sum_eigenvalues hherm 1 i j
      rw [pow_one] at h1
      rw [h3, h1, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by dsimp only [e]; ring
    have hexch : (∑ i, ∑ j, W i j * ((D ^ 3) i j - D i j)) =
        ∑ l, (e l ^ 3 - e l) * form W (hherm.eigenvectorBasis l) := by
      simp only [hent, mul_sum, form]
      calc
        (∑ i, ∑ j, ∑ l, W i j * ((e l ^ 3 - e l) * hherm.eigenvectorBasis l i *
            hherm.eigenvectorBasis l j)) =
          ∑ i, ∑ l, ∑ j, W i j * ((e l ^ 3 - e l) * hherm.eigenvectorBasis l i *
            hherm.eigenvectorBasis l j) := sum_congr rfl fun _ _ => sum_comm
        _ = ∑ l, ∑ i, ∑ j, W i j * ((e l ^ 3 - e l) * hherm.eigenvectorBasis l i *
            hherm.eigenvectorBasis l j) := sum_comm
        _ = _ := by
          refine sum_congr rfl fun l _ => ?_
          refine sum_congr rfl fun i _ => ?_
          exact sum_congr rfl fun j _ => by ring
    rw [hexch, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hform_l := abs_form_le_of_row_sum hW_sym hW_pos hW_row (hherm.eigenvectorBasis l)
    rw [col_squares hherm l, mul_one] at hform_l
    calc
      (e l ^ 3 - e l) * form W (hherm.eigenvectorBasis l) ≤
          |(e l ^ 3 - e l) * form W (hherm.eigenvectorBasis l)| := le_abs_self _
      _ = |e l ^ 3 - e l| * |form W (hherm.eigenvectorBasis l)| := abs_mul _ _
      _ ≤ |e l ^ 3 - e l| * cap :=
        mul_le_mul_of_nonneg_left hform_l (abs_nonneg _)
      _ = cap * |e l ^ 3 - e l| := mul_comm _ _
  have hb_jensen : ∑ i, b i ≤ ∑ l, max 0 (1 - e l ^ 2) := by
    have hri_eq (i : ι) : r i = ∑ l, e l ^ 2 * (hherm.eigenvectorBasis l i) ^ 2 := by
      have h2 := pow_entry_eq_sum_eigenvalues hherm 2 i i
      have hd2 : (D ^ 2) i i = r i := by
        simp only [pow_two, Matrix.mul_apply, r]
        exact sum_congr rfl fun j _ => by rw [hsym j i]
      rw [← hd2, h2]
      exact sum_congr rfl fun l _ => by dsimp only [e]; ring
    have hpt (i : ι) : b i ≤ ∑ l, max 0 (1 - e l ^ 2) * (hherm.eigenvectorBasis l i) ^ 2 := by
      dsimp only [b]
      refine max_le (sum_nonneg fun l _ => mul_nonneg (le_max_left _ _) (sq_nonneg _)) ?_
      have h1 : 1 - r i = ∑ l, (1 - e l ^ 2) * (hherm.eigenvectorBasis l i) ^ 2 := by
        have hrs := row_squares hherm i
        rw [hri_eq i]
        simp only [sub_mul, one_mul, sum_sub_distrib, hrs]
      refine h1.le.trans (sum_le_sum fun l _ => ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right 0 (1 - e l ^ 2)) (sq_nonneg _)
    calc
      ∑ i, b i ≤ ∑ i, ∑ l, max 0 (1 - e l ^ 2) * (hherm.eigenvectorBasis l i) ^ 2 :=
        sum_le_sum fun i _ => hpt i
      _ = ∑ l, ∑ i, max 0 (1 - e l ^ 2) * (hherm.eigenvectorBasis l i) ^ 2 := sum_comm
      _ = ∑ l, max 0 (1 - e l ^ 2) := by
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_sum, col_squares hherm l, mul_one]
  have hM4_bound : (1 - cap ^ 2) * M4 ≤
      cap * (L * (L ^ 2 - 1) + C + R) + cap ^ 2 * (R + L ^ 2 - 1) := by
    have h1 : (1 - cap ^ 2) * M4 ≤
        (∑ i, ∑ j, W i j * ((D ^ 3) i j - D i j)) + 2 * cap ^ 2 * ∑ i, b i := by
      dsimp only [M4] at hM6 ⊢
      linarith
    have h2 : cap * ∑ l, |e l ^ 3 - e l| ≤ cap * (L * (L ^ 2 - 1) + C + R) :=
      mul_le_mul_of_nonneg_left hcub_abs hcap
    have h3 : 2 * cap ^ 2 * ∑ i, b i ≤ cap ^ 2 * (R + (L ^ 2 - 1)) := by
      have hbj := mul_le_mul_of_nonneg_left hb_jensen (by positivity : 0 ≤ 2 * cap ^ 2)
      have hme := mul_le_mul_of_nonneg_left hmax_eig (sq_nonneg cap)
      linarith
    linarith
  -- Combine with the entrywise fourth-trace lower bound Q ≥ m - M₄.
  have hr_sum : (∑ i, r i) = (D ^ 2).trace := (trace_two_sym hsym).symm
  have hr2 := sum_sq_cauchy_univ r
  rw [hr_sum] at hr2
  change (D ^ 2).trace ^ 2 ≤ m * ∑ i, r i ^ 2 at hr2
  have hfour := SupportDeficitFourthMoment.entryFourthLower D hsym hpos
  rw [← trace_four_sym hsym] at hfour
  change 2 * (∑ i, r i ^ 2) - M4 ≤ (D ^ 4).trace at hfour
  have hQ_low : m - M4 ≤ (D ^ 4).trace - 2 * (D ^ 2).trace + m := by
    have hterm : 0 ≤ 2 * (D ^ 2).trace * ((D ^ 2).trace - m) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hsecond)
    have hm_four := mul_le_mul_of_nonneg_left hfour hm.le
    apply le_of_mul_le_mul_left ?_ hm
    nlinarith only [hr2, hterm, hm_four]
  have h1m_pos : 0 ≤ 1 - cap ^ 2 :=
    calc
      (0 : ℝ) ≤ (1 - cap) * (1 + cap) :=
        mul_nonneg (sub_nonneg.mpr hltcap.le) (add_nonneg zero_le_one hcap)
      _ = 1 - cap ^ 2 := by ring
  have hQ_comb := mul_le_mul_of_nonneg_left (hQ_low.trans hupper) h1m_pos
  linarith

end MatrixBounds

section BlockAndCodeBounds

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

private def blockOverlap (U : Matrix ι α ℝ) (i j : ι) : ℝ := ∑ z, U i z * U j z

private noncomputable def blockShifted [DecidableEq ι] (U : Matrix ι α ℝ) (a s : ℝ) :
    Matrix ι ι ℝ :=
  1 + Matrix.of fun i j => (s - blockOverlap U i j) / a

omit [DecidableEq α] in
private lemma blockShifted_rank [DecidableEq ι] (U : Matrix ι α ℝ) (t a s : ℝ) (ht : t ≠ 0)
    (hrow : ∀ i, ∑ z, U i z = t) : (1 - blockShifted U a s).rank ≤ Fintype.card α := by
  let V : Matrix α ι ℝ := Matrix.of fun z j => (U j z - s / t) / a
  have hv : 1 - blockShifted U a s = U * V := by
    ext i j
    simp only [blockShifted, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      V, blockOverlap, ← mul_div_assoc, mul_sub, sum_sub_distrib, ← sum_div, ← sum_mul, hrow i]
    field_simp
    ring
  rw [hv]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width U)

omit [DecidableEq α] in
private lemma blockAggregate (U : Matrix ι α ℝ) (x : ι → ℝ) :
    (∑ i, ∑ j, x i * blockOverlap U i j * x j) =
      ∑ z, (∑ i, x i * U i z) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ∑ z, (x i * U i z) * (x j * U j z) := by
      simp only [blockOverlap, mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
      ring
    _ = ∑ i, ∑ z, ∑ j, (x i * U i z) * (x j * U j z) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ z, ∑ i, ∑ j, (x i * U i z) * (x j * U j z) := sum_comm
    _ = _ := by simp only [pow_two, sum_mul_sum]

omit [DecidableEq α] in
private lemma blockShifted_form [DecidableEq ι] (U : Matrix ι α ℝ) (t a s : ℝ) (ha : 0 < a)
    (hn : 0 < Fintype.card α) (hrow : ∀ i, ∑ z, U i z = t) (x : ι → ℝ) :
    form (blockShifted U a s) x ≤ (∑ i, x i ^ 2) +
      (((Fintype.card α : ℝ) * s - t ^ 2) / ((Fintype.card α : ℝ) * a)) * (∑ i, x i) ^ 2 := by
  let y := fun (z : α) => ∑ i, x i * U i z
  have hs : (∑ z, y z) = t * ∑ i, x i := by
    dsimp [y]
    rw [sum_comm]
    simp only [← mul_sum, hrow, ← sum_mul, mul_comm t]
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset α) (fun _ => (1 : ℝ)) y
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hs] at hc
  have hform :
      form (blockShifted U a s) x =
        (∑ i, x i ^ 2) + (s * (∑ i, x i) ^ 2 - (∑ z, (y z) ^ 2)) / a := by
    have elem (i j : ι) :
        x i * (blockShifted U a s) i j * x j =
          (if i = j then x i ^ 2 else 0) +
          (s * (x i * x j) - x i * blockOverlap U i j * x j) / a := by
      by_cases hij : i = j
      · subst j
        simp [blockShifted]
        ring
      · simp [blockShifted, hij]
        ring
    unfold form
    simp only [elem, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
      ← sum_div, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sq, blockAggregate, y]
  rw [hform]
  have hn' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  apply (add_le_add_iff_left _).2
  field_simp [ha.ne', hn'.ne']
  nlinarith only [hc]

private def blockIndicators (T : ι → Finset α) : Matrix ι α ℝ :=
  Matrix.of fun i z => if z ∈ T i then 1 else 0

omit [Fintype ι] in
private lemma blockIndicator_row (T : ι → Finset α) (i : ι) :
    (∑ z, blockIndicators T i z) = (T i).card := by
  simp [blockIndicators]

omit [Fintype ι] in
private lemma blockIndicator_overlap (T : ι → Finset α) (i j : ι) :
    blockOverlap (blockIndicators T) i j = (T i ∩ T j).card := by
  unfold blockOverlap
  calc
    _ = ∑ z, (if z ∈ T i ∩ T j then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hi : z ∈ T i <;> by_cases hj : z ∈ T j <;> simp [blockIndicators, hi, hj]
    _ = _ := by
      rw [sum_boole]
      simp only [filter_mem_eq_inter, univ_inter]

/-- Weighted cubic-matrix set-family bound for constant-weight supports with pairwise overlaps in
`[l, s]` and strict deficit cap `(s - l) / (t - s) < 1`. -/
theorem weighted_block_bound (S : ι → Finset α) (t s l : ℕ) (R : ℝ)
    (hn : 0 < Fintype.card α) (ht : s < t) (hl : l ≤ s) (hcap : s + s < t + l)
    (hR : 0 ≤ R) (hgrid : t ^ 2 ≤ Fintype.card α * s) (hm : 2 * Fintype.card α ≤ Fintype.card ι)
    (hsize : ∀ i, (S i).card = t)
    (hpair : ∀ i j, i ≠ j → l ≤ (S i ∩ S j).card ∧ (S i ∩ S j).card ≤ s)
    (hRsq : let a := (t : ℝ) - s
            let m := (Fintype.card ι : ℝ)
            let eps := ((Fintype.card α : ℝ) * s - t ^ 2) / ((Fintype.card α : ℝ) * a)
            let L := 1 + m * eps
            ((L - 1) * (L + 1) ^ 2) * (m - 1 + L) ≤ R ^ 2) :
    let a := (t : ℝ) - s
    let m := (Fintype.card ι : ℝ)
    let eps := ((Fintype.card α : ℝ) * s - t ^ 2) / ((Fintype.card α : ℝ) * a)
    let L := 1 + m * eps
    let C := (L - 1) * (L + 1) ^ 2
    let cap := ((s : ℝ) - l) / a
    (1 - cap ^ 2) * m ≤
      (1 - cap ^ 2) * (2 * L * (L - 1) * (L + 1) ^ 2) +
        cap * (L * (L ^ 2 - 1) + C + R) + cap ^ 2 * (R + L ^ 2 - 1) := by
  classical
  let U := blockIndicators S
  let a := (t : ℝ) - s
  let eps := ((Fintype.card α : ℝ) * s - t ^ 2) / ((Fintype.card α : ℝ) * a)
  let cap := ((s : ℝ) - l) / a
  let D := blockShifted U a s
  have ha : 0 < a := sub_pos.mpr (by exact_mod_cast ht)
  have ht' : (t : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < t by omega))
  have hn' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  have heps : 0 ≤ eps :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hgrid)) (mul_pos hn' ha).le
  have hnon : 0 ≤ cap := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) ha.le
  have hlt : cap < 1 := by
    apply (div_lt_iff₀ ha).2
    dsimp [a]
    have hnat : (s : ℝ) + s < (t : ℝ) + l := by exact_mod_cast hcap
    linarith
  have hu (i : ι) : ∑ z, U i z = t := by rw [blockIndicator_row, hsize]
  have hsum (i j : ι) : D i j =
      (if i = j then 1 else 0) + ((s : ℝ) - (S i ∩ S j).card) / a := by
    simp only [D, blockShifted, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
      U, blockIndicator_overlap]
  have hd (i : ι) : D i i = 0 := by
    rw [hsum, ite_eq_left rfl, inter_self, hsize]
    rw [show (s : ℝ) - t = -a by dsimp [a]; ring, neg_div, div_self ha.ne']
    ring
  have hsy (i j : ι) : D i j = D j i := by
    rw [hsum, hsum, inter_comm]
    by_cases h : i = j <;> simp_all [eq_comm]
  have he (i j : ι) : 0 ≤ D i j ∧ D i j ≤ cap := by
    by_cases hij : i = j
    · subst j
      simp [hd, hnon]
    · rw [hsum, ite_eq_right hij, zero_add]
      have h := hpair i j hij
      exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast h.2)) ha.le,
        div_le_div_of_nonneg_right (sub_le_sub_left (by exact_mod_cast h.1) _) ha.le⟩
  have hr := blockShifted_rank U (t : ℝ) a s ht' hu
  exact weighted_fourth_matrix_bound D eps cap R heps hnon hlt hR (by omega) hsy hd
    (fun i j => (he i j).1) (fun i j => (he i j).2)
    (by change 2 * (1 - blockShifted U a s).rank ≤ _; omega)
    (blockShifted_form U (t : ℝ) a s ha hn hu) hRsq

end BlockAndCodeBounds

/-! ### Production `n = 2^30` list bounds at budget `2n` and quarter-rate pair extraction -/

/-- A violated weighted cubic-matrix inequality excludes any closed Reed–Solomon ball of size
exceeding `2n = 2,147,483,648` at `n = 2^30`, over every field, every injective domain, and
every positive interleaving width. -/
theorem weighted_interleaved_at_errors {F : Type*} [Field F] (D : Fin 1073741824 ↪ F)
    (arity k e t s l R : ℕ) (hs : s = k - 1) (he : e + t = 1073741824)
    (ht : s < t) (hl : l ≤ s) (hcap : s + s < t + l)
    (hgrid : t ^ 2 ≤ 1073741824 * s)
    (hfloor : l = 0 ∨ 1073741824 + l ≤ t + t)
    (hRsq : let a := (t : ℝ) - s
            let L := 1 + (2147483649 : ℝ) *
              ((1073741824 : ℝ) * s - t ^ 2) / (1073741824 * a)
            ((L - 1) * (L + 1) ^ 2) * ((2147483649 : ℝ) - 1 + L) ≤ (R : ℝ) ^ 2)
    (hstrict : let a := (t : ℝ) - s
               let L := 1 + (2147483649 : ℝ) *
                 ((1073741824 : ℝ) * s - t ^ 2) / (1073741824 * a)
               let C := (L - 1) * (L + 1) ^ 2
               let cap := ((s : ℝ) - l) / a
               (1 - cap ^ 2) * (2 * L * (L - 1) * (L + 1) ^ 2) +
                 cap * (L * (L ^ 2 - 1) + C + (R : ℝ)) +
                 cap ^ 2 * ((R : ℝ) + L ^ 2 - 1) <
                 (1 - cap ^ 2) * 2147483649) :
    InterleavedListJohnsonRank.AtErrors D arity k e 2147483648 := by
  classical
  refine InterleavedListJohnsonRank.interleaved_lambda_le_of_block_bound D k t arity _ _ ?_ ?_
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsum : (e : ℝ) + t = 1073741824 := by exact_mod_cast he
    linarith
  · intro m S hsize hpair
    by_contra! h
    let emb : Fin 2147483649 ↪ Fin m := Fin.castLEEmb (by omega)
    let T := S ∘ emb
    have pair (i j : Fin 2147483649) (hij : i ≠ j) :
        l ≤ (T i ∩ T j).card ∧ (T i ∩ T j).card ≤ s := by
      constructor
      · rcases hfloor with hz | low
        · omega
        · have hu := card_le_univ (T i ∪ T j)
          have hi := card_union_add_card_inter (T i) (T j)
          change _ = (S (emb i)).card + (S (emb j)).card at hi
          rw [hsize, hsize] at hi
          simp only [Fintype.card_fin] at hu
          omega
      · rw [hs]
        exact hpair (emb.injective.ne hij)
    have hRsq' :
        let a := (t : ℝ) - s
        let m' := (Fintype.card (Fin 2147483649) : ℝ)
        let eps := ((Fintype.card (Fin 1073741824) : ℝ) * s - t ^ 2) /
          ((Fintype.card (Fin 1073741824) : ℝ) * a)
        let L := 1 + m' * eps
        ((L - 1) * (L + 1) ^ 2) * (m' - 1 + L) ≤ (R : ℝ) ^ 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      dsimp at hRsq ⊢
      rw [← mul_div_assoc]
      exact hRsq
    have bound := weighted_block_bound T t s l (R : ℝ) (by simp) ht hl hcap
      (Nat.cast_nonneg R) (by simpa using hgrid) (by simp) (fun i => hsize _) pair hRsq'
    simp only [Fintype.card_fin, Nat.cast_ofNat] at bound
    dsimp at hstrict bound
    rw [mul_div_assoc] at hstrict
    exact (not_le_of_gt hstrict) bound

/-- Monotonicity of `AtErrors` in the error count: safety at `e₂` errors implies safety at every
`e₁ ≤ e₂`. -/
theorem atErrors_mono {F : Type*} [Field F] (D : Fin 1073741824 ↪ F)
    {arity k e₁ e₂ B : ℕ} (hle : e₁ ≤ e₂)
    (h : InterleavedListJohnsonRank.AtErrors D arity k e₂ B) :
    InterleavedListJohnsonRank.AtErrors D arity k e₁ B := by
  refine (Code.Lambda_mono ?_).trans h
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

/-- Upgraded all-field, all-domain, all-width production list bounds at budget `2n = 2,147,483,648`:
certifies rate `1/8` through `694,116,790` and `694,116,791` errors and rate `1/16` through
`805,306,403` errors, closing the gap between `SupportDeficitMatrix.production_at_errors` and the
written floors `694,116,792` and `805,306,404` of `spectral-deficit-list.md` (both since superseded
in `full-prize-review.md` by written arguments). -/
theorem production_weighted_at_errors {F : Type*} [Field F] (D : Fin 1073741824 ↪ F)
    (arity : ℕ) :
    InterleavedListJohnsonRank.AtErrors D arity 536870912 314491712 2147483648 ∧
      InterleavedListJohnsonRank.AtErrors D arity 134217728 694116790 2147483648 ∧
      InterleavedListJohnsonRank.AtErrors D arity 134217728 694116791 2147483648 ∧
      InterleavedListJohnsonRank.AtErrors D arity 67108864 805306403 2147483648 := by
  refine ⟨(SupportDeficitMatrix.production_at_errors D arity).1,
    weighted_interleaved_at_errors D arity 134217728 694116790 379625034 134217727 0 101729901
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    weighted_interleaved_at_errors D arity 134217728 694116791 379625033 134217727 0 107370869
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    weighted_interleaved_at_errors D arity 67108864 805306403 268435421 67108863 0 109431248
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

local instance : Fact (Nat.Prime ArkLib.ProximityGap.PrizeShapePrimeP30Second.P) :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30Second.prime_P⟩

/-- At the second designated prime `P₂` (exact 128-bit list budget `P₂ / 2^128 = 2,147,483,648`),
every injective `2^30`-point evaluation domain and every positive interleaving width is list-safe
through `314,491,712`, `536,870,913`, `694,116,791`, and `805,306,403` errors across the four prize
rates (and at all smaller integer error counts). -/
theorem second_prime_upgraded_four_rates
    (D : Fin 1073741824 ↪ ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P) (arity : ℕ) :
    let B := ArkLib.ProximityGap.PrizeShapePrimeP30Second.P / 2 ^ 128
    (∀ e ≤ 314491712, InterleavedListJohnsonRank.AtErrors D arity 536870912 e B) ∧
      (∀ e ≤ 536870913, InterleavedListJohnsonRank.AtErrors D arity 268435456 e B) ∧
      (∀ e ≤ 694116791, InterleavedListJohnsonRank.AtErrors D arity 134217728 e B) ∧
      (∀ e ≤ 805306403, InterleavedListJohnsonRank.AtErrors D arity 67108864 e B) := by
  have hB : ArkLib.ProximityGap.PrizeShapePrimeP30Second.P / 2 ^ 128 = 2147483648 := by decide
  obtain ⟨h2, _, h8, h16⟩ := production_weighted_at_errors D arity
  have h4 := (InterleavedListJohnsonRank.second_prime_four_rates D arity).2.1
  dsimp only
  refine ⟨fun e he => ?_, fun e he => atErrors_mono D he h4,
    fun e he => ?_, fun e he => ?_⟩
  · rw [hB]
    exact atErrors_mono D he h2
  · rw [hB]
    exact atErrors_mono D he h8
  · rw [hB]
    exact atErrors_mono D he h16

/-- Quarter-rate over-budget low-overlap pair theorem (`spectral-deficit-list.md` §2):
any family of `2n + 1 = 2,147,483,649` subsets of `Fin 1073741824` of size `t = 536,870,910`
(`536,870,914` errors) with pairwise intersections `≤ 268,435,455` (`k - 1` at rate `1/4`) contains
two distinct subsets meeting in at most `900` coordinates and covering at least
`1,073,740,920 = 2^30 - 904` coordinates. -/
theorem quarter_over_budget_forces_low_overlap_pair
    (S : Fin 2147483649 → Finset (Fin 1073741824))
    (hsize : ∀ i, (S i).card = 536870910)
    (hpair : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 268435455) :
    ∃ i j : Fin 2147483649, i ≠ j ∧
      (S i ∩ S j).card ≤ 900 ∧ 1073740920 ≤ (S i ∪ S j).card := by
  by_contra! hall
  have hpair901 : ∀ i j : Fin 2147483649, i ≠ j →
      901 ≤ (S i ∩ S j).card ∧ (S i ∩ S j).card ≤ 268435455 := by
    intro i j hij
    refine ⟨?_, hpair i j hij⟩
    by_contra! hlt
    have hle900 : (S i ∩ S j).card ≤ 900 := by omega
    have hu := card_union_add_card_inter (S i) (S j)
    rw [hsize i, hsize j] at hu
    have hcov : 1073740920 ≤ (S i ∪ S j).card := by omega
    exact (hall i j hij hle900).not_ge hcov
  have hbound := SupportDeficitMatrix.block_bound S 536870910 268435455 901
    (by simp) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_fin]; norm_num) (by simp) hsize hpair901
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hbound
  norm_num at hbound

end ProximityGap.CarbonListWeightedCubicDeficit

section AxiomAudit
open ProximityGap.CarbonListWeightedCubicDeficit

#print axioms weighted_fourth_matrix_bound
#print axioms weighted_block_bound
#print axioms weighted_interleaved_at_errors
#print axioms production_weighted_at_errors
#print axioms second_prime_upgraded_four_rates
#print axioms quarter_over_budget_forces_low_overlap_pair

end AxiomAudit
