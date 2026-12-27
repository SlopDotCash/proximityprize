/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Coefficient contacts for the second-prime eighth-rate list
(`eighth-list-quadratic-coefficient-contacts.md`)

Standalone Mathlib-only formalization of the core analytic inequalities, Hasse-derivative order
function, finite-sample slope variance bounds, dual-bias quadratic maximization, and exact
parameter checks from `docs/research/proximity-gap/eighth-list-quadratic-coefficient-contacts.md`
(`scripts/probes/probe_eighth_quadratic_coefficient_contacts.py`):

1. **`quad_coeff_block_expansion` and `quad_coeff_contact_order`:** over any `CommRing R`,
   substituting `S = U z`, `V = z + U w` into the companion block of `U^i S^j V^2` produces
   binomial coefficients `(c0+c1+c2, 2*c0+c1, c0)` on `(w^0, w^1, w^2)`; the triangular/binomial
   linear system is invertible over any `CommRing` for `min i 2 in {0, 1, 2}`, forcing a nonzero
   `w^l` term with `l <= min i 2` and hence `U`-order `o <= j + i + min i 2`.
2. **`phi_iff_and_hasse_shift`:** exact closed form of
   `phi j o = min {i >= 0 : j + i + min i 2 >= o}`, unit-step Lipschitzness in `j`, and the Hasse
   derivative shift bound `phi j o <= phi l o + (l - j)` for `j <= l`.
3. **`slope_variance_and_hit_bounds`:** finite-sample derivation of both eq. (3) bounds over
   `ℝ`, including the at-most-three-slopes Cauchy-Schwarz term `p_x^2 / 3` at `o_x <= 1`.
4. **`quad_max_unit_interval` and `dual_bias_avg_order_bound`:** exact soundness of maximizing
   the concave quadratic residual in `p in [0, 1]` at the clipped vertex and summing the dual
   inequality over all `n` sites to upper-bound `E o`.
5. **`eighth_contacts_params`:** exact arithmetic checks at `n = 2^30`, `d = n/8 - 1`,
   `t = ceil(679 n / 2000) = 364,535,350` (closed radius `n - t = 709,206,474`), including
   small-group, linear-secondary, quadratic-secondary Bezout, linear list, and `a in {0..4}` checks.

This file does NOT formalize scalarization, the 32-piece `r = 6000` dual certificate table,
the adaptive `v in {2, 3, 4}` interval boards, the normalized differential-curve bound, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.EighthListQuadraticCoefficientContacts

open Finset

/-! ### 1. Quadratic-coefficient companion block expansion and contact order -/

theorem quad_coeff_block_expansion {R : Type*} [CommRing R]
    (i j : ℕ) (U z w c0 c1 c2 : R) :
    (2 ≤ i →
      c0 * U ^ i * (U * z) ^ j * (z + U * w) ^ 2 +
        c1 * U ^ (i - 1) * (U * z) ^ (j + 1) * (z + U * w) +
        c2 * U ^ (i - 2) * (U * z) ^ (j + 2) =
      U ^ (i + j) * z ^ j *
        ((c0 + c1 + c2) * z ^ 2 + (2 * c0 + c1) * z * (U * w) + c0 * (U * w) ^ 2)) ∧
    (i = 1 →
      c0 * U ^ i * (U * z) ^ j * (z + U * w) ^ 2 +
        c1 * U ^ (i - 1) * (U * z) ^ (j + 1) * (z + U * w) =
      U ^ (i + j) * z ^ j *
        ((c0 + c1) * z ^ 2 + (2 * c0 + c1) * z * (U * w) + c0 * (U * w) ^ 2)) ∧
    (i = 0 →
      c0 * U ^ i * (U * z) ^ j * (z + U * w) ^ 2 =
      U ^ (i + j) * z ^ j *
        (c0 * z ^ 2 + 2 * c0 * z * (U * w) + c0 * (U * w) ^ 2)) := by
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · have h1 : U ^ (i - 1) * U = U ^ i := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : U ^ (i - 2) * U ^ 2 = U ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    calc
      c0 * U ^ i * (U * z) ^ j * (z + U * w) ^ 2 +
          c1 * U ^ (i - 1) * (U * z) ^ (j + 1) * (z + U * w) +
          c2 * U ^ (i - 2) * (U * z) ^ (j + 2)
        = c0 * U ^ i * (U ^ j * z ^ j) * (z + U * w) ^ 2 +
            c1 * (U ^ (i - 1) * U) * (U ^ j * z ^ j) * z * (z + U * w) +
            c2 * (U ^ (i - 2) * U ^ 2) * (U ^ j * z ^ j) * z ^ 2 := by
            simp only [mul_pow, pow_succ]; ring
      _ = U ^ (i + j) * z ^ j *
            ((c0 + c1 + c2) * z ^ 2 + (2 * c0 + c1) * z * (U * w) + c0 * (U * w) ^ 2) := by
            rw [h1, h2, pow_add]; ring
  · subst hi
    simp only [Nat.sub_self, pow_zero, mul_pow, pow_succ, pow_add]
    ring
  · subst hi
    simp only [pow_zero, zero_add, mul_pow]
    ring

theorem quad_coeff_contact_order {R : Type*} [CommRing R]
    (i j : ℕ) (c0 c1 c2 : R) (hc0 : c0 ≠ 0) :
    ∃ l ≤ min i 2,
      (if i = 0 then (if l = 0 then c0 else 0)
       else if i = 1 then (if l = 0 then c0 + c1 else if l = 1 then 2 * c0 + c1 else 0)
       else (if l = 0 then c0 + c1 + c2 else if l = 1 then 2 * c0 + c1 else c0)) ≠ 0 ∧
      i + j + l ≤ j + i + min i 2 := by
  by_cases hi0 : i = 0
  · subst hi0
    exact ⟨0, by omega, by simpa using hc0, by omega⟩
  · by_cases hi1 : i = 1
    · subst hi1
      by_cases h0 : c0 + c1 = 0
      · refine ⟨1, by omega, ?_, by omega⟩
        simp only [one_ne_zero, ↓reduceIte, mul_comm (2 : R)]
        intro h1
        exact hc0 (by linear_combination h1 - h0)
      · exact ⟨0, by omega, by simpa using h0, by omega⟩
    · refine ⟨2, by omega, ?_, by omega⟩
      simp [hi0, hi1, hc0]

/-! ### 2. Exact contact-order threshold `phi` and Hasse-derivative shift -/

def phi (j o : ℕ) : ℕ :=
  if o ≤ j then 0 else if o ≤ j + 2 then 1 else if o ≤ j + 4 then 2 else o - j - 2

theorem phi_iff_and_hasse_shift (i j l o : ℕ) :
    (o ≤ j + i + min i 2 ↔ phi j o ≤ i) ∧
    (phi (j + 1) o ≤ phi j o ∧ phi j o ≤ phi (j + 1) o + 1) ∧
    (j ≤ l → phi j o ≤ phi l o + (l - j)) ∧
    (phi j o = 0 ↔ o ≤ j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [phi, Nat.min_def]; split_ifs <;> omega
  · simp only [phi]; constructor <;> (split_ifs <;> omega)
  · intro hjl; simp only [phi]; split_ifs <;> omega
  · simp only [phi]; constructor <;> (intro h; split_ifs at h ⊢ <;> omega)

/-! ### 3. Finite-sample variance and slope-variance bounds (eq. 3) -/

private lemma sq_sum_le_card_mul_sum_sq' {β : Type*} (S : Finset β) (f : β → ℝ) :
    (∑ z ∈ S, f z) ^ 2 ≤ (S.card : ℝ) * ∑ z ∈ S, f z ^ 2 := by
  have hnn : 0 ≤ ∑ z ∈ S, ∑ w ∈ S, (f z - f w) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ z ∈ S, ∑ w ∈ S, (f z - f w) ^ 2 =
      2 * ((S.card : ℝ) * ∑ z ∈ S, f z ^ 2 - (∑ z ∈ S, f z) ^ 2) := by
    have h1 : ∀ z ∈ S, ∑ w ∈ S, (f z - f w) ^ 2 =
        (S.card : ℝ) * f z ^ 2 - 2 * f z * ∑ w ∈ S, f w + ∑ w ∈ S, f w ^ 2 := by
      intro z _
      have hexp : ∀ w ∈ S, (f z - f w) ^ 2 = f z ^ 2 - 2 * f z * f w + f w ^ 2 := fun w _ =>
        by ring
      rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hmid : ∑ x ∈ S, 2 * f x * ∑ w ∈ S, f w = 2 * (∑ x ∈ S, f x) ^ 2 := by
      have : ∀ x ∈ S, 2 * f x * ∑ w ∈ S, f w = (2 * ∑ w ∈ S, f w) * f x := fun _ _ => by ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmid,
      sum_const, nsmul_eq_mul]
    ring
  linarith

theorem slope_variance_and_hit_bounds {α β : Type*}
    (X : Finset α) (o : α → ℕ) (p : α → ℝ) (S : α → Finset β) (q : α → β → ℝ)
    (M M0 s R : ℝ)
    (hn : 0 < X.card) (hM0 : 0 < M0) (hMM0 : M0 ≤ M) (hRs : R ≤ s)
    (hp_sum : ∑ x ∈ X, p x = (X.card : ℝ) * s)
    (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hS_card : ∀ x ∈ X, o x ≤ 1 → (S x).card ≤ 3)
    (hq_sum : ∀ x ∈ X, ∑ z ∈ S x, q x z = p x)
    (hpair_hit : ∑ x ∈ X, ((M * p x) ^ 2 - M * p x) ≤ M * (M - 1) * ((X.card : ℝ) * R))
    (hpair_slope :
      ∑ x ∈ X, (((M * p x) ^ 2 - M * p x) +
        if o x ≤ 1 then (∑ z ∈ S x, (M * q x z) ^ 2) - M * p x else 0) ≤
      M * (M - 1) * ((X.card : ℝ) * R)) :
    (∑ x ∈ X, (p x - s) ^ 2) / (X.card : ℝ) ≤ R - s ^ 2 + (s - R) / M0 ∧
    (∑ x ∈ X, ((p x - s) ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0)) / (X.card : ℝ) ≤
      R - s ^ 2 + (2 * s - R) / M0 := by
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 0 < M := lt_of_lt_of_le hM0 hMM0
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hn_ne : (X.card : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hvar_eq : ∑ x ∈ X, (p x - s) ^ 2 = ∑ x ∈ X, p x ^ 2 - (X.card : ℝ) * s ^ 2 := by
    have hexp : ∀ x ∈ X, (p x - s) ^ 2 = p x ^ 2 - 2 * s * p x + s ^ 2 := fun x _ => by ring
    rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp_sum,
      sum_const, nsmul_eq_mul]
    ring
  have hsr_nn : 0 ≤ s - R := by linarith
  have h2sr_nn : 0 ≤ 2 * s - R := by
    have hsum_nn : 0 ≤ ∑ x ∈ X, p x := sum_nonneg hp_nn
    have hs_nn : 0 ≤ s := by nlinarith
    linarith
  have hmono1 : (s - R) / M ≤ (s - R) / M0 := div_le_div_of_nonneg_left hsr_nn hM0 hMM0
  have hmono2 : (2 * s - R) / M ≤ (2 * s - R) / M0 := div_le_div_of_nonneg_left h2sr_nn hM0 hMM0
  constructor
  · have hrew : ∑ x ∈ X, ((M * p x) ^ 2 - M * p x) =
        M ^ 2 * ∑ x ∈ X, p x ^ 2 - M * ((X.card : ℝ) * s) := by
      rw [sum_sub_distrib]
      have h1 : ∑ x ∈ X, (M * p x) ^ 2 = M ^ 2 * ∑ x ∈ X, p x ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [h1, ← mul_sum, hp_sum]
    rw [hrew] at hpair_hit
    have hdiv : (∑ x ∈ X, p x ^ 2) / (X.card : ℝ) ≤ R + (s - R) / M := by
      have hM2_pos : 0 < M ^ 2 * (X.card : ℝ) := by positivity
      have hkey : ∑ x ∈ X, p x ^ 2 ≤ (X.card : ℝ) * (R + (s - R) / M) := by
        have := (div_le_div_iff_of_pos_right (sq_pos_of_pos hM_pos)).mpr hpair_hit
        field_simp [hM_ne] at this ⊢
        linarith
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    rw [hvar_eq, sub_div, mul_div_cancel_left₀ _ hn_ne]
    linarith
  · have hlow : ∀ x ∈ X,
        p x ^ 2 + (if o x ≤ 1 then p x ^ 2 / 3 else 0) - 2 * p x / M ≤
        ((M * p x) ^ 2 - M * p x +
          if o x ≤ 1 then (∑ z ∈ S x, (M * q x z) ^ 2) - M * p x else 0) / M ^ 2 := by
      intro x hx
      by_cases ho : o x ≤ 1
      · simp only [ho, ↓reduceIte]
        have hcs : p x ^ 2 ≤ 3 * ∑ z ∈ S x, q x z ^ 2 := by
          have h1 := sq_sum_le_card_mul_sum_sq' (S x) (q x)
          rw [hq_sum x hx] at h1
          have hc : ((S x).card : ℝ) ≤ 3 := by exact_mod_cast hS_card x hx ho
          have hsn : 0 ≤ ∑ z ∈ S x, q x z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
        have hscale : ∑ z ∈ S x, (M * q x z) ^ 2 = M ^ 2 * ∑ z ∈ S x, q x z ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun z _ => by ring
        rw [hscale]
        field_simp [hM_ne]
        nlinarith [sq_pos_of_pos hM_pos]
      · simp only [ho, ↓reduceIte, add_zero]
        have hpn : 0 ≤ p x := hp_nn x hx
        field_simp [hM_ne]
        nlinarith [hM_pos]
    have hsum_low :
        ∑ x ∈ X, (p x ^ 2 + (if o x ≤ 1 then p x ^ 2 / 3 else 0) - 2 * p x / M) ≤
        (X.card : ℝ) * R * (M - 1) / M := by
      calc
        ∑ x ∈ X, (p x ^ 2 + (if o x ≤ 1 then p x ^ 2 / 3 else 0) - 2 * p x / M)
          ≤ ∑ x ∈ X, (((M * p x) ^ 2 - M * p x +
              if o x ≤ 1 then (∑ z ∈ S x, (M * q x z) ^ 2) - M * p x else 0) / M ^ 2) :=
              sum_le_sum hlow
        _ = (∑ x ∈ X, (((M * p x) ^ 2 - M * p x) +
              if o x ≤ 1 then (∑ z ∈ S x, (M * q x z) ^ 2) - M * p x else 0)) / M ^ 2 := by
              rw [sum_div]
        _ ≤ (M * (M - 1) * ((X.card : ℝ) * R)) / M ^ 2 :=
              div_le_div_of_nonneg_right hpair_slope (sq_nonneg M)
        _ = (X.card : ℝ) * R * (M - 1) / M := by field_simp [hM_ne]
    have hsum_lhs :
        ∑ x ∈ X, (p x ^ 2 + (if o x ≤ 1 then p x ^ 2 / 3 else 0) - 2 * p x / M) =
        ∑ x ∈ X, (p x ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) -
          2 * (X.card : ℝ) * s / M := by
      rw [sum_sub_distrib, ← sum_div, ← mul_sum, hp_sum]
      ring
    rw [hsum_lhs] at hsum_low
    have hlhs_eq :
        ∑ x ∈ X, ((p x - s) ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) =
        ∑ x ∈ X, (p x ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) - (X.card : ℝ) * s ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, hvar_eq]
      ring
    rw [hlhs_eq, sub_div, mul_div_cancel_left₀ _ hn_ne]
    have havg :
        (∑ x ∈ X, (p x ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0)) / (X.card : ℝ) ≤
        R + (2 * s - R) / M := by
      have : ∑ x ∈ X, (p x ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) ≤
          (X.card : ℝ) * (R + (2 * s - R) / M) := by
        have htmp : (X.card : ℝ) * R * (M - 1) / M + 2 * (X.card : ℝ) * s / M =
            (X.card : ℝ) * (R + (2 * s - R) / M) := by field_simp [hM_ne]; ring
        linarith
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith

/-! ### 4. Dual-bias concave quadratic maximization and averaged order bound -/

noncomputable def quadMaxUnit (quad lin const : ℝ) : ℝ :=
  let p := if quad = 0 then (if lin < 0 then (1 : ℝ) else 0)
           else max (0 : ℝ) (min 1 (-lin / (2 * quad)))
  const - p * lin - p ^ 2 * quad

theorem quad_max_unit_interval (quad lin const p : ℝ)
    (hquad : 0 ≤ quad) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    const - p * lin - p ^ 2 * quad ≤ quadMaxUnit quad lin const := by
  unfold quadMaxUnit
  dsimp only
  by_cases hq : quad = 0
  · subst hq
    simp only [↓reduceIte, mul_zero, sub_zero]
    split_ifs with hl
    · nlinarith
    · nlinarith
  · have hqp : 0 < quad := lt_of_le_of_ne hquad (Ne.symm hq)
    simp only [hq, ↓reduceIte]
    set v : ℝ := -lin / (2 * quad)
    have hlin : lin = -2 * quad * v := by
      dsimp only [v]
      field_simp [ne_of_gt hqp]
    have hcomp : ∀ t : ℝ, const - t * lin - t ^ 2 * quad =
        const + quad * v ^ 2 - quad * (t - v) ^ 2 := by
      intro t; rw [hlin]; ring
    rw [hcomp p, hcomp (max 0 (min 1 v))]
    have hsq : (max 0 (min 1 v) - v) ^ 2 ≤ (p - v) ^ 2 := by
      by_cases hv0 : v ≤ 0
      · have hm : max (0 : ℝ) (min 1 v) = 0 := by
          rw [min_eq_right (by linarith), max_eq_left hv0]
        rw [hm]; nlinarith
      · by_cases hv1 : 1 ≤ v
        · have hm : max (0 : ℝ) (min 1 v) = 1 := by
            rw [min_eq_left hv1, max_eq_right (by norm_num)]
          rw [hm]; nlinarith
        · have hm : max (0 : ℝ) (min 1 v) = v := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hm]; nlinarith
    nlinarith

theorem dual_bias_avg_order_bound {α : Type*}
    (X : Finset α) (o : α → ℕ) (p : α → ℝ) (a maxO : ℕ)
    (s m b j v top bias varLim slopeLim derivLim topLim : ℝ)
    (cs cLim : ℕ → ℝ)
    (hn : 0 < X.card) (hb : 0 ≤ b) (hj : 0 ≤ j) (hv : 0 ≤ v)
    (htop : 0 ≤ top) (hcs : ∀ k < a, 0 ≤ cs k)
    (ho_le : ∀ x ∈ X, o x ≤ maxO)
    (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1)
    (hbias : ∀ r ≤ maxO,
      let quad := b + j + (if r ≤ 1 then j / 3 else 0)
      let lin := m - 2 * s * (b + j) + v * (r : ℝ) + ∑ k ∈ range a, cs k * (phi k r : ℝ)
      let const := (r : ℝ) + m * s - (b + j) * s ^ 2 - top * (phi a r : ℝ)
      quadMaxUnit quad lin const ≤ bias)
    (hmean : ∑ x ∈ X, (p x - s) = 0)
    (hvar : ∑ x ∈ X, (p x - s) ^ 2 ≤ (X.card : ℝ) * varLim)
    (hslope : ∑ x ∈ X, ((p x - s) ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) ≤
      (X.card : ℝ) * slopeLim)
    (hderiv : ∑ x ∈ X, p x * (o x : ℝ) ≤ (X.card : ℝ) * derivLim)
    (htop_avg : ∑ x ∈ X, (phi a (o x) : ℝ) ≤ (X.card : ℝ) * topLim)
    (hc_avg : ∀ k < a, ∑ x ∈ X, p x * (phi k (o x) : ℝ) ≤ (X.card : ℝ) * cLim k) :
    (∑ x ∈ X, (o x : ℝ)) / (X.card : ℝ) ≤
      bias + b * varLim + j * slopeLim + v * derivLim + top * topLim +
        ∑ k ∈ range a, cs k * cLim k := by
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hn
  have hsite : ∀ x ∈ X,
      (o x : ℝ) ≤ bias + m * (p x - s) + b * (p x - s) ^ 2 +
        j * ((p x - s) ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) +
        v * (p x * (o x : ℝ)) + top * (phi a (o x) : ℝ) +
        ∑ k ∈ range a, cs k * (p x * (phi k (o x) : ℝ)) := by
    intro x hx
    set r := o x
    set quad := b + j + (if r ≤ 1 then j / 3 else 0)
    set lin := m - 2 * s * (b + j) + v * (r : ℝ) + ∑ k ∈ range a, cs k * (phi k r : ℝ)
    set const := (r : ℝ) + m * s - (b + j) * s ^ 2 - top * (phi a r : ℝ)
    have hq_nn : 0 ≤ quad := by
      dsimp only [quad]
      split_ifs <;> linarith
    have h1 := quad_max_unit_interval quad lin const (p x) hq_nn (hp0 x hx) (hp1 x hx)
    have h2 := hbias r (ho_le x hx)
    have h3 : const - p x * lin - p x ^ 2 * quad ≤ bias := le_trans h1 h2
    have hsum_eq :
        p x * ∑ k ∈ range a, cs k * (phi k r : ℝ) =
        ∑ k ∈ range a, cs k * (p x * (phi k r : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    dsimp only [quad, lin, const] at h3
    split_ifs at h3 ⊢ <;> linarith [hsum_eq]
  have hsum :
      ∑ x ∈ X, (o x : ℝ) ≤ (X.card : ℝ) *
        (bias + b * varLim + j * slopeLim + v * derivLim + top * topLim +
          ∑ k ∈ range a, cs k * cLim k) := by
    calc
      ∑ x ∈ X, (o x : ℝ)
        ≤ ∑ x ∈ X, (bias + m * (p x - s) + b * (p x - s) ^ 2 +
            j * ((p x - s) ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) +
            v * (p x * (o x : ℝ)) + top * (phi a (o x) : ℝ) +
            ∑ k ∈ range a, cs k * (p x * (phi k (o x) : ℝ))) := sum_le_sum hsite
      _ = (X.card : ℝ) * bias + m * ∑ x ∈ X, (p x - s) + b * ∑ x ∈ X, (p x - s) ^ 2 +
            j * ∑ x ∈ X, ((p x - s) ^ 2 + if o x ≤ 1 then p x ^ 2 / 3 else 0) +
            v * ∑ x ∈ X, p x * (o x : ℝ) + top * ∑ x ∈ X, (phi a (o x) : ℝ) +
            ∑ k ∈ range a, cs k * ∑ x ∈ X, p x * (phi k (o x) : ℝ) := by
            simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
            rw [sum_comm]
            congr 1
            exact sum_congr rfl fun k _ => by rw [← mul_sum]
      _ ≤ (X.card : ℝ) *
            (bias + b * varLim + j * slopeLim + v * derivLim + top * topLim +
              ∑ k ∈ range a, cs k * cLim k) := by
            have hcs_sum :
                ∑ k ∈ range a, cs k * ∑ x ∈ X, p x * (phi k (o x) : ℝ) ≤
                (X.card : ℝ) * ∑ k ∈ range a, cs k * cLim k := by
              rw [mul_sum]
              refine sum_le_sum fun k hk => ?_
              have hk' : k < a := mem_range.mp hk
              nlinarith [hcs k hk', hc_avg k hk']
            rw [hmean]
            nlinarith
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-! ### 5. Exact second-prime eighth-rate parameter checks -/

theorem eighth_contacts_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 8 - 1
    let t : ℕ := 364535350
    let primary : ℕ := 10 * t
    let b : ℕ := (primary - 1) / (d - 1)
    let stock : ℕ := n / 8
    let retained : ℕ := stock - 2 * b ^ 2
    n = 1073741824 ∧
    d = 134217727 ∧
    679 * n ≤ 2000 * t ∧
    2000 * (t - 1) < 679 * n ∧
    n - t = 709206474 ∧
    b = 27 ∧
    4 * stock + b ≤ 2 * n ∧
    b * ((3000 * t - 1) / (d - 1)) < stock ∧
    6 + 10 * d + 3 * stock + b ≤ 2 * n ∧
    (n - d : ℚ) / (t - d : ℚ) + 3 * stock + b ≤ 2 * n ∧
    b * ((6000 * t - 1) / (d - 1)) < retained ∧
    4 * (d - 1) ≤ 6 * d - 2 ∧
    (6 * d - 2 - 2 * (d - 1)) / d = 4 ∧
    d < t := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.EighthListQuadraticCoefficientContacts
