/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Optimizing the Two Progression Steps for Relative Paley Norms

Formalizes the elementary algebraic, lattice-collinearity, Ruzsa-comparison,
alignment, and second-moment bounds used when optimizing the step ratio in the
relative Paley operator norm criterion.

Main results:
- `paley_diff_set_collinear`: two displacement vectors in `(-H, H)^2` whose
  determinant is divisible by `p > 2 * H^2` must be collinear.
- `paley_fiber_size_lower`: the difference-set lower bound
  `H * min H r ≤ 2 * (H^2 / (1 + H / r))` for positive reals `H, r`.
- `paley_ruzsa_step_bound`: `sstar * m * n ≤ pa * ab * bq` with `pa ≤ K * m`
  and `bq ≤ K * n` implies `sstar ≤ K^2 * ab`.
- `paley_alignment_h_bound`: `D ≤ (M + N) * P * Q / (M * N)` implies
  `M * N / (M + N) ≤ P * Q / D`.
- `paley_second_moment_bound`: algebraic substitution of the ratio-energy and
  contracted step-set bounds into the shift second moment `∑ π(z)^2`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Two integer displacement vectors in `(-H, H)^2` with determinant divisible
by `p > 2 * H^2` have zero determinant, so points in each difference fiber lie
on a single real line. -/
theorem paley_diff_set_collinear (H p dx1 dy1 dx2 dy2 : ℤ)
    (hH : 0 ≤ H) (hp : 2 * H ^ 2 < p)
    (hdx1 : |dx1| < H) (hdy1 : |dy1| < H)
    (hdx2 : |dx2| < H) (hdy2 : |dy2| < H)
    (hdvd : p ∣ dx1 * dy2 - dx2 * dy1) :
    dx1 * dy2 = dx2 * dy1 := by
  have h1 : |dx1 * dy2| ≤ H ^ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg dx1, abs_nonneg dy2]
  have h2 : |dx2 * dy1| ≤ H ^ 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg dx2, abs_nonneg dy1]
  have hdet : |dx1 * dy2 - dx2 * dy1| < p := by
    have htri : |dx1 * dy2 - dx2 * dy1| ≤ |dx1 * dy2| + |dx2 * dy1| :=
      abs_sub _ _
    linarith
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have habs : 1 ≤ |k| := Int.one_le_abs hne
    have hp0 : 0 < p := by nlinarith
    have hmul : p ≤ |p * k| := by
      rw [abs_mul, abs_of_pos hp0]
      nlinarith
    rw [← hk] at hmul
    linarith
  linarith [show dx1 * dy2 - dx2 * dy1 = 0 by rw [hk, hk0, mul_zero]]

/-- From a fiber size upper bound `O(1 + H / r)`, the difference set has size
at least `H^2 / (1 + H / r)`, which dominates `(1 / 2) * H * min H r`. -/
theorem paley_fiber_size_lower (H r : ℝ) (hH : 0 < H) (hr : 0 < r) :
    H * min H r ≤ 2 * (H ^ 2 / (1 + H / r)) := by
  have hden : 0 < 1 + H / r := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden]
  by_cases h : H ≤ r
  · rw [min_eq_left h]
    have hHr : H / r ≤ 1 := (div_le_one hr).mpr h
    nlinarith
  · push_neg at h
    rw [min_eq_right h.le]
    have hmul : r * (H / r) = H := mul_div_cancel₀ H hr.ne'
    have h1 : H * r * (1 + H / r) = H * r + H ^ 2 := by
      calc H * r * (1 + H / r) = H * r + H * (r * (H / r)) := by ring
        _ = H * r + H ^ 2 := by rw [hmul]; ring
    rw [h1]
    nlinarith

/-- Two applications of Ruzsa's triangle inequality with cover doubling `K`
bound `|P - cQ| ≤ K^2 * |A - cB|`. -/
theorem paley_ruzsa_step_bound (m n pa ab bq sstar K : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hab : 0 ≤ ab) (hK : 0 ≤ K)
    (hruzsa : sstar * (m * n) ≤ pa * ab * bq)
    (hpa : pa ≤ K * m) (hbq : bq ≤ K * n)
    (hbq0 : 0 ≤ bq) :
    sstar ≤ K ^ 2 * ab := by
  have hmn : 0 < m * n := mul_pos hm hn
  have hprod : pa * bq ≤ K ^ 2 * (m * n) := by
    calc pa * bq ≤ (K * m) * (K * n) := mul_le_mul hpa hbq hbq0 (by positivity)
      _ = K ^ 2 * (m * n) := by ring
  have hstep : sstar * (m * n) ≤ K ^ 2 * ab * (m * n) := by
    calc sstar * (m * n) ≤ pa * ab * bq := hruzsa
      _ = (pa * bq) * ab := by ring
      _ ≤ (K ^ 2 * (m * n)) * ab := mul_le_mul_of_nonneg_right hprod hab
      _ = K ^ 2 * ab * (m * n) := by ring
  exact le_of_mul_le_mul_right hstep hmn

/-- Aligning a longest coordinate of each progression of lengths `M, N` gives
`h = |P||Q| / |P - cQ| ≥ M * N / (M + N)`. -/
theorem paley_alignment_h_bound (M N P Q D : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hD : 0 < D)
    (hdiff : D ≤ (M + N) * P * Q / (M * N)) :
    M * N / (M + N) ≤ P * Q / D := by
  have hMN : 0 < M * N := mul_pos hM hN
  have hsum : 0 < M + N := add_pos hM hN
  rw [div_le_div_iff₀ hsum hD]
  have h1 : D * (M * N) ≤ (M + N) * P * Q := by
    exact (le_div_iff₀ hMN).mp hdiff
  linarith

/-- Combining the multiplicative energy estimate `E ≤ C * (w*s*logp + w^2*s^2/p)`
with `|D| ≥ h / L^(2R)`, `w ≤ K * h`, `h ≤ s`, and `1 ≤ logp` yields the shift
second-moment bound. -/
theorem paley_second_moment_bound (E w s D h L p logp C K : ℝ) (R : ℕ)
    (hw : 0 < w) (hs : 0 < s) (hh : 0 < h)
    (hL : 0 < L) (hp : 0 < p) (hC : 0 ≤ C) (hK : 1 ≤ K) (hlogp : 1 ≤ logp)
    (hE : E ≤ C * (w * s * logp + w ^ 2 * s ^ 2 / p))
    (hD_lo : h / L ^ (2 * R) ≤ D)
    (hw_hi : w ≤ K * h) (hs_lo : h ≤ s)
    (hL_ge : 1 ≤ L ^ (4 * R)) :
    E / (s ^ 2 * D ^ 2) + 1 / s ^ 2 ≤
      (C * K ^ 2 + 1) * L ^ (4 * R) * (logp / (h * s) + 1 / p) := by
  have hD_sq : h ^ 2 / L ^ (4 * R) ≤ D ^ 2 := by
    have hpow : (L ^ (2 * R)) ^ 2 = L ^ (4 * R) := by
      rw [← pow_mul]
      ring_nf
    calc h ^ 2 / L ^ (4 * R) = (h / L ^ (2 * R)) ^ 2 := by rw [div_pow, hpow]
      _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD_lo 2
  have h1 : E / (s ^ 2 * D ^ 2) ≤
      C * K ^ 2 * L ^ (4 * R) * (logp / (h * s) + 1 / p) := by
    have hden_pos : 0 < s ^ 2 * (h ^ 2 / L ^ (4 * R)) := by positivity
    have hden_le : s ^ 2 * (h ^ 2 / L ^ (4 * R)) ≤ s ^ 2 * D ^ 2 := by
      exact mul_le_mul_of_nonneg_left hD_sq (sq_nonneg s)
    have hE_K : E ≤ C * K ^ 2 * (h * s * logp + h ^ 2 * s ^ 2 / p) := by
      have hw_K : w ≤ K ^ 2 * h := by nlinarith
      have hw2_K : w ^ 2 ≤ K ^ 2 * h ^ 2 := by nlinarith
      have hterm1 : w * s * logp ≤ K ^ 2 * (h * s * logp) := by
        have hpos : 0 ≤ s * logp := by positivity
        have hmul := mul_le_mul_of_nonneg_right hw_K hpos
        linarith
      have hterm2 : w ^ 2 * s ^ 2 / p ≤ K ^ 2 * (h ^ 2 * s ^ 2 / p) := by
        have hnum : w ^ 2 * s ^ 2 ≤ K ^ 2 * (h ^ 2 * s ^ 2) := by
          nlinarith [sq_nonneg s]
        calc w ^ 2 * s ^ 2 / p ≤ K ^ 2 * (h ^ 2 * s ^ 2) / p :=
              div_le_div_of_nonneg_right hnum hp.le
          _ = K ^ 2 * (h ^ 2 * s ^ 2 / p) := by ring
      nlinarith
    calc E / (s ^ 2 * D ^ 2)
        ≤ C * K ^ 2 * (h * s * logp + h ^ 2 * s ^ 2 / p) / (s ^ 2 * (h ^ 2 / L ^ (4 * R))) :=
          div_le_div₀ (by positivity) hE_K hden_pos hden_le
      _ = C * K ^ 2 * L ^ (4 * R) * (logp / (h * s) + 1 / p) := by
          field_simp
  have h2 : 1 / s ^ 2 ≤ L ^ (4 * R) * (logp / (h * s) + 1 / p) := by
    have hhs : h * s ≤ s ^ 2 := by nlinarith
    have hinv : 1 / s ^ 2 ≤ 1 / (h * s) := one_div_le_one_div_of_le (by positivity) hhs
    have hlog : 1 / (h * s) ≤ logp / (h * s) :=
      div_le_div_of_nonneg_right hlogp (by positivity)
    have hnonneg : 0 ≤ 1 / p := by positivity
    nlinarith [show 0 ≤ logp / (h * s) by positivity]
  linarith

end ArkLib.Research.ProximityGap.Frontier
