/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Gram Bound with the Diagonal Removed

Formalizes the elementary inequalities and algebraic identities behind the
off-diagonal Gram bound `S_r^2 + S_{2r} ≤ V_r` and the moving-multiplier
four-trace estimate `V_r ≤ (B - 1) * p + O_r(1 + p^3 * m^{-r})`.

Main results:
- `paley_gram_diag_ineq`: for every `r ≥ 1` and `t ≥ 0`,
  `r * t^(r - 1) ≤ 1 + (r - 1) * t^r`.
- `paley_gram_B_at_r5`: for `r = 5` (`D = 8`), `B = D*(D-1)*(D-3)/(3*D-4) = 14`,
  so `B - 1 = 13`.
- `paley_gram_quadratic_r5`: at `D = 8`, `a = 14/5`, `N = 28`, `C = 50`,
  the quadratic equals `M^2 - 14^2`, which is at least `14 * (M - 14)` for
  `M ≥ 14`.
- `paley_gram_quadratic_general`: for any `D > 3` and `M ≥ B`, the
  four-trace quadratic with `a = B / (D - 3)` is at least `B * (M - B)`.
- `paley_gram_six_sites_identity`: exact algebraic identity for the
  repeated-label contribution in the six-sampled-sites fourth-power expansion.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Bernoulli-type diagonal inequality `r * t^(r - 1) ≤ 1 + (r - 1) * t^r`
used to keep the bonus term `S_{2r}` on the left of `S_r^2 + S_{2r} ≤ V_r`. -/
theorem paley_gram_diag_ineq (r : ℕ) (hr : 1 ≤ r) (t : ℝ) (ht : 0 ≤ t) :
    (r : ℝ) * t ^ (r - 1) ≤ 1 + ((r - 1 : ℕ) : ℝ) * t ^ r := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hpow : 0 ≤ (t - 1) * (t ^ k - 1) := by
      by_cases h : t ≤ 1
      · have htk : t ^ k ≤ 1 := pow_le_one₀ ht h
        nlinarith
      · push Not at h
        have htk : 1 ≤ t ^ k := one_le_pow₀ h.le
        nlinarith
    have hid :
        (1 + (k : ℝ) * t ^ (k + 1)) - ((k + 1 : ℝ) * t ^ k) =
          t * (1 + ((k - 1 : ℕ) : ℝ) * t ^ k - (k : ℝ) * t ^ (k - 1)) +
            (t - 1) * (t ^ k - 1) := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      rw [hk1]
      push_cast
      ring
    have hih : 0 ≤ 1 + ((k - 1 : ℕ) : ℝ) * t ^ k - (k : ℝ) * t ^ (k - 1) := by linarith
    have hgoal : 0 ≤ (1 + (k : ℝ) * t ^ (k + 1)) - ((k + 1 : ℝ) * t ^ k) := by
      rw [hid]
      exact add_nonneg (mul_nonneg ht hih) hpow
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using sub_nonneg.mp hgoal

/-- At `r = 5` (`D = 2*r - 2 = 8`), the leading constant `B - 1` equals `13`. -/
theorem paley_gram_B_at_r5 :
    let D : ℚ := 8
    let B : ℚ := D * (D - 1) * (D - 3) / (3 * D - 4)
    B = 14 ∧ B - 1 = 13 := by
  norm_num

/-- At `D = 8`, choosing `a = B / (D - 3) = 14 / 5` simplifies the four-trace
quadratic to `M^2 - 14^2`, which is at least `14 * (M - 14)` for `M ≥ 14`. -/
theorem paley_gram_quadratic_r5 (M : ℚ) (hM : 14 ≤ M) :
    let D : ℚ := 8
    let B : ℚ := 14
    let a : ℚ := B / (D - 3)
    let N : ℚ := D * (D - 1) / 2
    let C : ℚ := (D - 3) * (D + 2)
    M ^ 2 + ((D + 2) * a - N) * M - C * a ^ 2 / 2 = M ^ 2 - 14 ^ 2 ∧
    B * (M - B) ≤ M ^ 2 + ((D + 2) * a - N) * M - C * a ^ 2 / 2 := by
  dsimp only
  constructor
  · ring
  · nlinarith

/-- General four-trace quadratic factorization: for any `D > 3`, setting
`B = D*(D-1)*(D-3)/(3*D-4)` and `a = B / (D - 3)` yields a quadratic that
vanishes at `M = B` and is at least `B * (M - B)` for all `M ≥ B`. -/
theorem paley_gram_quadratic_general (D M : ℚ) (hD : 3 < D)
    (hM : D * (D - 1) * (D - 3) / (3 * D - 4) ≤ M) :
    let B : ℚ := D * (D - 1) * (D - 3) / (3 * D - 4)
    let a : ℚ := B / (D - 3)
    let N : ℚ := D * (D - 1) / 2
    let C : ℚ := (D - 3) * (D + 2)
    B * (M - B) ≤ M ^ 2 + ((D + 2) * a - N) * M - C * a ^ 2 / 2 := by
  dsimp only
  have hD3 : D - 3 ≠ 0 := by linarith
  have h3D4 : 3 * D - 4 ≠ 0 := by linarith
  set B : ℚ := D * (D - 1) * (D - 3) / (3 * D - 4)
  set a : ℚ := B / (D - 3)
  set N : ℚ := D * (D - 1) / 2
  set C : ℚ := (D - 3) * (D + 2)
  have ha : a = D * (D - 1) / (3 * D - 4) := by
    simp only [a, B]
    field_simp
  have h1 : B = (D - 3) * a := by simp only [a]; field_simp [hD3]
  have ha_mul : (3 * D - 4) * a = D * (D - 1) := by rw [ha]; field_simp [h3D4]
  have hcoeff : (D + 2) * a - N = N - 2 * B := by
    rw [h1]
    simp only [N]
    linarith
  have hconst : C * a ^ 2 / 2 = B * (N - B) := by
    have h2 : N - B = (D + 2) * a / 2 := by linarith
    rw [h2, h1]
    simp only [C]
    ring
  have hfac : M ^ 2 + ((D + 2) * a - N) * M - C * a ^ 2 / 2 - B * (M - B) =
      (M - B) * ((M - B) + (N - B)) := by
    rw [hcoeff, hconst]
    ring
  have ha_pos : 0 ≤ a := by
    rw [ha]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hNB_pos : 0 ≤ N - B := by
    have hmul : 0 ≤ (D + 2) * a := mul_nonneg (by linarith) ha_pos
    linarith
  have hge : 0 ≤ (M - B) * ((M - B) + (N - B)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Exact algebraic identity rewriting the repeated-label terms in the
six-sampled-sites expansion of `E[X^4]`. -/
theorem paley_gram_six_sites_identity {K : Type*} [Field K] (J p X : K) :
    3 * J ^ 2 - 2 * J / p + (6 * J - 8 / p) * (X ^ 2 - J) =
      (6 * J - 8 / p) * X ^ 2 - 3 * J ^ 2 + 6 * J / p := by
  ring

end ArkLib.Research.ProximityGap.Frontier
