/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# A resonant contact bound on the first-prime quarter-rate list
(`quarter-first-resonant-collisions.md`)

Standalone Mathlib-only formalization of the order-variance completing-the-square inequality,
the four-anchor quadratic envelope at `(a, c) = (299/1000, 798/100)`, the exterior-word
Cauchy-Schwarz exclusion, and exact `540,145,824`-error parameter checks from
`docs/research/proximity-gap/quarter-first-resonant-collisions.md`
(`scripts/probes/probe_quarter_first_resonant_collisions.py`):

1. **`order_variance_from_tangent`:** for any finite grid `X` (`|X| = n > 0`), orders `o : X -> R`,
   and real `j`, proves `E[(o - mean o)^2] <= J + 1/4` from
   `E[o^2 - o - 1 - (2 j o - j (j + 1) - 1)] <= J` (completing the square at `j + 1/2`).
2. **`exterior_word_cs_exclusion`:** if `Var(o) <= J + 1/4`, cropped occupancy has `E p = s` and
   `Var(p) <= V0`, and `sqrt((J + 1/4) V0) < s Z - w`, then `E[p o] > w`
   (in squared form, no `sqrt`), contradicting `E[p o] <= w`.
3. **`resonant_four_anchor_envelope`:** at `(a, c) = (299/1000, 798/100)` and
   `F(u) = 1 - (1 - u)^4`, proves `F(u) <= a + c u^2` for all `u : ℚ`,
   `4 u <= 3 a + c u^2` for all `u`, and
   `F'(s) <= 2 c s` for all `s >= 9939 / 20000` (with `s <= 1`).
4. **`quarter_resonant_params`:** verifies `n = 2^30`, `s = 9939/20000`, `61/125 < s`,
   `4 floor(n/40) + 21 < n`, `e = 540,145,824`, `M = n - 1000`, exact rank upper bound
   `< 1,073,091,969` (so integer rank `<= 1,073,091,968`), nullity
   `M - 1,073,091,968 = 648,856`, and `62 * 1654 + 5 = 102,553 < 648,857`.

This file does NOT formalize scalarization, the quartic primary / order-6000 low-weight tests,
the 80-interval order-50,000 quotient certificate, the tame split-fiber bound, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterFirstResonantCollisions

open Finset

/-! ### 1. Order variance bound from the tangent excess `J` -/

theorem order_variance_from_tangent {α : Type*} (X : Finset α) (o : α → ℝ) (j J : ℝ)
    (hn : 0 < X.card)
    (hJ : (∑ x ∈ X, (o x ^ 2 - o x - 1 - (2 * j * o x - j * (j + 1) - 1))) / (X.card : ℝ) ≤ J) :
    let mu := (∑ x ∈ X, o x) / (X.card : ℝ)
    (∑ x ∈ X, (o x - mu) ^ 2) / (X.card : ℝ) ≤ J + 1 / 4 := by
  dsimp only
  set n : ℝ := (X.card : ℝ)
  set mu : ℝ := (∑ x ∈ X, o x) / n
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hsum_mu : ∑ x ∈ X, o x = n * mu := by
    dsimp only [mu]; field_simp [ne_of_gt hn_pos]
  have hvar_min : ∑ x ∈ X, (o x - mu) ^ 2 ≤ ∑ x ∈ X, (o x - (j + 1 / 2)) ^ 2 := by
    have hdiff : ∑ x ∈ X, (o x - (j + 1 / 2)) ^ 2 - ∑ x ∈ X, (o x - mu) ^ 2 =
        n * (mu - (j + 1 / 2)) ^ 2 := by
      have ht : ∀ x ∈ X, (o x - (j + 1 / 2)) ^ 2 - (o x - mu) ^ 2 =
          2 * (mu - (j + 1 / 2)) * o x + ((j + 1 / 2) ^ 2 - mu ^ 2) := fun _ _ => by ring
      rw [← sum_sub_distrib, sum_congr rfl ht, sum_add_distrib, ← mul_sum, hsum_mu,
        sum_const, nsmul_eq_mul]
      ring
    linarith [mul_nonneg hn_pos.le (sq_nonneg (mu - (j + 1 / 2)))]
  have hsq_id : ∀ x ∈ X,
      (o x - (j + 1 / 2)) ^ 2 =
      (o x ^ 2 - o x - 1 - (2 * j * o x - j * (j + 1) - 1)) + 1 / 4 := fun _ _ => by ring
  have hsum_eq : ∑ x ∈ X, (o x - (j + 1 / 2)) ^ 2 =
      ∑ x ∈ X, (o x ^ 2 - o x - 1 - (2 * j * o x - j * (j + 1) - 1)) + n * (1 / 4) := by
    rw [sum_congr rfl hsq_id, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hJsum : ∑ x ∈ X, (o x ^ 2 - o x - 1 - (2 * j * o x - j * (j + 1) - 1)) ≤ n * J :=
    (div_le_iff₀ hn_pos).mp hJ |> fun h => by linarith
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-! ### 2. Exterior-word Cauchy-Schwarz exclusion (square-root-free) -/

private lemma cauchy_schwarz_finset {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (∑ x ∈ S, f x * g x) ^ 2 ≤ (∑ x ∈ S, f x ^ 2) * (∑ x ∈ S, g x ^ 2) := by
  set A : ℝ := ∑ x ∈ S, f x ^ 2
  set B : ℝ := ∑ x ∈ S, f x * g x
  set C : ℝ := ∑ x ∈ S, g x ^ 2
  have hC_nn : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B + lam ^ 2 * C := fun lam => by
    have hnn : 0 ≤ ∑ x ∈ S, (f x - lam * g x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have ht : ∀ x ∈ S, (f x - lam * g x) ^ 2 =
        f x ^ 2 - 2 * lam * (f x * g x) + lam ^ 2 * g x ^ 2 := fun _ _ => by ring
    rw [sum_congr rfl ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hnn
    exact hnn
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad ((A + 1) / (2 * B))
      rw [hC0] at h1
      have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      linarith
    rw [hB0, hC0]; norm_num
  · have hCp : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have h1 := hquad (B / C)
    have h2 : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC0]; ring
    nlinarith

theorem exterior_word_cs_exclusion {α : Type*} (X : Finset α) (p o : α → ℝ)
    (s Z w J V0 : ℝ)
    (hn : 0 < X.card) (hV0_nn : 0 ≤ V0)
    (hp_sum : ∑ x ∈ X, p x = (X.card : ℝ) * s)
    (hZ : (X.card : ℝ) * Z ≤ ∑ x ∈ X, o x)
    (hvarO : ∑ x ∈ X, (o x - (∑ y ∈ X, o y) / (X.card : ℝ)) ^ 2 ≤ (X.card : ℝ) * (J + 1 / 4))
    (hvarP : ∑ x ∈ X, (p x - s) ^ 2 ≤ (X.card : ℝ) * V0)
    (hs_nn : 0 ≤ s) (hgap : 0 ≤ s * Z - w)
    (hstrict : (J + 1 / 4) * V0 < (s * Z - w) ^ 2) :
    w < (∑ x ∈ X, p x * o x) / (X.card : ℝ) := by
  set n : ℝ := (X.card : ℝ)
  set mu : ℝ := (∑ y ∈ X, o y) / n
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hmu : Z ≤ mu := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hcov : ∑ x ∈ X, p x * o x - n * s * mu = ∑ x ∈ X, (p x - s) * (o x - mu) := by
    have ht : ∀ x ∈ X, (p x - s) * (o x - mu) = p x * o x - mu * p x - s * o x + s * mu :=
      fun _ _ => by ring
    have hso : ∑ x ∈ X, o x = n * mu := by dsimp only [mu]; field_simp [ne_of_gt hn_pos]
    rw [sum_congr rfl ht, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, hp_sum, hso, sum_const, nsmul_eq_mul]
    ring
  have hcs := cauchy_schwarz_finset X (fun x => p x - s) (fun x => o x - mu)
  have hbound : (∑ x ∈ X, (p x - s) * (o x - mu)) ^ 2 ≤ n ^ 2 * ((J + 1 / 4) * V0) := by
    calc (∑ x ∈ X, (p x - s) * (o x - mu)) ^ 2
      ≤ (∑ x ∈ X, (p x - s) ^ 2) * (∑ x ∈ X, (o x - mu) ^ 2) := hcs
      _ ≤ (n * V0) * (n * (J + 1 / 4)) := mul_le_mul hvarP hvarO
            (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hn_pos.le hV0_nn)
      _ = n ^ 2 * ((J + 1 / 4) * V0) := by ring
  have hlt : n * s * Z - ∑ x ∈ X, p x * o x < n * (s * Z - w) := by
    have h1 : n * s * Z - ∑ x ∈ X, p x * o x ≤ -(∑ x ∈ X, (p x - s) * (o x - mu)) := by
      have : n * s * Z ≤ n * s * mu := mul_le_mul_of_nonneg_left hmu (mul_nonneg hn_pos.le hs_nn)
      linarith
    have h2 : (-(∑ x ∈ X, (p x - s) * (o x - mu))) ^ 2 < (n * (s * Z - w)) ^ 2 := by
      rw [neg_sq]
      calc (∑ x ∈ X, (p x - s) * (o x - mu)) ^ 2
        ≤ n ^ 2 * ((J + 1 / 4) * V0) := hbound
        _ < n ^ 2 * (s * Z - w) ^ 2 := mul_lt_mul_of_pos_left hstrict (sq_pos_of_pos hn_pos)
        _ = (n * (s * Z - w)) ^ 2 := by ring
    nlinarith [mul_nonneg hn_pos.le hgap]
  exact (lt_div_iff₀ hn_pos).mpr (by linarith)

/-! ### 3. Four-anchor envelope at `(a, c) = (299/1000, 798/100)` -/

theorem resonant_four_anchor_envelope (u s : ℚ)
    (hs0 : 9939 / 20000 ≤ s) (hs1 : s ≤ 1) :
    let a : ℚ := 299 / 1000
    let c : ℚ := 798 / 100
    1 - (1 - u) ^ 4 ≤ a + c * u ^ 2 ∧
    4 * u ≤ 3 * a + c * u ^ 2 ∧
    4 * (1 - s) ^ 3 ≤ 2 * c * s := by
  dsimp only
  have hlow : 1 - (1 - u) ^ 4 ≤ 299 / 1000 + 798 / 100 * u ^ 2 := by
    set x : ℚ := 151 / 1000
    have hconc : (1 - (1 - u) ^ 4) ≤ (1 - (1 - x) ^ 4) + 4 * (1 - x) ^ 3 * (u - x) := by
      have hfac : (1 - (1 - x) ^ 4) + 4 * (1 - x) ^ 3 * (u - x) - (1 - (1 - u) ^ 4) =
          (u - x) ^ 2 * ((2 - x - u) ^ 2 + 2 * (1 - x) ^ 2) := by ring
      have : 0 ≤ (u - x) ^ 2 * ((2 - x - u) ^ 2 + 2 * (1 - x) ^ 2) := by positivity
      linarith
    have hgap : (1 - (1 - x) ^ 4) + 4 * (1 - x) ^ 3 * (u - x) ≤
        299 / 1000 + 798 / 100 * u ^ 2 := by
      nlinarith [sq_nonneg (u - 153 / 1000)]
    exact le_trans hconc hgap
  have hhi : 4 * u ≤ 3 * (299 / 1000) + 798 / 100 * u ^ 2 := by
    nlinarith [sq_nonneg (798 / 100 * u - 2)]
  have hder : 4 * (1 - s) ^ 3 ≤ 2 * (798 / 100) * s := by
    have h1 : (1 - s) ^ 3 ≤ (1 - (9939 / 20000 : ℚ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  exact ⟨hlow, hhi, hder⟩

/-! ### 4. Exact parameters at `540,145,824` safe errors -/

theorem quarter_resonant_params :
    let n : ℕ := 2 ^ 30
    let R : ℚ := 1 / 4
    let s : ℚ := 9939 / 20000
    let J : ℚ := 131 / 1000
    let a : ℚ := 299 / 1000
    let c : ℚ := 798 / 100
    let M : ℚ := (n - 1000 : ℕ)
    let rankBound : ℚ := 5 + (n : ℚ) * ((1 - (1 - s) ^ 4) + a * J +
      c * (R + (1 + J) / M - s ^ 2) + (6 * (1 + J) + 4 * J) / M)
    (61 : ℚ) / 125 < s ∧
    4 * (n / 40) + 21 < n ∧
    (n - 540145824 : ℚ) ≥ s * (n : ℚ) - 1 ∧
    rankBound < 1073091969 ∧
    (n - 1000) - 1073091968 = 648856 ∧
    62 * 1654 + 5 = 102553 ∧
    102553 < 648857 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterFirstResonantCollisions
