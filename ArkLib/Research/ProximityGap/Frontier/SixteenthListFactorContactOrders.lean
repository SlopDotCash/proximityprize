/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Choosing secondary multiplicities from the primary factor's contact order
(`sixteenth-list-factor-contact-orders.md`)

Standalone Mathlib-only formalization of the monomial row positive-part sum identity, the
concavity endpoint theorem for the quadratic lower bound `S(w, h) - S(w - D, h - v)`, the
Markov weighted-agreement population bound, and the exact `819,801,882`-error parameters from
`docs/research/proximity-gap/sixteenth-list-factor-contact-orders.md`
(`scripts/probes/probe_sixteenth_factor_contact_orders.py`):

1. **`positive_part_row_sum`:** for `d >= 1`, `z : ℕ`, `q = z / d`, `r = z % d`, `u = r / d`,
   proves the exact `ℚ` identity
   `∑ j ∈ range (q + 1), (z - j * d : ℚ) = (z^2 + d z) / (2 d) + (d / 2) u (1 - u)` and
   `0 <= (d / 2) u (1 - u) <= d / 8`.
2. **`quadratic_difference_concave`:** for `S(w, h) = ∑ k ∈ range (h + 1), ((w - k (d - 1))^2 +
   d (w - k (d - 1))) / (2 d)` and `w(D) = C - lam * D` (`v <= h`, `0 < d`), proves that whenever
   `v * lam^2 <= (h - v + 1) * (2 * lam + 1)`, the difference
   `f(D) = S(w(D), h) - S(w(D) - D, h - v)`
   satisfies `t * f(D1) + (1 - t) * f(D2) <= f(t * D1 + (1 - t) * D2)` for every `0 <= t <= 1`.
3. **`weighted_agreement_markov`:** for a finite group `G` with `X i <= r * t` for all `i ∈ G`,
   `∑ i ∈ G, X i >= |G| * (w + a * t)`, and `w < r * t`, proves
   `|G| * (a * t) <= |{i ∈ G | w <= X i}| * (r * t - w)`.
4. **`sixteenth_factor_contact_params`:** verifies `n = 2^30`, `d = n/16 - 1`,
   `t = (473 * n + 1999) / 2000 = 253,939,942`, `n - t = 819,801,882`, `P = 9 t`,
   `L = n / 13 = 82,595,524`, `b = (P - 1) / (d - 1) = 34`, `1,073,742 = 2 * 536,871`, and
   `4 L + b <= 2 n`.

This file does NOT formalize scalarization, the 256 weight-interval quotient tables, the local
contact rank `C(q, h)`, the mixed resultant, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthListFactorContactOrders

open Finset

/-! ### 1. Monomial row positive-part sum identity and `[0, d / 8]` remainder -/

theorem positive_part_row_sum (d z : ℕ) (hd : 1 ≤ d) :
    let q : ℕ := z / d
    let r : ℕ := z % d
    let u : ℚ := (r : ℚ) / (d : ℚ)
    ∑ j ∈ range (q + 1), ((z : ℚ) - (j : ℚ) * (d : ℚ)) =
      ((z : ℚ) ^ 2 + (d : ℚ) * (z : ℚ)) / (2 * (d : ℚ)) +
        (d : ℚ) / 2 * u * (1 - u) ∧
    0 ≤ (d : ℚ) / 2 * u * (1 - u) ∧
    (d : ℚ) / 2 * u * (1 - u) ≤ (d : ℚ) / 8 := by
  dsimp only
  have hdp : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hqr : (z : ℚ) = (d : ℚ) * (z / d : ℕ) + (z % d : ℕ) := by
    exact_mod_cast (Nat.div_add_mod z d).symm
  have hlin : ∀ k : ℕ,
      ∑ j ∈ range (k + 1), ((z : ℚ) - (j : ℚ) * (d : ℚ)) =
      ((k : ℚ) + 1) * (z : ℚ) - (k : ℚ) * ((k : ℚ) + 1) / 2 * (d : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin (z / d), hqr]
    field_simp [ne_of_gt hdp]
    ring
  · have hr0 : (0 : ℚ) ≤ (z % d : ℕ) := Nat.cast_nonneg _
    have hr1 : ((z % d : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast (Nat.mod_lt z hd).le
    have hu0 : 0 ≤ (z % d : ℕ) / (d : ℚ) := div_nonneg hr0 hdp.le
    have hu1 : (z % d : ℕ) / (d : ℚ) ≤ 1 := (div_le_one hdp).mpr hr1
    exact mul_nonneg (mul_nonneg (by linarith) hu0) (by linarith)
  · nlinarith [sq_nonneg ((z % d : ℕ) / (d : ℚ) - 1 / 2)]

/-! ### 2. Concavity endpoint theorem for `S(w, h) - S(w - D, h - v)` -/

private def Srow (d : ℚ) (w : ℚ) (h : ℕ) : ℚ :=
  ∑ k ∈ range (h + 1), ((w - (k : ℚ) * (d - 1)) ^ 2 + d * (w - (k : ℚ) * (d - 1))) / (2 * d)

private lemma Srow_jensen (d w1 w2 t : ℚ) (h : ℕ) (hd : 0 < d) :
    Srow d (t * w1 + (1 - t) * w2) h - (t * Srow d w1 h + (1 - t) * Srow d w2 h) =
      -((h + 1 : ℕ) : ℚ) * t * (1 - t) * (w2 - w1) ^ 2 / (2 * d) := by
  unfold Srow
  have hterm : ∀ k ∈ range (h + 1),
      ((t * w1 + (1 - t) * w2 - (k : ℚ) * (d - 1)) ^ 2 +
          d * (t * w1 + (1 - t) * w2 - (k : ℚ) * (d - 1))) / (2 * d) -
      (t * (((w1 - (k : ℚ) * (d - 1)) ^ 2 + d * (w1 - (k : ℚ) * (d - 1))) / (2 * d)) +
        (1 - t) * (((w2 - (k : ℚ) * (d - 1)) ^ 2 + d * (w2 - (k : ℚ) * (d - 1))) / (2 * d))) =
      -t * (1 - t) * (w2 - w1) ^ 2 / (2 * d) := by
    intro k _
    field_simp [ne_of_gt hd]
    ring
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_congr rfl hterm,
    sum_const, card_range, nsmul_eq_mul]
  ring

theorem quadratic_difference_concave (d C lam D1 D2 t : ℚ) (h v : ℕ)
    (hd : 0 < d) (hv : v ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hconc : (v : ℚ) * lam ^ 2 ≤ ((h - v + 1 : ℕ) : ℚ) * (2 * lam + 1)) :
    let f := fun D : ℚ => Srow d (C - lam * D) h - Srow d (C - lam * D - D) (h - v)
    t * f D1 + (1 - t) * f D2 ≤ f (t * D1 + (1 - t) * D2) := by
  dsimp only
  have h1 := Srow_jensen d (C - lam * D1) (C - lam * D2) t h hd
  have h2 := Srow_jensen d (C - lam * D1 - D1) (C - lam * D2 - D2) t (h - v) hd
  have heq1 : t * (C - lam * D1) + (1 - t) * (C - lam * D2) =
      C - lam * (t * D1 + (1 - t) * D2) := by ring
  have heq2 : t * (C - lam * D1 - D1) + (1 - t) * (C - lam * D2 - D2) =
      C - lam * (t * D1 + (1 - t) * D2) - (t * D1 + (1 - t) * D2) := by ring
  rw [heq1] at h1
  rw [heq2] at h2
  have hdiff :
      (Srow d (C - lam * (t * D1 + (1 - t) * D2)) h -
        Srow d (C - lam * (t * D1 + (1 - t) * D2) - (t * D1 + (1 - t) * D2)) (h - v)) -
      (t * (Srow d (C - lam * D1) h - Srow d (C - lam * D1 - D1) (h - v)) +
        (1 - t) * (Srow d (C - lam * D2) h - Srow d (C - lam * D2 - D2) (h - v))) =
      (((h - v + 1 : ℕ) : ℚ) * (2 * lam + 1) - (v : ℚ) * lam ^ 2) *
        t * (1 - t) * (D2 - D1) ^ 2 / (2 * d) := by
    have hhv : ((h + 1 : ℕ) : ℚ) = ((h - v + 1 : ℕ) : ℚ) + (v : ℚ) := by
      exact_mod_cast (show h + 1 = (h - v + 1) + v by omega)
    have hsub : (Srow d (C - lam * (t * D1 + (1 - t) * D2)) h -
        Srow d (C - lam * (t * D1 + (1 - t) * D2) - (t * D1 + (1 - t) * D2)) (h - v)) -
      (t * (Srow d (C - lam * D1) h - Srow d (C - lam * D1 - D1) (h - v)) +
        (1 - t) * (Srow d (C - lam * D2) h - Srow d (C - lam * D2 - D2) (h - v))) =
      (Srow d (C - lam * (t * D1 + (1 - t) * D2)) h -
        (t * Srow d (C - lam * D1) h + (1 - t) * Srow d (C - lam * D2) h)) -
      (Srow d (C - lam * (t * D1 + (1 - t) * D2) - (t * D1 + (1 - t) * D2)) (h - v) -
        (t * Srow d (C - lam * D1 - D1) (h - v) +
          (1 - t) * Srow d (C - lam * D2 - D2) (h - v))) := by ring
    rw [hsub, h1, h2, hhv]
    field_simp [ne_of_gt hd]
    ring
  have hnn : 0 ≤ (((h - v + 1 : ℕ) : ℚ) * (2 * lam + 1) - (v : ℚ) * lam ^ 2) *
      t * (1 - t) * (D2 - D1) ^ 2 / (2 * d) := by
    have hc : 0 ≤ ((h - v + 1 : ℕ) : ℚ) * (2 * lam + 1) - (v : ℚ) * lam ^ 2 := by linarith
    have ht' : 0 ≤ 1 - t := by linarith
    positivity
  linarith

/-! ### 3. Markov bound for weighted-agreement eligibility -/

theorem weighted_agreement_markov {α : Type*} (G : Finset α) (X : α → ℚ) (r t w a : ℚ)
    (hcap : ∀ i ∈ G, X i ≤ r * t)
    (hsum : (G.card : ℚ) * (w + a * t) ≤ ∑ i ∈ G, X i) :
    (G.card : ℚ) * (a * t) ≤
      ((G.filter (fun i => w ≤ X i)).card : ℚ) * (r * t - w) := by
  classical
  have hpt : ∀ i ∈ G, X i - w ≤ if w ≤ X i then r * t - w else 0 := by
    intro i hi
    split_ifs with hw
    · linarith [hcap i hi]
    · linarith
  have h1 : ∑ i ∈ G, (X i - w) ≤ ∑ i ∈ G, if w ≤ X i then r * t - w else 0 :=
    sum_le_sum hpt
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul] at h1
  linarith

/-! ### 4. Exact parameters at `819,801,882` safe errors -/

theorem sixteenth_factor_contact_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 16 - 1
    let t : ℕ := (473 * n + 1999) / 2000
    let P : ℕ := 9 * t
    let L : ℕ := n / 13
    let b : ℕ := (P - 1) / (d - 1)
    t = 253939942 ∧
    n - t = 819801882 ∧
    L = 82595524 ∧
    b = 34 ∧
    1073742 = 2 * 536871 ∧
    4 * L + b ≤ 2 * n := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SixteenthListFactorContactOrders
