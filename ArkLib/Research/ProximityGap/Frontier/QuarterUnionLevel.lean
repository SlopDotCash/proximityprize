/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A divisibility test for any two partitions of the same union (`quarter-union-level.md`)

Standalone Mathlib-only formalization of the quadratic-form three-partition cap, the
`l`-torsion degree bound, the Gram-matrix determinant bounds, and the exact order-16 six-site
divisibility checks from `docs/research/proximity-gap/quarter-union-level.md`
(`scripts/probes/probe_quarter_union_level.py`):

1. **`quadratic_form_three_partition_cap`:** for `m > 0`, `0 <= 2 * t <= m`, and nonzero integers
   `a, b` with `m * (a^2 + b^2) + 2 * t * a * b = m`, proves:
   - `1 <= a^2 + b^2 - |a * b|`,
   - `|a| = 1 ∧ |b| = 1 ∧ a * b = -1 ∧ 2 * t = m` (so `(a, b) ∈ {(1, -1), (-1, 1)}`, hence at
     most three solutions up to simultaneous sign, with the third forcing `2 * t = m`).
2. **`lattice_vector_degree_bound`:** for `m > 0`, `0 <= 2 * t <= m`, and integers `a, b` with
   `(a, b) ≠ (0, 0)`, `2 * |a| <= l`, `2 * |b| <= l`, proves
   `0 < m * a^2 + 2 * t * a * b + m * b^2` and
   `4 * (m * a^2 + 2 * t * a * b + m * b^2) <= 3 * m * l^2`.
3. **`gram_det_and_order16_checks`:** proves `3 * m^2 <= 4 * (m^2 - t^2) <= 4 * m^2` for
   `0 <= 2 * t <= m`, `2 * t = m → 4 * (m^2 - t^2) = 3 * m^2 ∧ 2 ∣ m`, and verifies the exact
   order-16 six-site divisibility checks (`4 ∣ 612`, `3 ∣ 459`, `612 = 4 * 153`, `459 = 3 * 153`,
   `1056 + 352 + 176 + 88 = 1672`).

This file does NOT formalize the trigonal curve `y^3 = L_S(x)`, the elliptic quotient `Phi`, the
Tate-module scalar action, the Smith normal form divisibility `D^2 ∣ A^2`, the 10-orbit census,
or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterUnionLevel

/-! ### 1. Quadratic-form three-partition cap -/

theorem quadratic_form_three_partition_cap (m t a b : ℤ)
    (hm : 0 < m) (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ m)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : m * (a ^ 2 + b ^ 2) + 2 * t * a * b = m) :
    1 ≤ a ^ 2 + b ^ 2 - |a * b| ∧
    |a| = 1 ∧ |b| = 1 ∧ a * b = -1 ∧ 2 * t = m := by
  have ha1 : 1 ≤ |a| := Int.one_le_abs ha
  have hb1 : 1 ≤ |b| := Int.one_le_abs hb
  have hsq_a : |a| ^ 2 = a ^ 2 := sq_abs a
  have hsq_b : |b| ^ 2 = b ^ 2 := sq_abs b
  have habs : |a * b| = |a| * |b| := abs_mul a b
  have hge1 : 1 ≤ a ^ 2 + b ^ 2 - |a * b| := by
    have : 1 ≤ (|a| - |b|) ^ 2 + |a| * |b| := by nlinarith
    linarith
  have hlow : m * (a ^ 2 + b ^ 2 - |a * b|) ≤ m * (a ^ 2 + b ^ 2) + 2 * t * a * b := by
    have h1 : -m * |a * b| ≤ 2 * t * (a * b) := by
      have h2 : -|a * b| ≤ a * b := neg_abs_le _
      have h3 : 2 * t * (-|a * b|) ≤ 2 * t * (a * b) := by nlinarith
      nlinarith [abs_nonneg (a * b)]
    linarith
  have heq1 : a ^ 2 + b ^ 2 - |a * b| = 1 := by nlinarith
  have habs_a : |a| = 1 := by nlinarith [sq_nonneg (|a| - |b|)]
  have habs_b : |b| = 1 := by nlinarith [sq_nonneg (|a| - |b|)]
  have hab_abs : |a * b| = 1 := by rw [habs, habs_a, habs_b]; norm_num
  have hsum_sq : a ^ 2 + b ^ 2 = 2 := by nlinarith
  have hab_neg : a * b = -1 := by
    rcases eq_or_eq_neg_of_abs_eq hab_abs with h | h
    · rw [hsum_sq, mul_assoc, h] at heq; nlinarith
    · exact h
  have h2tm : 2 * t = m := by
    rw [hsum_sq, mul_assoc, hab_neg] at heq; nlinarith
  exact ⟨hge1, habs_a, habs_b, hab_neg, h2tm⟩

/-! ### 2. Lattice-vector degree bound `(m a^2 + 2 t a b + m b^2) / l^2 ∈ (0, 3 m / 4]` -/

theorem lattice_vector_degree_bound (m t l a b : ℤ)
    (hm : 0 < m) (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ m)
    (hne : a ≠ 0 ∨ b ≠ 0)
    (ha : 2 * |a| ≤ l) (hb : 2 * |b| ≤ l) :
    0 < m * a ^ 2 + 2 * t * a * b + m * b ^ 2 ∧
    4 * (m * a ^ 2 + 2 * t * a * b + m * b ^ 2) ≤ 3 * m * l ^ 2 := by
  have hsq_a : |a| ^ 2 = a ^ 2 := sq_abs a
  have hsq_b : |b| ^ 2 = b ^ 2 := sq_abs b
  have habs : |a * b| = |a| * |b| := abs_mul a b
  have hpos_q : 1 ≤ a ^ 2 + b ^ 2 - |a * b| := by
    have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    rcases hne with ha0 | hb0
    · have := Int.one_le_abs ha0; nlinarith [abs_nonneg b]
    · have := Int.one_le_abs hb0; nlinarith [abs_nonneg a]
  have hlow : m * (a ^ 2 + b ^ 2 - |a * b|) ≤ m * a ^ 2 + 2 * t * a * b + m * b ^ 2 := by
    have h2 : -|a * b| ≤ a * b := neg_abs_le _
    nlinarith [abs_nonneg (a * b)]
  have hup : m * a ^ 2 + 2 * t * a * b + m * b ^ 2 ≤ m * (a ^ 2 + b ^ 2 + |a * b|) := by
    have h2 : a * b ≤ |a * b| := le_abs_self _
    nlinarith [abs_nonneg (a * b)]
  have hbound : 4 * (a ^ 2 + b ^ 2 + |a * b|) ≤ 3 * l ^ 2 := by
    nlinarith [abs_nonneg a, abs_nonneg b]
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### 3. Gram determinant bounds and order-16 six-site divisibility checks -/

theorem gram_det_and_order16_checks (m t : ℤ)
    (hm : 0 ≤ m) (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ m) :
    3 * m ^ 2 ≤ 4 * (m ^ 2 - t ^ 2) ∧
    m ^ 2 - t ^ 2 ≤ m ^ 2 ∧
    (2 * t = m → 4 * (m ^ 2 - t ^ 2) = 3 * m ^ 2 ∧ 2 ∣ m) ∧
    (4 : ℤ) ∣ 612 ∧ 612 = 4 * 153 ∧
    (3 : ℤ) ∣ 459 ∧ 459 = 3 * 153 ∧
    1056 + 352 + 176 + 88 = (1672 : ℕ) := by
  refine ⟨by nlinarith, by nlinarith, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  intro h2t
  exact ⟨by nlinarith, ⟨t, by linarith⟩⟩

end ArkLib.Research.ProximityGap.Frontier.QuarterUnionLevel
