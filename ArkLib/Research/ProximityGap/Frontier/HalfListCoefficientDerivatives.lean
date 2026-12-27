/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Half-rate list safety from coefficient derivatives (`half-list-coefficient-derivatives.md`)

Standalone Mathlib-only formalization of the content-order inequalities, derivative-site cost
monotonicity, weighted mean-order bound (1), and exact primary parameters in
`docs/research/proximity-gap/half-list-coefficient-derivatives.md`:

1. **`content_order_cap_and_H`:** from `(h = 0 → o ≤ a)` and `(0 < h → o ≤ h + a + 1)`, deduce
   `(o : ℤ) - a ≤ 2 * h` and `contentH a o ≤ h` where
   `contentH a o = if o ≤ a then 0 else max 1 (o - a - 1)`.
2. **`site_cost_mono_in_h`:** for `p ∈ [0, 1]` and `h` satisfying the content constraint,
   `(contentH a o : ℝ) + p * (Qj a j o : ℝ) ≤ (h : ℝ) + p * (siteOrd j o h : ℝ)`.
3. **`mean_order_content_bound`:** combining `E[p o] ≤ s + E/n - (1 - s) c/n + σ K / 2`,
   `s E[o] - σ K / 2 ≤ E[p o]`, and `E[o] - a ≤ 2 c / n` (for `s ≤ 1`) yields
   `(s + (1 - s) / 2) * E[o] ≤ s + E/n + (1 - s) * a / 2 + σ * K`.
4. **`deleted_root_count_le_sq`:** for all `a ≤ b0`, `∑_{j=0}^{a} (a - j) ≤ b0^2`.
5. **`half_coeff_deriv_params`:** exact checks for `n = 2^30`, `d = n/2 - 1`,
   `t = ⌊√(nd)⌋ - 500,000 = 758,750,124`, `n - t = 314,991,700`, `L = 54,000`, `b0 = 15`,
   `2 L + b0 = 108,015`, and primary surplus `slots(11 t, 2, d) - n * interpRank 11 2 =
   308,544,294`.

Note: Standalone inequalities and primary parameter checks only. They do not formalize
scalarization, the vertical-derivative order lemma `U A_m + Z B_m = 0`, the primitive
factorization `B = C(X) B_0(X, Y)`, the adaptive secondary interpolation boards in
`probe_half_list_coefficient_derivatives.py`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.HalfListCoefficientDerivatives

open Finset
open scoped BigOperators

/-- Vertical-derivative order floor `φ_j(o) = max(o - 1 - j, 1_{o ≥ j + 1})`. -/
def phi (j o : ℕ) : ℕ := max (o - 1 - j) (if o ≥ j + 1 then 1 else 0)

/-- Minimum content multiplicity forced by local order `o` and `Y`-degree `a`. -/
def contentH (a o : ℕ) : ℕ := if o ≤ a then 0 else max 1 (o - a - 1)

/-- Content-adjusted vertical-derivative order `Q_j(o)`. -/
def Qj (a j o : ℕ) : ℕ := if o ≤ a then phi j o else o - j - 1 - contentH a o

/-- Actual site order lower bound on `∂_Y^j B_0` at content multiplicity `h`. -/
def siteOrd (j o h : ℕ) : ℕ := if h = 0 then phi j o else o - j - 1 - h

/-- Content multiplicity forces `(o : ℤ) - a ≤ 2 * h` and `contentH a o ≤ h`. -/
theorem content_order_cap_and_H (a o h : ℕ)
    (h0 : h = 0 → o ≤ a) (hpos : 0 < h → o ≤ h + a + 1) :
    (o : ℤ) - (a : ℤ) ≤ 2 * (h : ℤ) ∧ contentH a o ≤ h := by
  unfold contentH
  by_cases hh : h = 0
  · subst hh; have := h0 rfl; simp only [this, ↓reduceIte]; omega
  · have := hpos (Nat.pos_of_ne_zero hh)
    split_ifs <;> omega

/-- Site cost `h + p * siteOrd j o h` is minimized at `h = contentH a o` for `p ∈ [0, 1]`. -/
theorem site_cost_mono_in_h (a j o h : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : h = 0 → o ≤ a) (hpos : 0 < h → o ≤ h + a + 1) :
    (contentH a o : ℝ) + p * (Qj a j o : ℝ) ≤ (h : ℝ) + p * (siteOrd j o h : ℝ) := by
  have hH_le : contentH a o ≤ h := (content_order_cap_and_H a o h h0 hpos).2
  have hgap : Qj a j o ≤ siteOrd j o h + (h - contentH a o) := by
    unfold Qj siteOrd contentH
    by_cases hh : h = 0
    · subst hh; have := h0 rfl; simp [this]
    · by_cases hoa : o ≤ a
      · have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh
        simp only [hoa, hh, ↓reduceIte, Nat.sub_zero]
        unfold phi
        refine max_le (by omega) ?_
        split_ifs <;> omega
      · simp only [hoa, hh, ↓reduceIte]; omega
  have hgap_r : (Qj a j o : ℝ) - (siteOrd j o h : ℝ) ≤ (h : ℝ) - (contentH a o : ℝ) := by
    have hnat : Qj a j o ≤ siteOrd j o h + (h - contentH a o) := hgap
    have hr : (Qj a j o : ℝ) ≤ (siteOrd j o h : ℝ) + ((h - contentH a o : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hH_le] at hr
    linarith
  have hH_r : 0 ≤ (h : ℝ) - (contentH a o : ℝ) := by
    have : (contentH a o : ℝ) ≤ (h : ℝ) := by exact_mod_cast hH_le
    linarith
  nlinarith

/-- Content-aware mean contact order inequality (1) from `half-list-coefficient-derivatives.md`. -/
theorem mean_order_content_bound {s E c n a σ K Eo Epo : ℝ}
    (hs1 : s ≤ 1)
    (hup : Epo ≤ s + E / n - (1 - s) * c / n + σ * K / 2)
    (hlo : s * Eo - σ * K / 2 ≤ Epo)
    (hc : Eo - a ≤ 2 * c / n) :
    (s + (1 - s) / 2) * Eo ≤ s + E / n + (1 - s) * a / 2 + σ * K := by
  have h1s : 0 ≤ 1 - s := by linarith
  have hmul : (1 - s) * (Eo - a) / 2 ≤ (1 - s) * (2 * c / n) / 2 := by nlinarith
  have hsimp : (1 - s) * (2 * c / n) / 2 = (1 - s) * c / n := by ring
  linarith

/-- Root-count deletion bound `∑_{j=0}^{a} (a - j) ≤ b0^2` for `a ≤ b0`. -/
theorem deleted_root_count_le_sq (a b0 : ℕ) (ha : a ≤ b0) :
    ∑ j ∈ range (a + 1), (a - j) ≤ b0 ^ 2 := by
  have hsum : ∀ k : ℕ, ∑ j ∈ range (k + 1), (k - j) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ']
      simp only [Nat.sub_zero, show ∀ m, k + 1 - (m + 1) = k - m from fun m => by omega]
      rw [ih]
      have hev1 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have hev2 : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
      rw [show k + 1 + 1 = k + 2 by omega]
      have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
  rw [hsum a]
  have htri : a * (a + 1) / 2 ≤ a ^ 2 := by
    rcases a with _ | a
    · simp
    · rw [show a + 1 + 1 = a + 2 by omega]
      have hmul : (a + 1) * (a + 2) ≤ 2 * (a + 1) ^ 2 := by nlinarith
      omega
  have hsq : a ^ 2 ≤ b0 ^ 2 := Nat.pow_le_pow_left ha 2
  exact htri.trans hsq

/-- Interpolation rank function matching `probe_sixteenth_list_adaptive_quotient.py`. -/
def interpRank (order cap : ℕ) : ℕ :=
  if order = 0 then 0 else
  let a := min (order / 2) cap
  let savings :=
    a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) / 2 +
      a * (a - 1) * (2 * a - 1) / 3
  (cap + 1) * order * (order + 1) / 2 - savings

/-- Exact slot count for derivative cap `cap ≤ 2`. -/
def slotsSmall (w cap d : ℕ) : ℕ :=
  ∑ p ∈ range (cap + 1),
    if w ≤ (d - 1) * p then 0 else
      let room := w - (d - 1) * p
      let h := (room + d - 1) / d
      h * room - d * h * (h - 1) / 2

/-- Primary parameter checks for `half-list-coefficient-derivatives.md`. -/
theorem half_coeff_deriv_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 2 - 1
    let t : ℕ := 758750124
    let t0 : ℕ := t + 500000
    let L : ℕ := 54000
    let P : ℕ := 11 * t
    let b0 : ℕ := (P - 1) / (d - 1)
    t0 * t0 ≤ n * d ∧ n * d < (t0 + 1) * (t0 + 1) ∧
    n - t = 314991700 ∧
    b0 = 15 ∧
    2 * L + b0 = 108015 ∧
    slotsSmall P 2 d - n * interpRank 11 2 = 308544294 := by
  have hs : slotsSmall (11 * 758750124) 2 (2 ^ 30 / 2 - 1) =
      308544294 + 2 ^ 30 * interpRank 11 2 := by decide
  dsimp only
  rw [hs]
  norm_num

end ProximityGap.HalfListCoefficientDerivatives
