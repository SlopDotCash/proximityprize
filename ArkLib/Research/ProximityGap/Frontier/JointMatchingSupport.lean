/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Joint Fourier support of the three complementary matchings (`joint-matching-support.md`)

Standalone Mathlib-only formalization of the sumset rank inequality, the cosine polynomial identity
on `[0, 1]`, the resulting `max(|z_1|, |z_2|, |z_4|) ≥ 9 / 25` lower bound, the quadratic
consequence `544 s^2 + 1250 s ≥ 2500 k - 70000`, and all eight exact least-integer table bounds at
`n = 2 ^ 30` from `docs/research/proximity-gap/joint-matching-support.md`:

1. **`interval_cosine_identity`:** for `x : ℝ`, proves
   `16 * x - 8 * (2 * x ^ 2 - 1) + (8 * x ^ 4 - 8 * x ^ 2 + 1) - 9 = 8 * x * (1 - x) ^ 2 * (x + 2)`,
   and `9 ≤ 16 * x - 8 * (2 * x ^ 2 - 1) + (8 * x ^ 4 - 8 * x ^ 2 + 1)` whenever `0 ≤ x`.
2. **`interval_max_abs_lower_bound`:** for `s : ℕ` (`1 ≤ s`) and `x : Fin s → ℝ` with
   `∀ a, 0 ≤ x a`, putting `z1 = (∑ a, x a) / s`, `z2 = (∑ a, (2 * (x a) ^ 2 - 1)) / s`, and
   `z4 = (∑ a, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) / s`, proves
   `9 / 25 ≤ max |z1| (max |z2| |z4|)`.
3. **`interval_quadratic_consequence`:** for `s k : ℝ`, if
   `(9 / 25) ^ 2 * s ^ 2 ≤ s ^ 2 + 2 * s - 4 * k + 112`, proves
   `2500 * k - 70000 ≤ 544 * s ^ 2 + 1250 * s`.
4. **`joint_matching_table_thresholds`:** verifies at `n = 2 ^ 30` that each of the 8 quoted
   table entries is the exact least positive integer satisfying its inequality:
   - rank inequality `4 * n ≤ r * s * (s + 1)`:
     `(r=6, 26755)`, `(r=5, 29309)`, `(r=7, 24770)`, `(r=8, 23170)`;
   - interval inequality `2500 * (n / r) ≤ 544 * s ^ 2 + 1250 * s + 70000`:
     `(r=6, 28677)`, `(r=5, 31414)`, `(r=7, 26550)`, `(r=8, 24835)`.

This file does NOT formalize the Plucker rank-two argument, Fourier inversion on odd-step
progressions, the exponential-sum block integral estimate (`32 * pi < 112`), or
`scripts/probes/probe_joint_matching_support.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.JointMatchingSupport

/-! ### 1. Nonnegative cosine polynomial identity on `[0, 1]` -/

theorem interval_cosine_identity (x : ℝ) :
    16 * x - 8 * (2 * x ^ 2 - 1) + (8 * x ^ 4 - 8 * x ^ 2 + 1) - 9 =
      8 * x * (1 - x) ^ 2 * (x + 2) ∧
    (0 ≤ x → 9 ≤ 16 * x - 8 * (2 * x ^ 2 - 1) + (8 * x ^ 4 - 8 * x ^ 2 + 1)) := by
  have hid : 16 * x - 8 * (2 * x ^ 2 - 1) + (8 * x ^ 4 - 8 * x ^ 2 + 1) - 9 =
      8 * x * (1 - x) ^ 2 * (x + 2) := by ring
  refine ⟨hid, fun hx => ?_⟩
  have hnn : 0 ≤ 8 * x * (1 - x) ^ 2 * (x + 2) := by positivity
  linarith

/-! ### 2. Averaged lower bound `max(|z1|, |z2|, |z4|) ≥ 9 / 25` -/

theorem interval_max_abs_lower_bound (s : ℕ) (hs : 1 ≤ s) (x : Fin s → ℝ)
    (hx : ∀ a, 0 ≤ x a) :
    let z1 : ℝ := (∑ a : Fin s, x a) / (s : ℝ)
    let z2 : ℝ := (∑ a : Fin s, (2 * (x a) ^ 2 - 1)) / (s : ℝ)
    let z4 : ℝ := (∑ a : Fin s, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) / (s : ℝ)
    (9 : ℝ) / 25 ≤ max |z1| (max |z2| |z4|) := by
  dsimp only
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsum : (9 : ℝ) * (s : ℝ) ≤
      ∑ a : Fin s, (16 * x a - 8 * (2 * (x a) ^ 2 - 1) +
        (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) := by
    calc (9 : ℝ) * (s : ℝ) = ∑ _a : Fin s, (9 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ a : Fin s, (16 * x a - 8 * (2 * (x a) ^ 2 - 1) +
            (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) :=
          Finset.sum_le_sum fun a _ => (interval_cosine_identity (x a)).2 (hx a)
  have havg : (9 : ℝ) ≤
      16 * ((∑ a : Fin s, x a) / (s : ℝ)) -
      8 * ((∑ a : Fin s, (2 * (x a) ^ 2 - 1)) / (s : ℝ)) +
      (∑ a : Fin s, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) / (s : ℝ) := by
    have hsplit : ∑ a : Fin s, (16 * x a - 8 * (2 * (x a) ^ 2 - 1) +
        (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) =
        16 * (∑ a : Fin s, x a) -
        8 * (∑ a : Fin s, (2 * (x a) ^ 2 - 1)) +
        (∑ a : Fin s, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hs_pos.le
    rw [mul_div_cancel_right₀ _ (ne_of_gt hs_pos)] at hdiv
    linarith [show (16 * (∑ a : Fin s, x a) - 8 * (∑ a : Fin s, (2 * (x a) ^ 2 - 1)) +
        (∑ a : Fin s, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1))) / (s : ℝ) =
        16 * ((∑ a : Fin s, x a) / (s : ℝ)) -
        8 * ((∑ a : Fin s, (2 * (x a) ^ 2 - 1)) / (s : ℝ)) +
        (∑ a : Fin s, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) / (s : ℝ) by ring]
  set z1 := (∑ a : Fin s, x a) / (s : ℝ)
  set z2 := (∑ a : Fin s, (2 * (x a) ^ 2 - 1)) / (s : ℝ)
  set z4 := (∑ a : Fin s, (8 * (x a) ^ 4 - 8 * (x a) ^ 2 + 1)) / (s : ℝ)
  have h1 : z1 ≤ max |z1| (max |z2| |z4|) :=
    le_trans (le_abs_self z1) (le_max_left _ _)
  have h2 : -z2 ≤ max |z1| (max |z2| |z4|) :=
    le_trans (neg_le_abs z2) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h4 : z4 ≤ max |z1| (max |z2| |z4|) :=
    le_trans (le_abs_self z4) (le_trans (le_max_right _ _) (le_max_right _ _))
  linarith

/-! ### 3. Quadratic support inequality -/

theorem interval_quadratic_consequence (s k : ℝ)
    (h : ((9 : ℝ) / 25) ^ 2 * s ^ 2 ≤ s ^ 2 + 2 * s - 4 * k + 112) :
    2500 * k - 70000 ≤ 544 * s ^ 2 + 1250 * s := by
  linarith

/-! ### 4. Exact least-integer checks for all eight table entries at `n = 2 ^ 30` -/

theorem joint_matching_table_thresholds :
    let n : ℕ := 2 ^ 30
    (4 * n ≤ 6 * 26755 * 26756 ∧ 6 * 26754 * 26755 < 4 * n) ∧
    (4 * n ≤ 5 * 29309 * 29310 ∧ 5 * 29308 * 29309 < 4 * n) ∧
    (4 * n ≤ 7 * 24770 * 24771 ∧ 7 * 24769 * 24770 < 4 * n) ∧
    (4 * n ≤ 8 * 23170 * 23171 ∧ 8 * 23169 * 23170 < 4 * n) ∧
    (2500 * (n / 6) ≤ 544 * 28677 ^ 2 + 1250 * 28677 + 70000 ∧
      544 * 28676 ^ 2 + 1250 * 28676 + 70000 < 2500 * (n / 6)) ∧
    (2500 * (n / 5) ≤ 544 * 31414 ^ 2 + 1250 * 31414 + 70000 ∧
      544 * 31413 ^ 2 + 1250 * 31413 + 70000 < 2500 * (n / 5)) ∧
    (2500 * (n / 7) ≤ 544 * 26550 ^ 2 + 1250 * 26550 + 70000 ∧
      544 * 26549 ^ 2 + 1250 * 26549 + 70000 < 2500 * (n / 7)) ∧
    (2500 * (n / 8) ≤ 544 * 24835 ^ 2 + 1250 * 24835 + 70000 ∧
      544 * 24834 ^ 2 + 1250 * 24834 + 70000 < 2500 * (n / 8)) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.JointMatchingSupport
