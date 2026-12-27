/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An obstruction to all nonnegative tests of completed row signs (`paley-completion-dual.md`)

Standalone Mathlib-only formalization of the off-diagonal correlation bounds, Gershgorin lower
bound `R ⪰ I / 2`, regression variance algebra, and Weil-slack inequality from
`docs/research/proximity-gap/paley-completion-dual.md`:

1. **`completion_target_bound`:** for `p m t : ℝ` with `481 ≤ Real.sqrt p`,
   `m ≤ Real.sqrt p / 64`, `t ≤ Real.sqrt p / 64`, setting `N = p - m - t`, proves `0 < N` and
   `(1 + m + t) / N ≤ 1 / (30 * Real.sqrt p)`.
2. **`completion_sin_corr_bound`:** for `b p : ℝ` with `0 < p` and
   `|b| ≤ 1 / (30 * Real.sqrt p)`, proves `|Real.sin (Real.pi * b / 2)| ≤ 1 / (18 * Real.sqrt p)`.
3. **`gershgorin_psd_half`:** for any `n : ℕ` and symmetric matrix `R : Fin n → Fin n → ℝ` with
   `R i i = 1` and `∀ i, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ 1 / 2`, proves
   `∀ v : Fin n → ℝ, (1 / 2) * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * R i j * v j` (`R ⪰ I / 2`).
4. **`completion_weil_slack`:** for `k : ℕ` (`3 ≤ k`) and `p : ℝ` (`0 < p`), proves:
   - `2 * Real.sqrt (2 * (k : ℝ) / (18 ^ 2 * p)) = Real.sqrt (2 * (k : ℝ)) / (9 * Real.sqrt p)`,
   - `Real.sqrt p * (1 / 32 + Real.sqrt (2 * (k : ℝ)) / 9) ≤ ((k : ℝ) - 2) * Real.sqrt p / 2`.

This file does NOT formalize the Gaussian sign correlation identity `E[Y_i Y_j] = (2/π) arcsin R`,
the conditional normal-density bound `≤ 2 τ`, or the existence of the completed random columns.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCompletionDual

/-! ### 1. Target correlation and arcsin/sin bounds -/

theorem completion_target_bound (p m t : ℝ)
    (hp : 481 ≤ Real.sqrt p)
    (hm : m ≤ Real.sqrt p / 64) (ht : t ≤ Real.sqrt p / 64) :
    let N : ℝ := p - m - t
    0 < N ∧ (1 + m + t) / N ≤ 1 / (30 * Real.sqrt p) := by
  dsimp only
  set s : ℝ := Real.sqrt p
  have hs_pos : 0 < s := by linarith
  have hp_eq : p = s ^ 2 := (Real.sq_sqrt (by
    by_contra hlt
    have : s = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hlt)
    linarith)).symm
  have hmt : m + t ≤ s / 32 := by linarith
  have hNpos : 0 < p - m - t := by rw [hp_eq]; nlinarith
  refine ⟨hNpos, ?_⟩
  rw [div_le_div_iff₀ hNpos (by positivity)]
  rw [hp_eq]
  nlinarith

theorem completion_sin_corr_bound (b p : ℝ) (hp : 0 < p)
    (hb : |b| ≤ 1 / (30 * Real.sqrt p)) :
    |Real.sin (Real.pi * b / 2)| ≤ 1 / (18 * Real.sqrt p) := by
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  calc |Real.sin (Real.pi * b / 2)|
      ≤ |Real.pi * b / 2| := Real.abs_sin_le_abs
    _ = (Real.pi / 2) * |b| := by
          rw [show Real.pi * b / 2 = (Real.pi / 2) * b by ring, abs_mul,
            abs_of_pos (by positivity)]
    _ ≤ (Real.pi / 2) * (1 / (30 * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (3.15 / 2) * (1 / (30 * Real.sqrt p)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / (18 * Real.sqrt p) := by
          rw [show (3.15 / 2 : ℝ) * (1 / (30 * Real.sqrt p)) = 3.15 / (60 * Real.sqrt p) by ring]
          exact div_le_div_iff₀ (by positivity) (by positivity) |>.mpr (by linarith)

/-! ### 2. Gershgorin lower bound `R ⪰ I / 2` -/

theorem gershgorin_psd_half (n : ℕ) (R : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, R i j = R j i)
    (hdiag : ∀ i, R i i = 1)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ 1 / 2)
    (v : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin n, v i ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, v i * R i j * v j := by
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, v i * R i j * v j =
      (∑ i : Fin n, v i ^ 2) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, v i * R i j * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := Finset.add_sum_erase Finset.univ (fun j => v i * R i j * v j) (Finset.mem_univ i)
    rw [hdiag i, mul_one, ← sq] at ha
    linarith
  have hoff : -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * ((v i ^ 2 + v j ^ 2) / 2)) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, v i * R i j * v j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have habs : -( |R i j| * |v i * v j| ) ≤ v i * R i j * v j := by
      have : |v i * R i j * v j| = |R i j| * |v i * v j| := by
        rw [show v i * R i j * v j = R i j * (v i * v j) by ring, abs_mul]
      linarith [neg_abs_le (v i * R i j * v j)]
    have ham : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      nlinarith [sq_abs (v i), sq_abs (v j)]
    have hmul := mul_le_mul_of_nonneg_left ham (abs_nonneg (R i j))
    linarith
  have hsym_sum :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * v j ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * v i ^ 2 := by
    have he1 : ∀ f : Fin n → Fin n → ℝ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0 := fun f =>
      Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [Finset.mem_erase, ne_comm]
    rw [he1, he1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij, hsym j i]
  have hbound :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * ((v i ^ 2 + v j ^ 2) / 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, v i ^ 2 := by
    have hrew : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * ((v i ^ 2 + v j ^ 2) / 2) =
        ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * v i ^ 2) +
         (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * v j ^ 2)) / 2 := by
      simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    rw [hrew, hsym_sum]
    have hhalf : ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * v i ^ 2) +
                  (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * v i ^ 2)) / 2 =
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * v i ^ 2 := by
      simp_rw [Finset.sum_mul]
      ring
    rw [hhalf, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (v i))
  linarith

/-! ### 3. Regression variance simplification and Weil-slack bound -/

theorem completion_weil_slack (k : ℕ) (hk : 3 ≤ k) (p : ℝ) (hp : 0 < p) :
    2 * Real.sqrt (2 * (k : ℝ) / (18 ^ 2 * p)) = Real.sqrt (2 * (k : ℝ)) / (9 * Real.sqrt p) ∧
    Real.sqrt p * (1 / 32 + Real.sqrt (2 * (k : ℝ)) / 9) ≤ ((k : ℝ) - 2) * Real.sqrt p / 2 := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  constructor
  · have hden : 18 ^ 2 * p = (18 * Real.sqrt p) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]
    rw [hden, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hsp.ne']
    ring
  · have hcore : 1 / 32 + Real.sqrt (2 * (k : ℝ)) / 9 ≤ ((k : ℝ) - 2) / 2 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hrhs_nn : 0 ≤ ((k : ℝ) - 2) / 2 - 1 / 32 := by linarith
      have hsq : (Real.sqrt (2 * (k : ℝ)) / 9) ^ 2 ≤ (((k : ℝ) - 2) / 2 - 1 / 32) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have hle := le_of_sq_le_sq hsq hrhs_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcore hsp.le
    linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyCompletionDual
