/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Why independent lifts do not spread a bad Paley prime (`paley-lift-obstruction.md`)

Standalone Mathlib-only formalization of the Matrix-Chernoff threshold step, union-bound
coefficients, projective determinant Gram identity `P_q P_q^T = q I_{q+1}`, twist-grid exponent
domination, and short-lattice-basis norm bound from
`docs/research/proximity-gap/paley-lift-obstruction.md`:

1. **`chernoff_tail_bound`:** for `R μ s t : ℝ` with `0 < R`, `0 < μ`, `0 < t`, and
   `s = Real.exp 2 * μ + t * R`, proves `(Real.exp 1 * μ / s) ^ (s / R) ≤ Real.exp (-t)`.
2. **`lift_union_coefficients`:** for `p a q : ℕ` with `1 ≤ p`, `a ≤ p`, and `q ≤ 2 * p`, proves:
   - `(p + 1) * (q + a) ≤ 6 * p ^ 2` (affine bound `(1)` union factor),
   - `(p + 1) * (q + 1 + a) ≤ 8 * p ^ 2` (projective union factor).
3. **`lift_collision_identity`:** for `s H : ℝ` with `0 ≤ s`, `0 < H`, proves
   `(2 : ℝ) ^ s * (s / H) ^ (s / 2) = (4 * s / H) ^ (s / 2)`.
4. **`gram_paley_full_projective`:** on `Option (Fin q)` (`q` finite field points plus `∞`),
   for any `χ : ZMod q → ℝ` satisfying `∑ z, χ z = 0` and for all `x y : ZMod q`,
   `∑ z : ZMod q, χ (x - z) * χ (y - z) = if x = y then (q : ℝ) - 1 else -1`,
   defining `P None None = 0`, `P None (some _) = 1`, `P (some _) None = 1`,
   `P (some x) (some y) = χ (x - y)`, proves the exact orthogonal Gram identity:
   `∀ u v : Option (ZMod q), ∑ w : Option (ZMod q), P u w * P v w = if u = v then (q : ℝ) else 0`.
5. **`twist_grid_beats_poly`:** for `ε δ M : ℝ` with `12 * δ < ε`, proves there exists `r : ℕ`
   with `1 ≤ r` and `M < (r : ℝ) * (ε - 12 * δ)`.
6. **`short_projective_basis_bounds`:** for `lam p H wpar : ℝ` with `0 < lam`, `0 < p`, `1 ≤ H`,
   `lam ^ 2 ≤ p` (i.e. `lam ≤ p / lam`), `p / H ≤ lam ^ 2` (`T = √(p/H) ≤ lam`), and
   `wpar ^ 2 ≤ lam ^ 2 / 4`, putting `wsq = wpar ^ 2 + (p / lam) ^ 2`, proves:
   - `lam ^ 2 * wsq ≤ (5 / 4) * p ^ 2`,
   - `wsq ≤ (5 / 4) * p * H`.

This file does NOT formalize Tropp's Matrix Chernoff II Corollary 5.2 itself, the prime-by-prime
random matrix sampling over `[p, 2p]`, the uniform twist-grid theorem for squarefree sextics, the
six-row repeated-row inequality, or the coprime-pair count in the lattice box.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyLiftObstruction

/-! ### 1. Matrix-Chernoff threshold inequality -/

theorem chernoff_tail_bound (R μ s t : ℝ)
    (hR : 0 < R) (hμ : 0 < μ) (ht : 0 < t)
    (hs : s = Real.exp 2 * μ + t * R) :
    (Real.exp 1 * μ / s) ^ (s / R) ≤ Real.exp (-t) := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hs_ge : Real.exp 2 * μ ≤ s := by
    have : 0 < t * R := mul_pos ht hR
    linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos he2 hμ) hs_ge
  have hbase_le : Real.exp 1 * μ / s ≤ Real.exp (-1) := by
    calc Real.exp 1 * μ / s
        ≤ Real.exp 1 * μ / (Real.exp 2 * μ) :=
            div_le_div_of_nonneg_left (mul_pos he1 hμ).le (mul_pos he2 hμ) hs_ge
      _ = Real.exp 1 / Real.exp 2 := by field_simp [hμ.ne']
      _ = Real.exp (1 - 2) := (Real.exp_sub 1 2).symm
      _ = Real.exp (-1) := by norm_num
  have hbase_nn : 0 ≤ Real.exp 1 * μ / s := by positivity
  have hexp_ge : t ≤ s / R := by
    rw [le_div_iff₀ hR, hs]
    have : 0 < Real.exp 2 * μ := mul_pos he2 hμ
    linarith
  calc (Real.exp 1 * μ / s) ^ (s / R)
      ≤ (Real.exp (-1)) ^ (s / R) := Real.rpow_le_rpow hbase_nn hbase_le (by linarith)
    _ = Real.exp ((-1) * (s / R)) := (Real.exp_mul (-1) (s / R)).symm
    _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)

/-! ### 2. Union-bound coefficients and collision algebra -/

theorem lift_union_coefficients (p a q : ℕ) (hp : 1 ≤ p) (ha : a ≤ p) (hq : q ≤ 2 * p) :
    (p + 1) * (q + a) ≤ 6 * p ^ 2 ∧ (p + 1) * (q + 1 + a) ≤ 8 * p ^ 2 := by
  constructor <;> nlinarith

theorem lift_collision_identity (s H : ℝ) (hs : 0 ≤ s) (hH : 0 < H) :
    (2 : ℝ) ^ s * (s / H) ^ (s / 2) = (4 * s / H) ^ (s / 2) := by
  have h4 : (2 : ℝ) ^ s = (4 : ℝ) ^ (s / 2) := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [h4, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg hs hH.le)]
  congr 1; ring

/-! ### 3. Projective determinant character Gram matrix `P_q P_q^T = q I_{q+1}` -/

theorem gram_paley_full_projective (q : ℕ) [NeZero q] (χ : ZMod q → ℝ)
    (hsum : ∑ z : ZMod q, χ z = 0)
    (hcorr : ∀ x y : ZMod q,
      ∑ z : ZMod q, χ (x - z) * χ (y - z) = if x = y then (q : ℝ) - 1 else -1) :
    let P : Option (ZMod q) → Option (ZMod q) → ℝ := fun u v =>
      match u, v with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some x, some y => χ (x - y)
    ∀ u v : Option (ZMod q),
      ∑ w : Option (ZMod q), P u w * P v w = if u = v then (q : ℝ) else 0 := by
  dsimp only
  intro u v
  rw [Fintype.sum_option]
  cases u <;> cases v
  · simp
  · rename_i y
    have hshift : ∑ z : ZMod q, χ (y - z) = ∑ t : ZMod q, χ t :=
      Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ => rfl
    simp [hshift, hsum]
  · rename_i x
    have hshift : ∑ z : ZMod q, χ (x - z) = ∑ t : ZMod q, χ t :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl
    simp [hshift, hsum]
  · rename_i x y
    simp only [one_mul, Option.some.injEq, hcorr x y]
    split_ifs <;> ring

/-! ### 4. Twist-grid exponent beats every polynomial -/

theorem twist_grid_beats_poly (ε δ M : ℝ) (h : 12 * δ < ε) :
    ∃ r : ℕ, 1 ≤ r ∧ M < (r : ℝ) * (ε - 12 * δ) := by
  have hd : 0 < ε - 12 * δ := sub_pos.mpr h
  obtain ⟨r, hr⟩ := exists_nat_gt (max M 0 / (ε - 12 * δ))
  have hrpos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have : 0 ≤ max M 0 / (ε - 12 * δ) := div_nonneg (le_max_right M 0) hd.le
    norm_num at hr
    linarith
  refine ⟨r, hrpos, ?_⟩
  have hmul := (div_lt_iff₀ hd).mp hr
  exact lt_of_le_of_lt (le_max_left M 0) hmul

/-! ### 5. Short projective lattice basis norm bounds -/

theorem short_projective_basis_bounds (lam p H wpar : ℝ)
    (hlam : 0 < lam) (hp : 0 < p) (hH1 : 1 ≤ H)
    (hshort : lam ^ 2 ≤ p) (hT : p / H ≤ lam ^ 2) (hwpar : wpar ^ 2 ≤ lam ^ 2 / 4) :
    let wsq : ℝ := wpar ^ 2 + (p / lam) ^ 2
    lam ^ 2 * wsq ≤ (5 / 4) * p ^ 2 ∧ wsq ≤ (5 / 4) * p * H := by
  dsimp only
  have hH : 0 < H := by linarith
  have hprod : lam ^ 2 * (wpar ^ 2 + (p / lam) ^ 2) ≤ (5 / 4) * p ^ 2 := by
    have h1 : lam ^ 2 * (p / lam) ^ 2 = p ^ 2 := by field_simp [hlam.ne']
    have h2 : lam ^ 2 * wpar ^ 2 ≤ lam ^ 4 / 4 := by nlinarith
    have h3 : lam ^ 4 ≤ p ^ 2 := by nlinarith
    linarith
  have hw_ub : wpar ^ 2 + (p / lam) ^ 2 ≤ (5 / 4) * p * H := by
    have h1 : (p / lam) ^ 2 ≤ p * H := by
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
      rw [div_pow, div_le_iff₀ hlam2]
      have hmul := mul_le_mul_of_nonneg_left hT hH.le
      have hsimp : H * (p / H) = p := by field_simp [hH.ne']
      nlinarith
    have h2 : wpar ^ 2 ≤ p * H / 4 := by nlinarith
    linarith
  exact ⟨hprod, hw_ub⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyLiftObstruction
