/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Sharper collision multiplicities for the first-prime eighth-rate list

Standalone Mathlib-only formalization of the algebraic, concavity, Cauchy-Schwarz, and exact
rational tangent/rank inequalities in
`docs/research/proximity-gap/eighth-list-collision-multiplicities.md`:

1. **`eighth_collision_error_and_nullity`:** exact parameter checks at `n = 2 ^ 30`, `M = n - 1000`,
   `s = 171 / 500`: `n - ⌈n * 171 / 500⌉ = 706522120` and `1072464183 + 1276641 = M`.
2. **`pow_five_tangent_ge`:** exact degree-5 concavity inequality
   `a ^ 5 - b ^ 5 - 5 * b ^ 4 * (a - b) ≥ 0` for all `a, b ≥ 0` (yielding both
   `five_anchor_concavity_bound` and `quintic_tangent_upper_bound` at `u₀ = 46 / 1000`,
   `β = 83 / 100`, `c = 21 / 1000`).
3. **`beta_type_coefficients` & `type_N_slope_pair_sq`:** `q₁ ^ 2 + q₂ ^ 2 ≥ (q₁ + q₂) ^ 2 / 2`,
   `1 ≤ (83 / 100) ^ 2 * (3 / 2)` (type `N`), `1 ≤ (83 / 100) ^ 2 * 2` (type `H`), and
   `1 - (1 - μ) ^ 4 ≤ 83 / 100` for `μ ≤ 354 / 1000` (with `(354 / 1000) ^ 2 > 1 / 8 + 1 / M`).
4. **`collision_cauchy_schwarz_sq`:** squared Cauchy-Schwarz bound
   `(∑ C ∈ S, coeff C * q C) ^ 2 ≤ β ^ 2 * (∑ C ∈ S, w C) * (∑ C ∈ S, κ C * q C ^ 2)`
   when `0 ≤ coeff C` and `coeff C ^ 2 ≤ β ^ 2 * w C * κ C`.
5. **`derivative_and_rank_bound_at_s`:** exact rational verifications of
   `(1 - s) ^ 8 * (C₀ - s ^ 2) ≤ β ^ 2 * J * s ^ 2` and the squared rank ceiling `1072464183`
   at `s = 171 / 500`, `β = 83 / 100`, `J = 104 / 1000`, `c = 21 / 1000`.
6. **`poly_order_dvd_derivative_absurd`:** if `f = X ^ k * u` with `0 < k`, `(k : K) ≠ 0`,
   and `u.eval 0 ≠ 0`, then `¬ (X ^ k ∣ derivative f)` (algebraic core of type `S` simple
   slopes).

Note: Standalone structural and rational inequalities. They do not formalize the plane curve
intersection multiplicity count, the tame split-fiber and stationary-branch Riccati exclusions
at degree `≤ 841`, the verifier `probe_eighth_collision_multiplicities.py`, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.EighthListCollisionMultiplicities

open Finset Polynomial
open scoped BigOperators

/-- Exact error-count and nullity checks at `n = 2 ^ 30`, `M = n - 1000`, `s = 171 / 500`. -/
theorem eighth_collision_error_and_nullity :
    let n : ℕ := 2 ^ 30
    let M : ℕ := n - 1000
    let agree : ℕ := (n * 171 + 499) / 500
    let err : ℕ := n - agree
    let rk : ℕ := 1072464183
    let nullity : ℕ := 1276641
    err = 706522120 ∧
    rk + nullity = M ∧
    (354 / 1000 : ℚ) ^ 2 > (1 : ℚ) / 8 + 1 / (M : ℚ) := by
  norm_num

/-- Degree-5 tangent/concavity identity: `a ^ 5 - b ^ 5 - 5 * b ^ 4 * (a - b) ≥ 0` for
`0 ≤ a, b`. -/
theorem pow_five_tangent_ge {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    5 * b ^ 4 * (a - b) ≤ a ^ 5 - b ^ 5 := by
  have hfac : a ^ 5 - b ^ 5 - 5 * b ^ 4 * (a - b) =
      (a - b) ^ 2 * (a ^ 3 + 2 * a ^ 2 * b + 3 * a * b ^ 2 + 4 * b ^ 3) := by ring
  have hnn : 0 ≤ a ^ 3 + 2 * a ^ 2 * b + 3 * a * b ^ 2 + 4 * b ^ 3 := by positivity
  linarith [mul_nonneg (sq_nonneg (a - b)) hnn]

/-- Five-anchor concavity bound for `F(u) = 1 - (1 - u) ^ 5`:
`F(μ - u_T) + 5 * u_T ≤ F(μ) + 5 * (1 - (1 - μ) ^ 4) * u_T` for `0 ≤ u_T ≤ μ ≤ 1`. -/
theorem five_anchor_concavity_bound {μ uT : ℚ}
    (hu : 0 ≤ uT) (_hμu : uT ≤ μ) (hμ1 : μ ≤ 1) :
    let F := fun x : ℚ => 1 - (1 - x) ^ 5
    F (μ - uT) + 5 * uT ≤ F μ + 5 * (1 - (1 - μ) ^ 4) * uT := by
  have h := pow_five_tangent_ge (a := 1 - (μ - uT)) (b := 1 - μ) (by linarith) (by linarith)
  have heq : 1 - (μ - uT) - (1 - μ) = uT := by ring
  rw [heq] at h
  dsimp only
  linarith

/-- Quintic tangent upper bound: for all `q ∈ [0, 1]`,
`1 - (1 - q) ^ 5 ≤ 5 * (83 / 100) * q + 21 / 1000`. -/
theorem quintic_tangent_upper_bound {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 - (1 - q) ^ 5 ≤ 5 * (83 / 100 : ℚ) * q + 21 / 1000 := by
  have h := pow_five_tangent_ge (a := 1 - q) (b := 1 - 46 / 1000) (by linarith) (by norm_num)
  have hlin : (1 - 46 / 1000 : ℚ) ^ 4 ≤ 83 / 100 := by norm_num
  have hconst : 1 - (1 - 46 / 1000 : ℚ) ^ 5 - 5 * (1 - 46 / 1000 : ℚ) ^ 4 * (46 / 1000) ≤
      21 / 1000 := by norm_num
  nlinarith

/-- Type-`N` common-slope pair lower bound: `q₁ ^ 2 + q₂ ^ 2 ≥ (q₁ + q₂) ^ 2 / 2`. -/
theorem type_N_slope_pair_sq (q₁ q₂ : ℚ) :
    (q₁ + q₂) ^ 2 / 2 ≤ q₁ ^ 2 + q₂ ^ 2 := by
  nlinarith [sq_nonneg (q₁ - q₂)]

/-- Coefficient checks for `β = 83 / 100` across types `T`, `N`, and `H`. -/
theorem beta_type_coefficients {μ : ℚ} (_hμ0 : 0 ≤ μ) (hμ_le : μ ≤ 354 / 1000) :
    let β : ℚ := 83 / 100
    (1 - (1 - μ) ^ 4 ≤ β) ∧
    (2 : ℚ) / 3 ≤ β ^ 2 ∧
    (1 : ℚ) / 2 ≤ β ^ 2 := by
  have hmono : (1 - (354 / 1000 : ℚ)) ^ 4 ≤ (1 - μ) ^ 4 := by
    gcongr
  have hnum : 1 - (1 - (354 / 1000 : ℚ)) ^ 4 ≤ 83 / 100 := by norm_num
  refine ⟨by linarith, by norm_num, by norm_num⟩

/-- Squared Cauchy-Schwarz bound for collision-class weights (`w_C, κ_C > 0`,
`0 ≤ coeff C`, `coeff C ^ 2 ≤ β ^ 2 * w C * κ C`). -/
theorem collision_cauchy_schwarz_sq {α : Type*} (S : Finset α)
    (coeff q w κ : α → ℚ) (β : ℚ)
    (hκ_pos : ∀ C ∈ S, 0 < κ C)
    (hbound : ∀ C ∈ S, coeff C ^ 2 ≤ β ^ 2 * w C * κ C) :
    (∑ C ∈ S, coeff C * q C) ^ 2 ≤
      β ^ 2 * (∑ C ∈ S, w C) * (∑ C ∈ S, κ C * q C ^ 2) := by
  -- Use Real.sqrt-free weighted Cauchy-Schwarz: `(∑ a_C * b_C)^2 ≤ (∑ a_C^2) * (∑ b_C^2)`
  -- with `a_C = coeff C / √κ C` simulated via `coeff C^2 / κ C ≤ β^2 * w C`!
  have hcs : (∑ C ∈ S, coeff C * q C) ^ 2 ≤
      (∑ C ∈ S, coeff C ^ 2 / κ C) * (∑ C ∈ S, κ C * q C ^ 2) := by
    -- Direct proof of `(∑ x_i y_i)^2 ≤ (∑ x_i^2 / κ_i)(∑ κ_i y_i^2)` over `ℚ`
    -- via nonnegativity of `∑_i ∑_j (x_i κ_j y_j - x_j κ_i y_i)^2 / (κ_i κ_j)`!
    have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
        (coeff i * κ j * q j - coeff j * κ i * q i) ^ 2 / (κ i * κ j) :=
      sum_nonneg fun i hi => sum_nonneg fun j hj =>
        div_nonneg (sq_nonneg _) (mul_pos (hκ_pos i hi) (hκ_pos j hj)).le
    have hexp : ∑ i ∈ S, ∑ j ∈ S,
        (coeff i * κ j * q j - coeff j * κ i * q i) ^ 2 / (κ i * κ j) =
        2 * ((∑ i ∈ S, coeff i ^ 2 / κ i) * (∑ j ∈ S, κ j * q j ^ 2) -
          (∑ i ∈ S, coeff i * q i) ^ 2) := by
      have hterm : ∀ i ∈ S, ∀ j ∈ S,
          (coeff i * κ j * q j - coeff j * κ i * q i) ^ 2 / (κ i * κ j) =
          (coeff i ^ 2 / κ i) * (κ j * q j ^ 2) +
          (κ i * q i ^ 2) * (coeff j ^ 2 / κ j) -
          2 * (coeff i * q i) * (coeff j * q j) := by
        intro i hi j hj
        have hki := (hκ_pos i hi).ne'
        have hkj := (hκ_pos j hj).ne'
        field_simp [hki, hkj]
        ring
      calc ∑ i ∈ S, ∑ j ∈ S,
            (coeff i * κ j * q j - coeff j * κ i * q i) ^ 2 / (κ i * κ j)
          = ∑ i ∈ S, ∑ j ∈ S,
              ((coeff i ^ 2 / κ i) * (κ j * q j ^ 2) +
                (κ i * q i ^ 2) * (coeff j ^ 2 / κ j) -
                2 * (coeff i * q i) * (coeff j * q j)) :=
            sum_congr rfl fun i hi => sum_congr rfl fun j hj => hterm i hi j hj
        _ = (∑ i ∈ S, coeff i ^ 2 / κ i) * (∑ j ∈ S, κ j * q j ^ 2) +
            (∑ i ∈ S, κ i * q i ^ 2) * (∑ j ∈ S, coeff j ^ 2 / κ j) -
            2 * ((∑ i ∈ S, coeff i * q i) * (∑ j ∈ S, coeff j * q j)) := by
            simp_rw [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum]
            rw [← mul_sum, mul_assoc]
        _ = _ := by ring
    linarith
  have hsum_le : ∑ C ∈ S, coeff C ^ 2 / κ C ≤ β ^ 2 * ∑ C ∈ S, w C := by
    rw [mul_sum]
    refine sum_le_sum fun C hC => ?_
    rw [div_le_iff₀ (hκ_pos C hC)]
    linarith [hbound C hC]
  have hq_sum_nn : 0 ≤ ∑ C ∈ S, κ C * q C ^ 2 :=
    sum_nonneg fun C hC => mul_nonneg (hκ_pos C hC).le (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right hsum_le hq_sum_nn
  linarith

/-- Exact derivative-nonpositivity and squared rank bound at `s = 171 / 500`, `β = 83 / 100`,
`J = 104 / 1000`, `c = 21 / 1000`, `n = 2 ^ 30`, `M = n - 1000` (giving rank `≤ 1072464183`). -/
theorem derivative_and_rank_bound_at_s :
    let n : ℚ := 2 ^ 30
    let M : ℚ := n - 1000
    let s : ℚ := 171 / 500
    let β : ℚ := 83 / 100
    let J : ℚ := 104 / 1000
    let c : ℚ := 21 / 1000
    let C0 : ℚ := ((2 ^ 27 - 1 : ℚ) / n) + (1 + 2 * J) / M
    let base : ℚ := 6 / n + (1 - (1 - s) ^ 5) + c * J + 10 * (1 + J) / M
    let cap : ℚ := 1072464183 / n
    (1 - s) ^ 8 * (C0 - s ^ 2) ≤ β ^ 2 * J * s ^ 2 ∧
    base ≤ cap ∧
    (5 * β) ^ 2 * (J * (C0 - s ^ 2)) ≤ (cap - base) ^ 2 := by
  norm_num

/-- Algebraic core of type `S` simple slopes: if `f = X ^ k * u` with `0 < k`, `(k : K) ≠ 0`,
and `u.eval 0 ≠ 0`, then `¬ (X ^ k ∣ derivative f)`. -/
theorem poly_order_dvd_derivative_absurd {K : Type*} [Field K]
    (u : Polynomial K) (k : ℕ) (hk : 0 < k) (hkK : (k : K) ≠ 0) (hu0 : u.eval 0 ≠ 0) :
    ¬ (X ^ k ∣ derivative (X ^ k * u)) := by
  intro hdvd
  have hder : derivative (X ^ k * u) =
      C (k : K) * X ^ (k - 1) * u + X ^ k * derivative u := by
    rw [derivative_mul, derivative_X_pow]
  rw [hder] at hdvd
  have hdvd1 : X ^ k ∣ C (k : K) * X ^ (k - 1) * u := by
    have h2 : X ^ k ∣ X ^ k * derivative u := dvd_mul_right _ _
    have := dvd_sub hdvd h2
    simpa using this
  have hsplit : (X : Polynomial K) ^ k = X ^ (k - 1) * X := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hsplit] at hdvd1
  have hne : (X : Polynomial K) ^ (k - 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hdvd_X : X ∣ C (k : K) * u := by
    obtain ⟨q, hq⟩ := hdvd1
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ hne
    calc X ^ (k - 1) * (C (k : K) * u) = C (k : K) * X ^ (k - 1) * u := by ring
      _ = X ^ (k - 1) * X * q := hq
      _ = X ^ (k - 1) * (X * q) := by ring
  obtain ⟨q, hq⟩ := hdvd_X
  have heval := congr_arg (Polynomial.eval 0) hq
  simp only [eval_mul, eval_C, eval_X, zero_mul] at heval
  exact (mul_ne_zero hkK hu0) heval

end ProximityGap.EighthListCollisionMultiplicities
