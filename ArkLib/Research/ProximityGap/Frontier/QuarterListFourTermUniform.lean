/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Quarter-rate list decoding at 249/500 agreement (`quarter-list-four-term-uniform.md`)

Standalone Mathlib-only formalization of the pointwise order inequalities, involution charge
table, summed interpolation test, and exact endpoint parameters in
`docs/research/proximity-gap/quarter-list-four-term-uniform.md` (and the supporting site
inequalities referenced from `quarter-list-rational-midpoint.md`):

1. **`four_term_quad_moment_ineq`:** for `0 ≤ o ≤ q + 2` and `2 ≤ c ≤ q`,
   `(o - 1)^2 ≤ (c - 1) * (o - 1) + (q + 1) * max 0 (o - c) + c * 1_{o = 0}`.
2. **`involution_site_table`:** for all `o ∈ {0, …, 6}`, with invariant minima
   `[0, 0, 1, 1, 3, 4, 6]`, intersection minima `(o^2 - o - 1)_+`, and residual involution
   contribution `m` (handling both unit `o = 3` with `m ≥ 3, i ≥ 1` and nonunit `o = 3` with
   `m ≥ 0, i ≥ 2`), `39 * o - 60 ≤ 7 * m + 21 * i + 3 * b`.
3. **`midpoint_and_support_site_ineqs`:** for all `o ∈ {0, …, 6}`,
   `6 * o - 7 - (o^2 - o - 1)_+ ≤ 2 * (min o 3 - 1_{o = 1})` and
   `5 * o - 9 ≤ i(o) + b(o) - 1_{o ≠ 3 ∧ i(o) + b(o) > 0}`.
4. **`involution_sum_test`:** summing `39 * o_x - 60 ≤ 7 * m_x + 21 * i_x + 3 * b_x` over
   `n` sites (`n > 0`) with `Z ≤ n⁻¹ ∑ o_x`, `∑ i_x ≤ n * I`, `∑ b_x ≤ n * K`, and
   `n * (39 * Z - 60 - 21 * I - 3 * K) / 7 + 3 * s * n > n * (D + 12 * R + 6 * ℓ)` yields
   `n * (D + 12 * R + 6 * ℓ) - 3 * s * n < ∑ m_x`.
5. **`quarter_four_term_params`:** exact checks for `s = 249/500`, `1 - s = 251/500`,
   `(1 - s) - 1/2 = 1/500`, `L = 250000`, `M = 260000`, `L + M + 15 - 1 = 510014`, and
   `539,018,395 ≤ 2^30 * 251 / 500 < 539,018,396`.

Note: Standalone inequalities and endpoint parameter checks only. They do not formalize
scalarization, the order-6000/50000 quotient boards, the harmonic involution commutation proof,
good reduction for the four-term unit argument, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterListFourTermUniform

open Finset
open scoped BigOperators

/-- Minimum order of the quadratic invariant `I_0` at radial order `o ∈ {0..6}`. -/
def invMin (o : ℕ) : ℕ :=
  match o with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 => 3
  | 5 => 4
  | _ => 6

/-- Pointwise quadratic moment bound on `0 ≤ o ≤ q + 2` for `2 ≤ c ≤ q`. -/
theorem four_term_quad_moment_ineq (o c q : ℤ)
    (ho0 : 0 ≤ o) (hoq : o ≤ q + 2) (hc2 : 2 ≤ c) (_hcq : c ≤ q) :
    (o - 1) ^ 2 ≤ (c - 1) * (o - 1) + (q + 1) * max 0 (o - c) +
      c * (if o = 0 then 1 else 0) := by
  by_cases h0 : o = 0
  · subst h0
    have hmax : max (0 : ℤ) (0 - c) = 0 := max_eq_left (by omega)
    simp only [↓reduceIte, mul_one, hmax, mul_zero, add_zero]
    linarith
  · simp only [h0, ↓reduceIte, mul_zero, add_zero]
    by_cases hc : o ≤ c
    · have hmax : max (0 : ℤ) (o - c) = 0 := max_eq_left (by omega)
      rw [hmax, mul_zero, add_zero]
      have ho1 : 1 ≤ o := by omega
      nlinarith
    · have hmax : max (0 : ℤ) (o - c) = o - c := max_eq_right (by omega)
      rw [hmax]
      nlinarith

/-- Pointwise involution charge table across `o ∈ {0, …, 6}` (including unit and nonunit
cases at `o = 3`). -/
theorem involution_site_table (o : ℕ) (ho : o ≤ 6) (m i b : ℤ)
    (hb : max 0 ((o : ℤ) ^ 2 - (o : ℤ) - 1) ≤ b)
    (hcase :
      (o ≤ 1 ∧ -3 ≤ m ∧ 0 ≤ i) ∨
      (o = 2 ∧ 0 ≤ m ∧ 1 ≤ i) ∨
      (o = 3 ∧ ((3 ≤ m ∧ 1 ≤ i) ∨ (0 ≤ m ∧ 2 ≤ i))) ∨
      (4 ≤ o ∧ 0 ≤ m ∧ (invMin o : ℤ) ≤ i)) :
    39 * (o : ℤ) - 60 ≤ 7 * m + 21 * i + 3 * b := by
  have hb0 : 0 ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : (o : ℤ) ^ 2 - (o : ℤ) - 1 ≤ b := le_trans (le_max_right _ _) hb
  interval_cases o <;> simp only [invMin] at hcase ⊢
  · rcases hcase with ⟨_, hm, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases hcase with ⟨_, hm, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases hcase with ⟨h, _⟩ | ⟨_, hm, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨hm, hi⟩ | ⟨hm, hi⟩⟩ | ⟨h, _⟩ <;> omega
  · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm, hi⟩ <;> omega
  · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm, hi⟩ <;> omega
  · rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm, hi⟩ <;> omega

/-- Midpoint contact and common-support pointwise inequalities across `o ∈ {0, …, 6}`. -/
theorem midpoint_and_support_site_ineqs :
    (List.range 7).all (fun o =>
      let b : ℤ := max 0 ((o : ℤ) ^ 2 - (o : ℤ) - 1)
      let v : ℤ := (min o 3 : ℕ) - (if o = 1 then 1 else 0)
      let i : ℤ := invMin o
      let pen : ℤ := if o ≠ 3 && i + b > 0 then 1 else 0
      decide (6 * (o : ℤ) - 7 - b ≤ 2 * v) &&
      decide (5 * (o : ℤ) - 9 ≤ i + b - pen)) = true := by
  decide

/-- Summing `39 o_x - 60 ≤ 7 m_x + 21 i_x + 3 b_x` over `n` sites gives the global involution
lower bound used in `quarter-list-four-term-uniform.md`. -/
theorem involution_sum_test {α : Type*}
    (S : Finset α) (o m i b : α → ℝ) (n : ℕ) (Z I K s D R ell : ℝ)
    (hS : S.card = n) (hn : 0 < n)
    (hpt : ∀ x ∈ S, 39 * o x - 60 ≤ 7 * m x + 21 * i x + 3 * b x)
    (hZ : Z * (n : ℝ) ≤ ∑ x ∈ S, o x)
    (hI : ∑ x ∈ S, i x ≤ (n : ℝ) * I)
    (hK : ∑ x ∈ S, b x ≤ (n : ℝ) * K)
    (htest : D + 12 * R + 6 * ell < (39 * Z - 60 - 21 * I - 3 * K) / 7 + 3 * s) :
    (n : ℝ) * (D + 12 * R + 6 * ell) - 3 * s * (n : ℝ) < ∑ x ∈ S, m x := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← mul_sum, sum_const, hS, nsmul_eq_mul,
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hmul : (n : ℝ) * (D + 12 * R + 6 * ell - 3 * s) <
      (n : ℝ) * ((39 * Z - 60 - 21 * I - 3 * K) / 7) :=
    mul_lt_mul_of_pos_left (by linarith) hnpos
  linarith

/-- Exact agreement, list-size cap `510,014`, and safe error count `539,018,395` at `n = 2^30`. -/
theorem quarter_four_term_params :
    let n : ℕ := 2 ^ 30
    let s : ℚ := 249 / 500
    let L : ℕ := 250000
    let M : ℕ := 260000
    1 - s = 251 / 500 ∧
    (1 - s) - 1 / 2 = 1 / 500 ∧
    L + M + 15 - 1 = 510014 ∧
    (539018395 : ℚ) ≤ (n : ℚ) * (1 - s) ∧
    (n : ℚ) * (1 - s) < 539018396 := by
  norm_num

end ProximityGap.QuarterListFourTermUniform
