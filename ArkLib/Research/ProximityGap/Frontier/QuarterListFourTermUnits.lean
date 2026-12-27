/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Quarter-rate list bound from the branch discriminant (`quarter-list-four-term-units.md`)

Standalone Mathlib-only formalization of the four-term unit identity, zero-subsum exclusions,
3x3 Wronskian scaling law, projective branch-discriminant identity, odd-valuation lower bound,
and exact parameters in `docs/research/proximity-gap/quarter-list-four-term-units.md`:

1. **`four_term_unit_identity`:** over any field `K`, for `q ≠ 0`, `q ≠ 1`,
   `F(T) = T^2 - (1 + B₁ - C₁) T + B₁`, `u = B₁ / q`, `v = C₁ / (1 - q)`, and
   `w = -F(q) / (q (1 - q))`, we have `u + v + w = 1`, and for `B₁, C₁, F(q) ≠ 0`, a proper
   nonempty vanishing subsum (`u = 0, v = 0, w = 0, u + v = 0, u + w = 0, v + w = 0`) occurs
   only when `q = B₁`, `q = 1 - C₁`, or `(B₁ - C₁) * q = B₁`.
2. **`wronskian3_scale`:** over any `CommRing R` with derivation `D : R → R` (Leibniz rule),
   scaling three elements `(f₁, f₂, f₃)` by `g` multiplies the `3 × 3` Wronskian determinant
   by `g ^ 3`!
3. **`branch_disc_homog`:** for `a₀, b₀, c₀ : R` (`a₀ ≠ 0` in a field), with `B₁ = b₀ / a₀`,
   `C₁ = c₀ / a₀`, and `A₁ = 1 + B₁ - C₁`, the discriminant `A₁^2 - 4 B₁` equals
   `((a₀ + b₀ - c₀)^2 - 4 a₀ b₀) / a₀^2`.
4. **`odd_place_indicator_ineq`:** for all `o ∈ {0, …, 6}`,
   `o ≤ invMin o + (if o = 3 then 1 else 0) + 1`, where `invMin = [0, 0, 1, 1, 3, 4, 6]`.
5. **`four_term_units_params`:** exact checks for `n = 2^30`, `d = n/4 - 1`,
   `t = 2d - 2000000 = 534,870,910`, `n - t = 538,870,914`, `250000 + 260000 + 15 - 1 = 510014`,
   `1000 * n < 50000 * t + 1`, `50000 * t + 1 < 2^157`, and `179 * n < 50000 * t + 1`.

Note: Standalone algebraic and parameter theorems only. They do not formalize scalarization,
the finite-stock interpolation boards in `probe_quarter_four_term_units.py`, the harmonic
quartic covariance `C Δ = 4 I₀`, good reduction on the quotient, the height reduction
`h([1:u:v:w]) ≤ 3s`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterListFourTermUnits

/-- Minimum order of the quadratic invariant `I₀` at radial order `o ∈ {0..6}`. -/
def invMin (o : ℕ) : ℕ :=
  match o with
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 => 3
  | 5 => 4
  | _ => 6

/-- The four-term unit equation `u + v + w = 1` and its three excluded values of `q`. -/
theorem four_term_unit_identity {K : Type*} [Field K] (q B1 C1 : K)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hB1 : B1 ≠ 0) (hC1 : C1 ≠ 0)
    (hFq : q ^ 2 - (1 + B1 - C1) * q + B1 ≠ 0) :
    let u := B1 / q
    let v := C1 / (1 - q)
    let w := -(q ^ 2 - (1 + B1 - C1) * q + B1) / (q * (1 - q))
    u + v + w = 1 ∧
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    (u + v = 0 → (B1 - C1) * q = B1) ∧
    (u + w = 0 → q = 1 - C1) ∧
    (v + w = 0 → q = B1) := by
  dsimp only
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hsum : B1 / q + C1 / (1 - q) +
      -(q ^ 2 - (1 + B1 - C1) * q + B1) / (q * (1 - q)) = 1 := by
    field_simp [hq0, h1q]; ring
  refine ⟨hsum, div_ne_zero hB1 hq0, div_ne_zero hC1 h1q,
    div_ne_zero (neg_ne_zero.mpr hFq) (mul_ne_zero hq0 h1q), ?_, ?_, ?_⟩
  · intro huv
    have hmul : (B1 - C1) * q - B1 = 0 := by
      have h : B1 * (1 - q) + C1 * q = 0 := by
        have := congr_arg (fun z => z * (q * (1 - q))) huv
        field_simp [hq0, h1q] at this
        linear_combination this
      linear_combination -h
    exact sub_eq_zero.mp hmul
  · intro huw
    have hv1 : C1 / (1 - q) = 1 := by linear_combination hsum - huw
    have : C1 = 1 - q := (div_eq_one_iff_eq h1q).mp hv1
    linear_combination this
  · intro hvw
    have hu1 : B1 / q = 1 := by linear_combination hsum - hvw
    exact ((div_eq_one_iff_eq hq0).mp hu1).symm

/-- Explicit `3 × 3` Wronskian determinant for `(f₁, f₂, f₃)` with first/second derivatives. -/
def wronskian3 {R : Type*} [CommRing R] (f1 f2 f3 df1 df2 df3 ddf1 ddf2 ddf3 : R) : R :=
  f1 * (df2 * ddf3 - df3 * ddf2) - f2 * (df1 * ddf3 - df3 * ddf1) + f3 * (df1 * ddf2 - df2 * ddf1)

/-- Scaling law for the `3 × 3` Wronskian under a derivation satisfying the Leibniz rule. -/
theorem wronskian3_scale {R : Type*} [CommRing R]
    (g dg ddg f1 f2 f3 df1 df2 df3 ddf1 ddf2 ddf3 : R) :
    wronskian3 (g * f1) (g * f2) (g * f3)
      (dg * f1 + g * df1) (dg * f2 + g * df2) (dg * f3 + g * df3)
      (ddg * f1 + 2 * dg * df1 + g * ddf1)
      (ddg * f2 + 2 * dg * df2 + g * ddf2)
      (ddg * f3 + 2 * dg * df3 + g * ddf3) =
    g ^ 3 * wronskian3 f1 f2 f3 df1 df2 df3 ddf1 ddf2 ddf3 := by
  unfold wronskian3
  ring

/-- Projective homogenization of the branch polynomial discriminant. -/
theorem branch_disc_homog {K : Type*} [Field K] (a0 b0 c0 : K) (ha0 : a0 ≠ 0) :
    let B1 := b0 / a0
    let C1 := c0 / a0
    let A1 := 1 + B1 - C1
    A1 ^ 2 - 4 * B1 = ((a0 + b0 - c0) ^ 2 - 4 * a0 * b0) / a0 ^ 2 := by
  dsimp only
  field_simp [ha0]

/-- Pointwise odd-place invariant inequality `o - 1 ≤ i(o) + 1_{o = 3}` for `o ∈ {0..6}`. -/
theorem odd_place_indicator_ineq :
    (List.range 7).all (fun o =>
      decide (o ≤ invMin o + (if o = 3 then 1 else 0) + 1)) = true := by
  decide

/-- Exact length, cap, error-count, and characteristic inequalities from
`quarter-list-four-term-units.md`. -/
theorem four_term_units_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 4 - 1
    let t : ℕ := 2 * d - 2000000
    let L : ℕ := 250000
    let M : ℕ := 260000
    t = 534870910 ∧
    n - t = 538870914 ∧
    L + M + 15 - 1 = 510014 ∧
    1000 * n < 50000 * t + 1 ∧
    179 * n < 50000 * t + 1 ∧
    50000 * t + 1 < 2 ^ 157 ∧
    19 ^ 2 < 1000 := by
  norm_num

end ProximityGap.QuarterListFourTermUnits
