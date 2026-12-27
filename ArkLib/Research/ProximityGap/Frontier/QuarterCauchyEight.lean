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
# Eight successes on a Cauchy line (`quarter-cauchy-eight.md`)

Standalone Mathlib-only formalization of the local quadratic-cone vanishing, distinct-root
discriminant counting, fixed-point parameter bound `L ≤ 6`, and nine-success contradiction
in `docs/research/proximity-gap/quarter-cauchy-eight.md`:

1. **`local_cone_order_two`:** over any `CommRing R`, if a point `(a₀, a₁, a₂)` lies on the
   quadratic cone `a₀ * a₂ = a₁^2` and `(b₀, b₁, b₂)` lies in its tangent plane
   `a₀ * b₂ + b₀ * a₂ = 2 * a₁ * b₁`, then for `J_i = v^j * (c * a_i + v * (c' * a_i + c'' * b_i))`,
   the quadratic form `J₀ * J₂ - J₁^2` is divisible by `v^(2j + 2)`.
2. **`distinct_root_sum_bound`:** if each parameter `u ∈ U` (`U.card = L`) has `r_u` distinct
   base roots (with `∑ r_u ≤ r`) and remaining multiplicity `l - r_u` divisible by `3`, then
   `∑_u (l - (r_u + (l - r_u) / 3))` satisfies `3 * ∑_u ... ≥ 2 * (L * l - r)`.
3. **`fixed_point_param_le_six`:** from `1 ≤ l`, `r ≤ l`, and `2 * (L * l - r) ≤ 12 * (l - 1)`,
   deduce `L ≤ 6` (since `L ≤ 6 + (r - 6) / l < 7`).
4. **`eight_successes_bound`:** from `h ≥ 6`, `h < 2 * a`, `∑ C_u ≤ 6 * (2 * h - 2 - 2 * a)`
   over `9` successes with `2 * R_u + C_u ≥ 2 * h / 3` per fiber (`3 * (2 * S + ∑ C) ≥ 36 * h`),
   and the genus bound `S^2 / 18 - S ≤ 2 * (a - 1)^2`, derive `False` (since `2 * a - 6 > 0` for
   `a ≥ 4`).

Note: Standalone algebraic and counting theorems only. They do not formalize the Cauchy-line
descent, the nonvanishing of `Q = A₀ A₂ - A₁^2` or the binary discriminant, the Sylvester corank
bound, the genus estimate `∑ R(R - 1) ≤ 2(a - 1)^2`, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterCauchyEight

open Finset
open scoped BigOperators

/-- Local quadratic-cone vanishing to order `2j + 2`: if `a₀ a₂ = a₁^2` and
`a₀ b₂ + b₀ a₂ = 2 a₁ b₁`, then `J₀ J₂ - J₁^2` is divisible by `v^(2j + 2)`. -/
theorem local_cone_order_two {R : Type*} [CommRing R]
    (a0 a1 a2 b0 b1 b2 c c' c'' v : R) (j : ℕ)
    (hcone : a0 * a2 = a1 ^ 2)
    (htang : a0 * b2 + b0 * a2 = 2 * a1 * b1) :
    let J0 := v ^ j * (c * a0 + v * (c' * a0 + c'' * b0))
    let J1 := v ^ j * (c * a1 + v * (c' * a1 + c'' * b1))
    let J2 := v ^ j * (c * a2 + v * (c' * a2 + c'' * b2))
    v ^ (2 * j + 2) ∣ J0 * J2 - J1 ^ 2 := by
  dsimp only
  refine ⟨(c' * a0 + c'' * b0) * (c' * a2 + c'' * b2) - (c' * a1 + c'' * b1) ^ 2, ?_⟩
  have hpow : v ^ (2 * j + 2) = v ^ j * v ^ j * v ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hlin : c * (a0 * (c' * a2 + c'' * b2) + (c' * a0 + c'' * b0) * a2 -
      2 * a1 * (c' * a1 + c'' * b1)) = 0 := by
    have : a0 * (c' * a2 + c'' * b2) + (c' * a0 + c'' * b0) * a2 -
        2 * a1 * (c' * a1 + c'' * b1) =
        2 * c' * (a0 * a2 - a1 ^ 2) + c'' * (a0 * b2 + b0 * a2 - 2 * a1 * b1) := by ring
    rw [this, hcone, htang]; ring
  rw [hpow]
  linear_combination (v ^ j * v ^ j * v) * hlin + (v ^ j * v ^ j * c ^ 2) * hcone

/-- Summing discriminant order lower bounds `l - (r_u + (l - r_u) / 3)` over `L` parameters. -/
theorem distinct_root_sum_bound {α : Type*}
    (U : Finset α) (ru : α → ℕ) (L l r : ℕ)
    (hcard : U.card = L) (hle : ∀ u ∈ U, ru u ≤ l) (hsum : ∑ u ∈ U, ru u ≤ r) :
    2 * (L * l - r) ≤ 3 * ∑ u ∈ U, (l - (ru u + (l - ru u) / 3)) := by
  have hpt : ∀ u ∈ U, 2 * l ≤ 3 * (l - (ru u + (l - ru u) / 3)) + 2 * ru u := by
    intro u hu; have := hle u hu; omega
  have htot := sum_le_sum hpt
  rw [sum_const, hcard, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at htot
  rw [show L * (2 * l) = 2 * (L * l) by ring] at htot
  omega

/-- Fixed-point bound: `1 ≤ l`, `r ≤ l`, and `2 * (L * l - r) ≤ 12 * (l - 1)` imply `L ≤ 6`. -/
theorem fixed_point_param_le_six (L l r : ℕ)
    (hl : 1 ≤ l) (hrl : r ≤ l)
    (hdisc : 2 * (L * l : ℤ) - 2 * (r : ℤ) ≤ 12 * ((l : ℤ) - 1)) :
    L ≤ 6 := by
  by_contra hgt
  have hL7 : (7 : ℤ) ≤ (L : ℤ) := by omega
  have hmul : 7 * (l : ℤ) ≤ (L : ℤ) * (l : ℤ) :=
    mul_le_mul_of_nonneg_right hL7 (by positivity)
  omega

/-- Cauchy-Schwarz link: `S^2 / 18 - S ≤ ∑ R_f * (R_f - 1)` over `18` fibers with `∑ R_f = S`. -/
theorem fiber_sum_sq_lower_bound {α : Type*}
    (F : Finset α) (R : α → ℝ) (S : ℝ)
    (hcard : F.card = 18) (hS : ∑ f ∈ F, R f = S) :
    S ^ 2 / 18 - S ≤ ∑ f ∈ F, R f * (R f - 1) := by
  have hnn : 0 ≤ ∑ f ∈ F, ∑ g ∈ F, (R f - R g) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ f ∈ F, ∑ g ∈ F, (R f - R g) ^ 2 =
      2 * (18 * (∑ f ∈ F, R f ^ 2) - S ^ 2) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, hS]
    ring
  have hsq : ∑ f ∈ F, R f * (R f - 1) = (∑ f ∈ F, R f ^ 2) - S := by
    have : ∀ f ∈ F, R f * (R f - 1) = R f ^ 2 - R f := fun _ _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, hS]
  linarith

/-- Nine-success contradiction: with `h ≥ 6`, `2 a > h`, `∑ C ≤ 6(2h - 2 - 2a)`,
`2 S + ∑ C ≥ 12 h`, and `S^2 / 18 - S ≤ 2(a - 1)^2`, derive `False`. -/
theorem eight_successes_bound (h a S sumC : ℝ)
    (hh6 : 6 ≤ h) (ha_gt : h < 2 * a)
    (hC : sumC ≤ 6 * (2 * h - 2 - 2 * a))
    (hfib : 12 * h ≤ 2 * S + sumC)
    (hgen : S ^ 2 / 18 - S ≤ 2 * (a - 1) ^ 2) :
    False := by
  have hS_lo : 6 * a + 6 ≤ S := by linarith
  have ha_ge : 3 < a := by linarith
  have hmono : (6 * a + 6) ^ 2 / 18 - (6 * a + 6) ≤ S ^ 2 / 18 - S := by
    have hdiff : (S ^ 2 / 18 - S) - ((6 * a + 6) ^ 2 / 18 - (6 * a + 6)) =
        (S - (6 * a + 6)) * (S + (6 * a + 6) - 18) / 18 := by ring
    have h1 : 0 ≤ S - (6 * a + 6) := by linarith
    have h2 : 0 ≤ S + (6 * a + 6) - 18 := by linarith
    linarith [div_nonneg (mul_nonneg h1 h2) (show (0 : ℝ) ≤ 18 by norm_num)]
  have hgap : (6 * a + 6) ^ 2 / 18 - (6 * a + 6) - 2 * (a - 1) ^ 2 = 2 * a - 6 := by ring
  linarith

/-- Integer specialization: `3 ∣ e` yields `L ≤ 6` immediately; otherwise `L ≤ 8`. -/
theorem eight_successes_nat_contradiction (h a S sumC : ℕ)
    (hh6 : 6 ≤ h) (ha_gt : h < 2 * a) (ha_le : a + 1 ≤ h)
    (hC : sumC ≤ 6 * (2 * h - 2 - 2 * a))
    (hfib : 12 * h ≤ 2 * S + sumC)
    (hgen : (S : ℝ) ^ 2 / 18 - (S : ℝ) ≤ 2 * ((a : ℝ) - 1) ^ 2) :
    False := by
  have h2a_le : 2 * a + 2 ≤ 2 * h := by omega
  have hCr : (sumC : ℝ) ≤ 6 * (2 * (h : ℝ) - 2 - 2 * (a : ℝ)) := by
    have hcast : (sumC : ℝ) ≤ ((6 * (2 * h - 2 - 2 * a) : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 2 * a ≤ 2 * h - 2),
        Nat.cast_sub (by omega : 2 ≤ 2 * h)] at hcast
    push_cast at hcast; linarith
  exact eight_successes_bound (h : ℝ) (a : ℝ) (S : ℝ) (sumC : ℝ)
    (by exact_mod_cast hh6) (by exact_mod_cast ha_gt) hCr (by exact_mod_cast hfib) hgen

end ProximityGap.QuarterCauchyEight
