/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Fixed parity profile gives at most three partitions (`quarter-cauchy-three.md`)

Standalone Mathlib-only formalization of the moving-zero count, equal-split binomial lower
bounds, `e > 1` excess contradiction, and `e = 1` exact-equality odd-parity contradiction
in `docs/research/proximity-gap/quarter-cauchy-three.md`:

1. **`cauchy_three_forced_zeros`:** for `N = 3 * m`, `m - 2 ≤ r ≤ m - 1`, and
   `g = N - 1 - r - d`, we have `3 * (3 + r) > 3 * m` and `2 * m - g = d + r - m + 1 ≥ d - 1`.
2. **`binom_split_lower_bound`:** for all `x y : ℕ` with `x + y = s`,
   `s * (s - 2) ≤ 2 * (x * (x - 1) + y * (y - 1))`, with strict inequality
   `s * (s - 2) + 1 ≤ 2 * (x * (x - 1) + y * (y - 1))` whenever `s % 2 = 1`.
3. **`cauchy_three_e_gt_one_contradiction`:** for `h ≥ 2`, `4 * (a * (a - 2) / 4) + h > (a - 1)^2`
   (specifically `a * (a - 2) + h > (a - 1)^2` over `ℤ`).
4. **`cauchy_three_e_eq_one_contradiction`:** for `N = 3 * 268435454 = 805306362`, the four
   parameters' charged cost plus extra ramification `2 * a - 2` equals `(a - 1)^2` identically;
   equality forces `2 * a - 2 = N`, `a = 402653182` (even), `Odd (a - 1)`, and therefore a
   strict contradiction with the odd-split lower bound.

Note: Standalone algebraic and parity theorems only. They do not formalize the Cauchy test,
quotient descent by `U`, the branch-multiplicity genus accounting on the critical-value curve,
or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterCauchyThree

/-- Kernel-dimension and forced moving-zero inequalities at `N = 3 * m`, `m - 2 ≤ r ≤ m - 1`. -/
theorem cauchy_three_forced_zeros (m r d : ℕ)
    (hr_lo : m - 2 ≤ r) (_hr_hi : r ≤ m - 1) (hm2 : 2 ≤ m)
    (hd_le : r + d + 1 ≤ 3 * m) :
    3 * m < 3 * (3 + r) ∧
    (2 * m : ℤ) - ((3 * m - 1 - r - d : ℕ) : ℤ) = (d : ℤ) + (r : ℤ) - (m : ℤ) + 1 ∧
    (d : ℤ) - 1 ≤ (d : ℤ) + (r : ℤ) - (m : ℤ) + 1 := by
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.cast_sub (by omega : d ≤ 3 * m - 1 - r),
      Nat.cast_sub (by omega : r ≤ 3 * m - 1),
      Nat.cast_sub (by omega : 1 ≤ 3 * m)]
  push_cast; ring

/-- Equal-split binomial lower bound: for `x + y = s`,
`s * (s - 2) ≤ 2 * (x * (x - 1) + y * (y - 1))`, strengthened by `+1` when `s` is odd. -/
theorem binom_split_lower_bound (x y : ℕ) :
    let s : ℤ := (x : ℤ) + (y : ℤ)
    s * (s - 2) ≤ 2 * ((x : ℤ) * ((x : ℤ) - 1) + (y : ℤ) * ((y : ℤ) - 1)) ∧
    (s % 2 = 1 →
      s * (s - 2) + 1 ≤ 2 * ((x : ℤ) * ((x : ℤ) - 1) + (y : ℤ) * ((y : ℤ) - 1))) := by
  dsimp only
  have hid : 2 * ((x : ℤ) * ((x : ℤ) - 1) + (y : ℤ) * ((y : ℤ) - 1)) -
      ((x : ℤ) + (y : ℤ)) * ((x : ℤ) + (y : ℤ) - 2) =
      ((x : ℤ) - (y : ℤ)) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))], fun hodd => ?_⟩
  have hdiff_ne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
  have hsq_ge : 1 ≤ ((x : ℤ) - (y : ℤ)) ^ 2 := by
    rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt <;> nlinarith
  linarith

/-- For `e > 1` (`h ≥ 2`), distributing `a` across two special fibers per parameter over
`4` parameters plus `h` from `Π` strictly exceeds the arithmetic genus `(a - 1)^2`. -/
theorem cauchy_three_e_gt_one_contradiction (a h : ℤ) (hh : 2 ≤ h) :
    (a - 1) ^ 2 < a * (a - 2) + h := by
  nlinarith

/-- For `e = 1` at `N = 3 * 268435454 = 805306362`, four parameters plus extra ramification
`extra ≥ 2 * a - 2` achieve equality iff `extra = 2 * a - 2 = N`, forcing `a = 402653182`
(even) and `a - 1` odd, contradicting the integer split lower bound. -/
theorem cauchy_three_e_eq_one_contradiction (a extra : ℤ)
    (x y : Fin 4 → ℕ)
    (hsum : ∀ i : Fin 4, (x i : ℤ) + (y i : ℤ) = a - 1)
    (hextra_ram : 2 * a - 2 ≤ extra)
    (hgen : (∑ i : Fin 4, (2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)))) +
      4 * extra ≤ 4 * (a - 1) ^ 2)
    (heq_pi : extra = 2 * a - 2 → (805306362 : ℤ) = extra) :
    False := by
  have hcharge_ge : ∀ i : Fin 4, (a - 1) * (a - 3) ≤
      2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)) := by
    intro i
    have hid : 2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)) -
        ((x i : ℤ) + (y i : ℤ)) * ((x i : ℤ) + (y i : ℤ) - 2) =
        ((x i : ℤ) - (y i : ℤ)) ^ 2 := by ring
    rw [hsum i] at hid
    have hsimp : a - 1 - 2 = a - 3 := by ring
    rw [hsimp] at hid
    nlinarith [sq_nonneg ((x i : ℤ) - (y i : ℤ))]
  have hsum_ge : 4 * ((a - 1) * (a - 3)) ≤
      ∑ i : Fin 4, 2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcharge_ge i
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have halg : 4 * ((a - 1) * (a - 3)) + 4 * (2 * a - 2) = 4 * (a - 1) ^ 2 := by ring
  have hextra_eq : extra = 2 * a - 2 := by linarith
  have hN : (805306362 : ℤ) = 2 * a - 2 := by rw [← hextra_eq, ← heq_pi hextra_eq]
  have ha_eq : a = 402653182 := by omega
  have hstrict : ∀ i : Fin 4, (a - 1) * (a - 3) + 1 ≤
      2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)) := by
    intro i
    have hid : 2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)) -
        ((x i : ℤ) + (y i : ℤ)) * ((x i : ℤ) + (y i : ℤ) - 2) =
        ((x i : ℤ) - (y i : ℤ)) ^ 2 := by ring
    rw [hsum i, show a - 1 - 2 = a - 3 by ring] at hid
    have hne : (x i : ℤ) - (y i : ℤ) ≠ 0 := by have := hsum i; omega
    have hsq : 1 ≤ ((x i : ℤ) - (y i : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    linarith
  have hsum_strict : 4 * ((a - 1) * (a - 3) + 1) ≤
      ∑ i : Fin 4, 2 * ((x i : ℤ) * ((x i : ℤ) - 1) + (y i : ℤ) * ((y i : ℤ) - 1)) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => hstrict i
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  linarith

/-- Check the exact constant `3 * 268435454 = 805306362`, `a = 402653182`, and odd `a - 1`. -/
theorem cauchy_three_concrete_parity :
    3 * 268435454 = 805306362 ∧
    2 * 402653182 - 2 = 805306362 ∧
    402653182 % 2 = 0 ∧
    (402653182 - 1) % 2 = 1 := by
  decide

end ProximityGap.QuarterCauchyThree
