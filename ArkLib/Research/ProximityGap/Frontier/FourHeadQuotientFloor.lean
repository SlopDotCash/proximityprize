/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A radius floor for four heads on a power quotient (`four-head-quotient-floor.md`)

Standalone Mathlib-only formalization of the cross-product identities, nonproportional and
proportional incidence bounds, and concrete subgroup floor values from
`docs/research/proximity-gap/four-head-quotient-floor.md`:

1. **`cross_product_identity` and `proportional_no_lone_pair`:** over any commutative ring `R`,
   `(f0 - f1) * (f2 - f3) - (f0 - f2) * (f1 - f3) = -((f0 - f3) * (f1 - f2))`. Over an integral
   domain, if `U = t * V` with `t ≠ 0` and `t ≠ 1`, then equality of any single pair among
   `(f0, f1, f2, f3)` forces a third equal value (at least a triple collision).
2. **`nonprop_incidence_bound`:** for `n, q, d, r, s, E, z, e : ℕ` with `2 ∣ n`,
   `r + q * d + s ≤ n / 2`, and `E + 2 * z + q ≤ 2 * n + 2 * (r + q * d)`, proves
   `E + 2 * z + q ≤ 3 * n - 2 * s`, yielding `n + q + 2 ≤ 4 * e` both in the scalar case
   (`s = 1`, `4 * (n - e) ≤ E`) and in the paired case (`s = 2`, `4 * (n - e - 1) ≤ E`, `1 ≤ z`).
3. **`proportional_incidence_bound`:** for `n, M, q, d, r, s, a, b, c, E, z, e : ℕ` with
   `n = M * q`, `2 ∣ M`, `1 ≤ s`, `r + q * d + s ≤ n / 2`, `a + b + c = M`, `2 * c + b ≤ 2 * d`,
   and `E + z + 2 * q * a ≤ 3 * n + q * c + 3 * r`, proves `M + c ≤ a + 2 * d` and
   `E + z + q + 3 * s ≤ 3 * n`, yielding `n + q + 2 ≤ 4 * e` in both the scalar case
   (`s = 1`, `4 * (n - e) ≤ E`) and the paired case (`s = 2`, `4 * (n - e - 1) ≤ E`, `1 ≤ z`).
4. **`four_head_quotient_floor_values`:** at `n = 2^30`, verifies
   `n + n / 16 + 2 ≤ 4 * e ↔ 285212673 ≤ e` (with `285212673 ≤ 318767104`),
   `n + n / 8 + 2 ≤ 4 * e ↔ 301989889 ≤ e`, and for every `h, q : ℕ` with `3 ≤ q`,
   `¬ (4 * h + q + 2 ≤ 4 * (h + 1))`.

This file does NOT formalize the polynomial degree argument deriving `r + q * d + s ≤ n / 2`,
the root-multiplicity counting on `(X - y)^{w(y)}`, or the sixteen-fiber construction in
`rate-half-sixteen-fiber-ceiling.md`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FourHeadQuotientFloor

/-! ### 1. Cross-product identity and exclusion of lone-pair collisions -/

theorem cross_product_identity {R : Type*} [CommRing R] (f0 f1 f2 f3 : R) :
    (f0 - f1) * (f2 - f3) - (f0 - f2) * (f1 - f3) = -((f0 - f3) * (f1 - f2)) := by
  ring

theorem proportional_no_lone_pair {R : Type*} [CommRing R] [IsDomain R]
    (f0 f1 f2 f3 t : R) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (hprop : (f0 - f1) * (f2 - f3) = t * ((f0 - f2) * (f1 - f3))) :
    (f0 = f1 → f0 = f2 ∨ f1 = f3) ∧
    (f2 = f3 → f0 = f2 ∨ f1 = f3) ∧
    (f0 = f2 → f0 = f1 ∨ f2 = f3) ∧
    (f1 = f3 → f0 = f1 ∨ f2 = f3) ∧
    (f0 = f3 → f0 = f1 ∨ f0 = f2) ∧
    (f1 = f2 → f1 = f0 ∨ f1 = f3) := by
  have hdiff : (t - 1) * ((f0 - f2) * (f1 - f3)) = -((f0 - f3) * (f1 - f2)) := by
    have := cross_product_identity f0 f1 f2 f3
    linear_combination this - hprop
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have split_sub : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => mul_eq_zero.mp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : t * ((f0 - f2) * (f1 - f3)) = 0 := by rw [← hprop, h, sub_self, zero_mul]
    have hprod : (f0 - f2) * (f1 - f3) = 0 := (mul_eq_zero.mp h0).resolve_left ht0
    rcases split_sub _ _ hprod with ha | hb
    · left; exact sub_eq_zero.mp ha
    · right; exact sub_eq_zero.mp hb
  · intro h
    have h0 : t * ((f0 - f2) * (f1 - f3)) = 0 := by rw [← hprop, h, sub_self, mul_zero]
    have hprod : (f0 - f2) * (f1 - f3) = 0 := (mul_eq_zero.mp h0).resolve_left ht0
    rcases split_sub _ _ hprod with ha | hb
    · left; exact sub_eq_zero.mp ha
    · right; exact sub_eq_zero.mp hb
  · intro h
    have h0 : (f0 - f1) * (f2 - f3) = 0 := by rw [hprop, h, sub_self, zero_mul, mul_zero]
    rcases split_sub _ _ h0 with ha | hb
    · left; exact sub_eq_zero.mp ha
    · right; exact sub_eq_zero.mp hb
  · intro h
    have h0 : (f0 - f1) * (f2 - f3) = 0 := by rw [hprop, h, sub_self, mul_zero, mul_zero]
    rcases split_sub _ _ h0 with ha | hb
    · left; exact sub_eq_zero.mp ha
    · right; exact sub_eq_zero.mp hb
  · intro h
    have h0 : (t - 1) * ((f0 - f2) * (f1 - f3)) = 0 := by
      rw [hdiff, h, sub_self, zero_mul, neg_zero]
    have hprod : (f0 - f2) * (f1 - f3) = 0 := (mul_eq_zero.mp h0).resolve_left ht1'
    rcases split_sub _ _ hprod with ha | hb
    · right; exact sub_eq_zero.mp ha
    · left
      have h13 : f1 = f3 := sub_eq_zero.mp hb
      exact h.trans h13.symm
  · intro h
    have h0 : (t - 1) * ((f0 - f2) * (f1 - f3)) = 0 := by
      rw [hdiff, h, sub_self, mul_zero, neg_zero]
    have hprod : (f0 - f2) * (f1 - f3) = 0 := (mul_eq_zero.mp h0).resolve_left ht1'
    rcases split_sub _ _ hprod with ha | hb
    · left; exact h.trans (sub_eq_zero.mp ha).symm
    · right; exact sub_eq_zero.mp hb

/-! ### 2. Nonproportional incidence floor -/

theorem nonprop_incidence_bound (n q d r s E z e : ℕ)
    (hdvd : 2 ∣ n) (hdeg : r + q * d + s ≤ n / 2)
    (hinc : E + 2 * z + q ≤ 2 * n + 2 * (r + q * d)) :
    E + 2 * z + q ≤ 3 * n - 2 * s ∧
    (s = 1 → 4 * (n - e) ≤ E → n + q + 2 ≤ 4 * e) ∧
    (s = 2 → 4 * (n - e - 1) ≤ E → 1 ≤ z → n + q + 2 ≤ 4 * e) := by
  omega

/-! ### 3. Proportional incidence floor -/

theorem proportional_incidence_bound (n M q d r s a b c E z e : ℕ)
    (hn : n = M * q) (hMeven : 2 ∣ M) (hs : 1 ≤ s)
    (hdeg : r + q * d + s ≤ n / 2)
    (hsum : a + b + c = M) (hroots : 2 * c + b ≤ 2 * d)
    (hinc : E + z + 2 * q * a ≤ 3 * n + q * c + 3 * r) :
    M + c ≤ a + 2 * d ∧
    E + z + q + 3 * s ≤ 3 * n ∧
    (s = 1 → 4 * (n - e) ≤ E → n + q + 2 ≤ 4 * e) ∧
    (s = 2 → 4 * (n - e - 1) ≤ E → 1 ≤ z → n + q + 2 ≤ 4 * e) := by
  have hM : M + c ≤ a + 2 * d := by omega
  rcases hMeven with ⟨m, rfl⟩
  have hnhalf : n / 2 = m * q := by
    rw [hn]
    have : 2 * m * q = 2 * (m * q) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hgap : q ≤ n / 2 - q * d := by
    have hlt : q * d < m * q := by omega
    have hdm : d < m := by
      by_contra h
      have hle : m * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
      rw [mul_comm d q] at hle
      omega
    have hmul : (d + 1) * q ≤ m * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hdm)
    rw [Nat.succ_mul, mul_comm d q] at hmul
    omega
  have hmain : E + z + q + 3 * s ≤ 3 * n := by
    have h1 : 2 * q * (2 * m + c) ≤ 2 * q * (a + 2 * d) := Nat.mul_le_mul_left (2 * q) hM
    have h2 : 4 * (m * q) + 2 * (q * c) ≤ 2 * (q * a) + 4 * (q * d) := by linarith
    have h3 : q * c + (m * q - q * d) + 3 * s + (E + z) ≤ 3 * n := by
      have hsub : q * d ≤ m * q := by omega
      have h4 : E + z + 2 * (q * a) ≤ 3 * n + q * c + 3 * r := by linarith
      omega
    omega
  exact ⟨hM, hmain, fun hs1 hE => by omega, fun hs2 hE hz => by omega⟩

/-! ### 4. Concrete floor values and `q ≥ 3` exclusion -/

theorem four_head_quotient_floor_values :
    (∀ e : ℕ, 2 ^ 30 + 2 ^ 30 / 16 + 2 ≤ 4 * e ↔ 285212673 ≤ e) ∧
    285212673 ≤ 318767104 ∧
    (∀ e : ℕ, 2 ^ 30 + 2 ^ 30 / 8 + 2 ≤ 4 * e ↔ 301989889 ≤ e) ∧
    (∀ h q : ℕ, 3 ≤ q → ¬ (4 * h + q + 2 ≤ 4 * (h + 1))) := by
  exact ⟨fun e => by omega, by norm_num, fun e => by omega, fun h q hq => by omega⟩

end ArkLib.Research.ProximityGap.Frontier.FourHeadQuotientFloor
