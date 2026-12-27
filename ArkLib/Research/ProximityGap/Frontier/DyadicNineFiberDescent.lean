/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exclusion of three full nine-point fibers on every complex dyadic grid
(`dyadic-nine-fiber-descent.md`)

Standalone Mathlib-only formalization of the mod-`4` pigeonhole splits, the reflection parity
swap, the `δ_j + δ_k = 0` parity contradiction, and the odd-degree obstruction from
`docs/research/proximity-gap/dyadic-nine-fiber-descent.md`:

1. **`three_odd_pair_obstruction`:** for `d1 d2 d3 : ℤ` with `d1 + d2 = 0`, `d2 + d3 = 0`,
   `d3 + d1 = 0`, proves `d1 = 0 ∧ d2 = 0 ∧ d3 = 0`, and hence cannot all be odd (in particular,
   if `d1` has the parity of `d - 2` for odd `d`, this is a contradiction).
2. **`nine_even_mod4_pigeonhole`:** for `a b : ℕ`:
   - `a + b = 9 → 5 ≤ a ∨ 5 ≤ b` (so nine even sites include five in one class mod `4`),
   - `a + b = 7 → a ≤ 4 → b ≤ 4 → (a = 4 ∧ b = 3) ∨ (a = 3 ∧ b = 4)` (the forced `4, 3` split).
3. **`reflection_swaps_parity`:** for even `M : ℕ` (`2 ≤ M`, `2 ∣ M`), odd `a : ℕ`, and `b < M`,
   proves that the reflected index `(a + M - b) % M` has opposite parity to `b`
   (`(a + M - b) % M % 2 = 1 - b % 2`).
4. **`antipodal_norm_parity`:** for `u v k1 k2 : ℕ` with `2 * k1 ≤ u`, `2 * k2 ≤ v`, and
   `Odd (u + v)`, proves `Odd (((u - 2 * k1 : ℕ) : ℤ) - ((v - 2 * k2 : ℕ) : ℤ))` (deleting
   internal antipodal pairs preserves the odd parity of `δ_s = ‖H_s‖ - ‖L_s‖`).

This file does NOT formalize the complex cyclotomic primitive-unit independence lemma, the
two-frequency Fourier descent, or the full proof excluding three nine-point fibers on `μ_N`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.DyadicNineFiberDescent

/-! ### 1. Three reflection equations force `δ_1 = δ_2 = δ_3 = 0`, contradicting odd parity -/

theorem three_odd_pair_obstruction (d1 d2 d3 : ℤ)
    (h12 : d1 + d2 = 0) (h23 : d2 + d3 = 0) (h31 : d3 + d1 = 0) :
    d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ ¬Odd d1 := by
  have hd1 : d1 = 0 := by omega
  have hd2 : d2 = 0 := by omega
  have hd3 : d3 = 0 := by omega
  refine ⟨hd1, hd2, hd3, ?_⟩
  rw [hd1]
  rintro ⟨k, hk⟩
  omega

/-! ### 2. Mod-`4` pigeonhole splits for `9` and `7` even sites -/

theorem nine_even_mod4_pigeonhole (a b : ℕ) :
    (a + b = 9 → 5 ≤ a ∨ 5 ≤ b) ∧
    (a + b = 7 → a ≤ 4 → b ≤ 4 → (a = 4 ∧ b = 3) ∨ (a = 3 ∧ b = 4)) := by
  omega

/-! ### 3. Reflection in an odd index swaps parity modulo an even `M` -/

theorem reflection_swaps_parity (M a b : ℕ) (hM : 2 ∣ M) (ha : Odd a) (hb : b < M) :
    (a + M - b) % M % 2 = 1 - b % 2 := by
  rcases hM with ⟨m, rfl⟩
  rcases ha with ⟨k, rfl⟩
  have hmod : (2 * k + 1 + 2 * m - b) % (2 * m) % 2 = (2 * k + 1 + 2 * m - b) % 2 :=
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)
  rw [hmod]
  omega

/-! ### 4. Antipodal pair cancellation preserves odd parity of `δ_s` -/

theorem antipodal_norm_parity (u v k1 k2 : ℕ)
    (hk1 : 2 * k1 ≤ u) (hk2 : 2 * k2 ≤ v) (hodd : Odd (u + v)) :
    Odd (((u - 2 * k1 : ℕ) : ℤ) - ((v - 2 * k2 : ℕ) : ℤ)) := by
  rcases hodd with ⟨m, hm⟩
  refine ⟨(m : ℤ) - (v : ℤ) - (k1 : ℤ) + (k2 : ℤ), ?_⟩
  omega

end ArkLib.Research.ProximityGap.Frontier.DyadicNineFiberDescent
