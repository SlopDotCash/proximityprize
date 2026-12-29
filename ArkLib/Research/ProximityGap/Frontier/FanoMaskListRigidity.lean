/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Fano Hyperplane Mask List Rigidity in Odd Characteristic

Formalizes the characteristic-obstruction identity showing that a projective
realization of the seven Fano lines cannot occur in odd characteristic, plus
the degree-counting contradiction excluding seven binary hyperplane masks on
any domain with class size `b > 63 * h - 6`.

Main results:
- `fano_odd_char_obstruction`: in any field with `2 ≠ 0`, nonzero coordinates
  satisfying the three Fano incidences `a*y = b*x`, `c*z = d*x`, `e*z = f*y`
  and pair-sum collinearity `a*d*e + b*c*f = 0` are impossible.
- `fano_degree_contradiction`: for `1 ≤ h` and `63 * h - 6 < b`,
  `b + 7 * h - 1 < 7 * (b - 3 * h - 5 * (10 * h - 1))`.
- `fano_production_h_bound`: at `b = 2^27`, `h = 2130440` satisfies
  `63 * h - 6 < b` while `h = 2130441` does not.
- `fano_char2_mask_count`: for `4 ≤ n` divisible by `4`,
  `n / 2 - n / 4 - 1 = n / 4 - 1`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- In any field of characteristic not `2`, the seven-point Fano incidence
system with nonzero projective coordinates `a, b, c, d, e, f, x, y, z` is
inconsistent. -/
theorem fano_odd_char_obstruction {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (a b c d e f x y z : K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : a * y = b * x) (h2e : c * z = d * x) (h3 : e * z = f * y)
    (hcol : a * d * e + b * c * f = 0) :
    False := by
  have hprod : a * d * e * (x * y * z) = b * c * f * (x * y * z) := by
    calc a * d * e * (x * y * z)
        = (a * y) * (d * x) * (e * z) := by ring
      _ = (b * x) * (c * z) * (f * y) := by rw [h1, h2e, h3]
      _ = b * c * f * (x * y * z) := by ring
  have hxyz : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  have heq : a * d * e = b * c * f := mul_right_cancel₀ hxyz hprod
  have hzero : 2 * (b * c * f) = 0 := by
    calc 2 * (b * c * f) = b * c * f + b * c * f := by ring
      _ = a * d * e + b * c * f := by rw [heq]
      _ = 0 := hcol
  have hbcf : b * c * f ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) hf
  exact (mul_ne_zero h2 hbcf) hzero

/-- With `c = 10 * h - 1` and `D = b + 7 * h - 1`, the hypothesis
`b > 63 * h - 6` forces `7 * (b - 3 * h - 5 * c) > D`. -/
theorem fano_degree_contradiction (b h : ℕ) (hh : 1 ≤ h) (hb : 63 * h - 6 < b) :
    let c : ℕ := 10 * h - 1
    let D : ℕ := b + 7 * h - 1
    D < 7 * (b - 3 * h - 5 * c) := by
  dsimp only
  omega

/-- At production class size `b = 2^27`, the rigidity threshold permits up to
`h = 2130440` deletions per word. -/
theorem fano_production_h_bound :
    let b : ℕ := 2 ^ 27
    63 * 2130440 - 6 < b ∧ b ≤ 63 * 2130441 - 6 := by
  norm_num

/-- Degree arithmetic for the characteristic-two control on `F_{2^m}` with
`4 ≤ n` divisible by `4`. -/
theorem fano_char2_mask_count (n : ℕ) (h4 : 4 ∣ n) (hn : 4 ≤ n) :
    n / 2 - n / 4 - 1 = n / 4 - 1 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
