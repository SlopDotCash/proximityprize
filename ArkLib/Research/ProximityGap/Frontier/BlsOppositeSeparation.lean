/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# BLS Opposite Separation

Exact algebraic identities and coprime-factor divisibility checks for the
BLS12-381 scalar prime and order-256 unit-collision coordinates
(`docs/research/proximity-gap/bls-opposite-separation.md`).

Main results:
- `bos_cayley_symmetries`: over any field with `a != 1`, `a != -1`, and `a != 0`,
  the Cayley element `c(a) = (1 + a) / (1 - a)` satisfies `c(a^-1) = -c(a)` and
  `c(-a) = 1 / c(a)`.
- `bos_diff_cap`: if `x1, x2 <= 2` and `y1, y2 <= 2`, then the integer
  difference `(x1 - y1) - (x2 - y2)` has absolute value at most `4`.
- `bos_odd_profile_zero`: when sibling leaves share equal occupancies
  `xb = xb'` and `xc = xc'`, the difference `(xb - xc) - (xb' - xc')` vanishes.
- `bos_bls_prime_factors`: every listed prime-power factor (`2^32, 3, 11, 19,
  10177, 125527, 859267, 906349^2, 52437899, 254760293^2`) divides `p - 1`
  for the BLS12-381 scalar prime `p`.
- `bos_bls_256_divides`: `256` divides `p - 1` for the BLS12-381 scalar prime.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Cayley-transform symmetries `c(a^-1) = -c(a)` and `c(-a) = (c(a))^-1`. -/
theorem bos_cayley_symmetries {K : Type*} [Field K] (a : K)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    (1 + a⁻¹) / (1 - a⁻¹) = -((1 + a) / (1 - a)) ∧
    (1 + -a) / (1 - -a) = ((1 + a) / (1 - a))⁻¹ := by
  have h1 : (1 : K) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have h2 : (1 : K) + a ≠ 0 := by
    intro h
    apply ham1
    exact eq_neg_of_add_eq_zero_right h
  have h3 : (1 : K) - a⁻¹ ≠ 0 := by
    intro h
    apply ha1
    have : a⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact inv_eq_one.mp this
  have h4 : (1 : K) - -a ≠ 0 := by simpa [sub_neg_eq_add] using h2
  constructor
  · field_simp [ha0, h1, h3]
    ring
  · field_simp [h1, h2, h4]
    ring

/-- Paired occupancies `d_b = x_b - x_{128-b}` with `x <= 2` satisfy `|delta| <= 4`. -/
theorem bos_diff_cap (x1 y1 x2 y2 : ℕ)
    (hx1 : x1 ≤ 2) (hy1 : y1 ≤ 2) (hx2 : x2 ≤ 2) (hy2 : y2 ≤ 2) :
    |(x1 : ℤ) - y1 - ((x2 : ℤ) - y2)| ≤ 4 := by
  rw [abs_le]
  omega

/-- Equal sibling occupancies force zero coordinate difference `delta_b = 0`. -/
theorem bos_odd_profile_zero (xb xc xb' xc' : ℤ)
    (hb : xb = xb') (hc : xc = xc') :
    (xb - xc) - (xb' - xc') = 0 := by
  omega

/-- Every listed prime-power factor divides `p - 1` for the BLS12-381 scalar prime `p`. -/
theorem bos_bls_prime_factors :
    let pm1 : ℕ :=
      52435875175126190479447740508185965837690552500527637822603658699938581184512
    2 ^ 32 ∣ pm1 ∧ 3 ∣ pm1 ∧ 11 ∣ pm1 ∧ 19 ∣ pm1 ∧
    10177 ∣ pm1 ∧ 125527 ∣ pm1 ∧ 859267 ∣ pm1 ∧
    906349 ^ 2 ∣ pm1 ∧ 52437899 ∣ pm1 ∧ 254760293 ^ 2 ∣ pm1 := by
  norm_num

/-- `256` divides `p - 1` for the BLS12-381 scalar prime `p`. -/
theorem bos_bls_256_divides :
    256 ∣
      (52435875175126190479447740508185965837690552500527637822603658699938581184512 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
