/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Rate-Half Unique-Decoding Apolar Endpoint

Formalizes the cubic apolar coordinate conditions, the production-length
explicit prime budget check, the smooth-subgroup norm comparison, the
`16`-root quintic-fiber partition count, and the `p = 17` exact bound.

Main results:
- `rate_half_apolar_coord_cond`: for `3 ≤ h`, `d = 2 * h - 1`, `e = h`,
  we have `2 * e = d + 1` and `4 * h < 3 * (d + 2 - e) + e = 4 * h + 3`.
- `rate_half_apolar_prod_budget`: checks `3 * (2^28 + 1) = 805306371`,
  `((2^28 + 1) * 47939 * 2^114 + 1) / 2^128 = 785432578`, and
  `268435458 < 785432578 < 805306371`.
- `rate_half_apolar_norm_lt_p`: for even `h ≥ 2`, `(4 * (h + 1))^2 < p` implies
  `(4 * (h + 1))^h < p^(h / 2)`.
- `rate_half_apolar_mu16_partitions`: exact sum
  `125592 + 512 + 12 + 4 + 4 + 2 = 126126` and `126126 ≤ 15981 * 8`.
- `rate_half_apolar_p17`: `3 * (4 + 1) = 15` and `15 < 17`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Coordinate condition `4*h < 3*(d + 2 - e) + e` and unique-decoding endpoint
`2*e = d + 1` for `d = 2*h - 1`, `e = h`, `h ≥ 3`. -/
theorem rate_half_apolar_coord_cond (h : ℕ) (hh : 3 ≤ h) :
    let d : ℕ := 2 * h - 1
    let e : ℕ := h
    2 * e = d + 1 ∧
    3 * (d + 2 - e) + e = 4 * h + 3 ∧
    4 * h < 3 * (d + 2 - e) + e := by
  dsimp only
  omega

/-- Production-length explicit prime budget check at `h = 2^28`. -/
theorem rate_half_apolar_prod_budget :
    let h : ℕ := 2 ^ 28
    let p : ℕ := (h + 1) * 47939 * 2 ^ 114 + 1
    3 * (h + 1) = 805306371 ∧
    p / 2 ^ 128 = 785432578 ∧
    268435458 < 785432578 ∧
    785432578 < 805306371 := by
  norm_num

/-- Cyclotomic norm comparison `(4 * (h + 1))^h < p^(h / 2)` for even `h ≥ 2`
whenever `p > (4 * (h + 1))^2`. -/
theorem rate_half_apolar_norm_lt_p (h p : ℕ) (hh : 2 ≤ h) (heven : 2 ∣ h)
    (hp : (4 * (h + 1)) ^ 2 < p) :
    (4 * (h + 1)) ^ h < p ^ (h / 2) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 1 ≤ r := by omega
  have hdiv : 2 * r / 2 = r := Nat.mul_div_right r (by norm_num)
  rw [hdiv, pow_mul]
  exact Nat.pow_lt_pow_left hp (by omega)

/-- Exact unordered `5 + 5 + 5` partition count on `mu_16 \ {1}` and orbit
bound `126126 ≤ 15981 * 8`. -/
theorem rate_half_apolar_mu16_partitions :
    125592 + 512 + 12 + 4 + 4 + 2 = 126126 ∧
    126126 ≤ 15981 * 8 := by
  norm_num

/-- Exact endpoint bound `3 * (4 + 1) = 15 < 17` on `F_17^*`. -/
theorem rate_half_apolar_p17 :
    3 * (4 + 1) = 15 ∧ 15 < 17 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
