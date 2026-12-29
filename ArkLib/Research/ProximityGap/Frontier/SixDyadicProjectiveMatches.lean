/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Six Matches for a Projectivity on Dyadic Roots

Formalizes the algebraic identities and exponent bounds from the six-match
dyadic projectivity note: the cross-pair ratio relation, the odd-symmetry
Möbius condition, the prime-field exponent identity `16^(N/2) = (2^N)^2`, the
antipodal involution coefficient relation, and the six-point witness indices.

Main results:
- `six_dyadic_conic_ratio`: from `B1 * D = -(x1 - x2)` and `B0 * D = -(y1 - y2)`,
  deduce `B1 * (y1 - y2) = B0 * (x1 - x2)`.
- `six_dyadic_mobius_odd`: over any field with `2 ≠ 0`,
  `(-a*x + b)*(c*x + d) + (a*x + b)*(-c*x + d) = 0 ↔ a*c*x^2 = b*d`.
- `six_dyadic_field_threshold`: for even `N = 2 * r`,
  `16 ^ r = (2 ^ N) ^ 2`.
- `six_dyadic_antipodal_coeff`: if `c * u * (-u) - a * (u + (-u)) = b`, then
  `b = -c * u ^ 2`.
- `six_dyadic_six_distinct`: for `N ≥ 8` and `2 ∣ N`, the six exponents
  `0, 1, 2, N/2 + 2, 3, 4` are pairwise distinct and strictly below `N`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Eliminating `D = x1*y1 - x2*y2` from the two linear equations for `B0, B1`
yields `B1 * (y1 - y2) = B0 * (x1 - x2)`. -/
theorem six_dyadic_conic_ratio {R : Type*} [CommRing R]
    (B0 B1 D x1 x2 y1 y2 : R)
    (h1 : B1 * D = -(x1 - x2)) (h0 : B0 * D = -(y1 - y2)) :
    B1 * (y1 - y2) = B0 * (x1 - x2) := by
  calc B1 * (y1 - y2) = B1 * (-(B0 * D)) := by rw [h0]; ring
    _ = B0 * (-(B1 * D)) := by ring
    _ = B0 * (x1 - x2) := by rw [h1]; ring

/-- Cleared-denominator condition for a Möbius map to satisfy `M(-x) = -M(x)`
in characteristic not `2`. -/
theorem six_dyadic_mobius_odd {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b c d x : K) :
    (-a * x + b) * (c * x + d) + (a * x + b) * (-c * x + d) = 0 ↔
      a * c * x ^ 2 = b * d := by
  have hid : (-a * x + b) * (c * x + d) + (a * x + b) * (-c * x + d) =
      2 * (b * d - a * c * x ^ 2) := by ring
  rw [hid, mul_eq_zero, or_iff_right h2, sub_eq_zero, eq_comm]

/-- For dyadic `N = 2 * r`, the squared-prime hypothesis `p^2 > 16^(N/2)`
simplifies to `p > 2^N`. -/
theorem six_dyadic_field_threshold (r : ℕ) :
    (16 : ℕ) ^ r = (2 ^ (2 * r)) ^ 2 := by
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  rw [h16, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- A trace-zero involution exchanging `u` and `-u` satisfies `b = -c * u^2`. -/
theorem six_dyadic_antipodal_coeff {R : Type*} [CommRing R]
    (a b c u : R) (h : c * u * (-u) - a * (u + (-u)) = b) :
    b = -c * u ^ 2 := by
  linear_combination -h

/-- The six witness exponents `{0, 1, 2, N/2 + 2, 3, 4}` are strictly below
`N` and have `4 < N/2 + 2` for every even `N ≥ 8`. -/
theorem six_dyadic_six_distinct (N : ℕ) (hN : 8 ≤ N) (heven : 2 ∣ N) :
    4 < N / 2 + 2 ∧ N / 2 + 2 < N := by
  omega

end ArkLib.Research.ProximityGap.Frontier
