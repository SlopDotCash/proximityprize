/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Three Transpositions on Dyadic Roots

Formalizes the algebraic identities for the three-pair trace-zero involution
matrix `(a, b, c) = (S_3, -S_1*S_3, S_2)`, its nondegeneracy discriminant
`a^2 + b*c = -u*v*w*(u+v)*(u+w)*(v+w)`, the matching and component counts, the
uniform `29`-unit penalty, and the exceptional Möbius condition
`A * C * Z^2 = B * D`.

Main results:
- `dyadic_trace_zero_involution`: cleared-denominator proof that the
  trace-zero matrix exchanges `u` with `-v*w/u` (and symmetrically `v, w`).
- `dyadic_trace_zero_disc`: `a^2 + b*c = -u*v*w*(u+v)*(u+w)*(v+w)`.
- `dyadic_matching_and_components`: `11*9*7*5*3 = 10395` and
  `15491 + 67 + 34 + 282 + 56 = 15930`.
- `dyadic_uniform_penalty`: `6 + 10 + 10 + 3 = 29`.
- `dyadic_exceptional_mobius`: for `2 ≠ 0` in a field,
  `(-A*Z + B)*(C*Z + D) + (A*Z + B)*(-C*Z + D) = 0 ↔ A*C*Z^2 = B*D`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Cleared-denominator verification that the trace-zero matrix with
`a = u*v*w`, `b = -(u+v+w)*u*v*w`, `c = u*v + v*w + w*u` satisfies the pair
involution equation `c*x*y - a*(x+y) = b` for `(x, y) = (u, -v*w/u)`. -/
theorem dyadic_trace_zero_involution {R : Type*} [CommRing R] (u v w : R) :
    let S1 : R := u + v + w
    let S2 : R := u * v + v * w + w * u
    let S3 : R := u * v * w
    let a : R := S3
    let b : R := -S1 * S3
    let c : R := S2
    c * u * (-(v * w)) - a * (u ^ 2 - v * w) = b * u := by
  dsimp only
  ring

/-- Exact nondegeneracy identity for the three-pair trace-zero involution
matrix over any commutative ring. -/
theorem dyadic_trace_zero_disc {R : Type*} [CommRing R] (u v w : R) :
    let S1 : R := u + v + w
    let S2 : R := u * v + v * w + w * u
    let S3 : R := u * v * w
    let a : R := S3
    let b : R := -S1 * S3
    let c : R := S2
    a ^ 2 + b * c = -(u * v * w * (u + v) * (u + w) * (v + w)) := by
  dsimp only
  ring

/-- Exact number of perfect matchings of twelve signed monomials (`10,395`)
and sum of the five classified component totals (`15,930`). -/
theorem dyadic_matching_and_components :
    11 * 9 * 7 * 5 * 3 = 10395 ∧
    15491 + 67 + 34 + 282 + 56 = 15930 := by
  norm_num

/-- Sum of the antipodal (`6`), two anchor-orientation (`10`, `10`), and
reflection (`3`) penalty bounds yielding the uniform `29`-unit bound. -/
theorem dyadic_uniform_penalty :
    6 + 10 + 10 + 3 = 29 := by
  norm_num

/-- Cleared-denominator characterization of the exceptional condition
`M(-Z) = -M(Z)` for a fractional-linear map `M(Z) = (A*Z + B)/(C*Z + D)`
in characteristic not `2`. -/
theorem dyadic_exceptional_mobius {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (A B C D Z : K) :
    (-A * Z + B) * (C * Z + D) + (A * Z + B) * (-C * Z + D) = 0 ↔
      A * C * Z ^ 2 = B * D := by
  have hid : (-A * Z + B) * (C * Z + D) + (A * Z + B) * (-C * Z + D) =
      2 * (B * D - A * C * Z ^ 2) := by ring
  rw [hid, mul_eq_zero, or_iff_right h2, sub_eq_zero, eq_comm]

end ArkLib.Research.ProximityGap.Frontier
