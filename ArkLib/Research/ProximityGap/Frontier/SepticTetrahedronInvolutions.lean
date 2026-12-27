/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Six-site fibers of a septic on mu_32 (`septic-tetrahedron-involutions.md`)

Standalone Mathlib-only formalization of the cleared-denominator parameter equation, degenerate
and linear-elimination lemmas, and second-prime parameter checks from
`docs/research/proximity-gap/septic-tetrahedron-involutions.md`:

1. **`septic_fiber_cleared_equation`:** over any commutative ring `R`, proves
   `hi * (lam - xi) * (lam + xj) - hj * (lam - xj) * (lam + xi) =
   (hi - hj) * (lam^2 - xi * xj) + (hi + hj) * (xj - xi) * lam`.
2. **`septic_equal_h_forces_zero`:** over any integral domain `R` with `(2 : R) ≠ 0`, if
   `hi = hj`, `hi ≠ 0`, `xi ≠ xj`, and the cleared equation vanishes, then `lam = 0`.
3. **`septic_two_quadratics_elim`:** over any commutative ring `R`, if
   `lam^2 + Bij * lam - xi * xj = 0` and `lam^2 + Bik * lam - xi * xk = 0`, then
   `(Bij - Bik) * lam = xi * (xj - xk)`. Over an integral domain, if `Bij = Bik`, `xi ≠ 0`, and
   `xj ≠ xk`, no common root `lam` exists.
4. **`septic_tetrahedron_params`:** verifies `p % 64 = 1` (hence `32 ∣ p - 1`) for the second
   named prime `p = 730750818665451459101842416358141509841924915201` (primality NOT proved here),
   and checks the quoted orbit sum `8190 + 80220 + 128352 = 216762`.

This file does NOT formalize the dihedral-equivariance reduction to `F(y) / F(-y)`, the orbit
enumeration (`8190, 80220, 128352` with `0` recovered maps), the control checks on
`mu_42(F_337)` and `F_97`, or `scripts/probes/probe_septic_tetrahedron_symmetry.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SepticTetrahedronInvolutions

/-! ### 1. Cleared equation for `T_lam(x_i) = T_lam(x_j)` -/

theorem septic_fiber_cleared_equation {R : Type*} [CommRing R] (hi hj xi xj lam : R) :
    hi * (lam - xi) * (lam + xj) - hj * (lam - xj) * (lam + xi) =
      (hi - hj) * (lam ^ 2 - xi * xj) + (hi + hj) * (xj - xi) * lam := by
  ring

/-! ### 2. Degenerate `h_i = h_j` case forces `lam = 0` -/

theorem septic_equal_h_forces_zero {R : Type*} [CommRing R] [IsDomain R]
    (hi hj xi xj lam : R) (h2 : (2 : R) ≠ 0) (heq : hi = hj) (hhi : hi ≠ 0)
    (hx : xi ≠ xj) (hzero : hi * (lam - xi) * (lam + xj) - hj * (lam - xj) * (lam + xi) = 0) :
    lam = 0 := by
  have h1 := septic_fiber_cleared_equation hi hj xi xj lam
  rw [h1, heq, sub_self, zero_mul, zero_add] at hzero
  have hprod : ((2 * hj) * (xj - xi)) * lam = 0 := by
    linear_combination hzero
  have hhj : hj ≠ 0 := heq ▸ hhi
  have hne : (2 * hj) * (xj - xi) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 hhj) (sub_ne_zero.mpr hx.symm)
  exact (mul_eq_zero.mp hprod).resolve_left hne

/-! ### 3. Linear elimination from two quadratics -/

theorem septic_two_quadratics_elim {R : Type*} [CommRing R] (Bij Bik xi xj xk lam : R)
    (hq1 : lam ^ 2 + Bij * lam - xi * xj = 0)
    (hq2 : lam ^ 2 + Bik * lam - xi * xk = 0) :
    (Bij - Bik) * lam = xi * (xj - xk) := by
  linear_combination hq1 - hq2

theorem septic_equal_B_no_common_root {R : Type*} [CommRing R] [IsDomain R]
    (Bij Bik xi xj xk lam : R) (hB : Bij = Bik) (hxi : xi ≠ 0) (hx : xj ≠ xk)
    (hq1 : lam ^ 2 + Bij * lam - xi * xj = 0)
    (hq2 : lam ^ 2 + Bik * lam - xi * xk = 0) : False := by
  have h := septic_two_quadratics_elim Bij Bik xi xj xk lam hq1 hq2
  rw [hB, sub_self, zero_mul] at h
  exact mul_ne_zero hxi (sub_ne_zero.mpr hx) h.symm

/-! ### 4. Second-prime divisibility and quoted orbit count -/

theorem septic_tetrahedron_params :
    let p2 : ℕ := 730750818665451459101842416358141509841924915201
    p2 % 64 = 1 ∧ 32 ∣ p2 - 1 ∧ 8190 + 80220 + 128352 = 216762 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SepticTetrahedronInvolutions
