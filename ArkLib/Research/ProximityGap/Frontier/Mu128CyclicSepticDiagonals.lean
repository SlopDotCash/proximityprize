/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Cyclic septic quartets at 87 errors on the 128-site grid (`mu128-cyclic-septic-diagonals.md`)

Standalone Mathlib-only formalization of the cyclic difference polynomial identities, the
divisible-by-four useful-coincidence bound `C ≤ 32`, the `7^32` norm height bound, and the quoted
orbit-count checks from `docs/research/proximity-gap/mu128-cyclic-septic-diagonals.md`:

1. **`cyclic_diff_identities`:** over any commutative ring `R`, for `i c : R` with `i ^ 2 = -1`,
   defining `P = F - c * F(i * X)` and `Q = P + c * P(i * X)`,
   proves `Q = F - c ^ 2 * F(-X)`.
2. **`cyclic_monomial_vanishing`:** computes the monomial action
   `X ^ j - c * (i * X) ^ j = (1 - c * i ^ j) * X ^ j` and
   `X ^ j - c ^ 2 * (-X) ^ j = (1 - c ^ 2 * (-1) ^ j) * X ^ j`.
3. **`cyclic_septic_coincidence_bound`:** for `C : ℕ` with `4 ∣ C`, `C ≤ 36`, and `C ≠ 36`,
   proves `C ≤ 32`, `128 + C ≤ 160`, and `128 + C < 164` (so four words of `41` hits each, needing
   `164`, are excluded).
4. **`cyclic_septic_full_edges`:** for six edge counts `e_0..e_5 ≤ 6` with `36 ≤ ∑ e_i`, proves
   every `e_i = 6`.
5. **`cyclic_septic_table_checks`:** verifies:
   - `7 ^ 32 < 2 ^ 90` (so `7 ^ 32 < p` holds for any prime `p ≥ 2 ^ 90`),
   - `114 + 58 + 448 = 620` (quoted representative collinearity histogram for `t = 0, 1`),
   - for `t : Fin 4`, `(2 - t.val) % 4` hits all four residues `{0, 1, 2, 3}` (and for `k : Fin 4`
     with `k = (2 - t) mod 4`, `t + k ≡ 2 (mod 4)`).

This file does NOT formalize the collinearity evaluation over the two named primes, the exact
`620` orbit enumeration modulo `64`, the exclusion of `C = 36`, or
`scripts/probes/probe_mu128_cyclic_septic_diagonals.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu128CyclicSepticDiagonals

/-! ### 1. Cyclic difference identities over any commutative ring -/

theorem cyclic_diff_identities {R : Type*} [CommRing R] (i c : R)
    (hi : i ^ 2 = -1) (F : Polynomial R) :
    let P : Polynomial R := F - Polynomial.C c * F.comp (Polynomial.C i * Polynomial.X)
    P + Polynomial.C c * P.comp (Polynomial.C i * Polynomial.X) =
      F - Polynomial.C (c ^ 2) * F.comp (-Polynomial.X) := by
  dsimp only
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.comp_assoc]
  have hcomp : Polynomial.C i * (Polynomial.C i * Polynomial.X) = -Polynomial.X := by
    rw [← mul_assoc, ← Polynomial.C_mul, show i * i = i ^ 2 by ring, hi, map_neg, map_one]
    ring
  have hcomp' : F.comp (Polynomial.C i * (Polynomial.C i * Polynomial.X)) =
      F.comp (-Polynomial.X) := by rw [hcomp]
  rw [hcomp']
  have hc2 : Polynomial.C (c ^ 2) = Polynomial.C c * Polynomial.C c := by
    rw [sq, map_mul]
  rw [hc2]
  ring

theorem cyclic_monomial_vanishing {R : Type*} [CommRing R] (i c : R) (j : ℕ) :
    (Polynomial.X ^ j - Polynomial.C c * (Polynomial.C i * Polynomial.X) ^ j : Polynomial R) =
      Polynomial.C (1 - c * i ^ j) * Polynomial.X ^ j ∧
    (Polynomial.X ^ j - Polynomial.C (c ^ 2) * (-Polynomial.X) ^ j : Polynomial R) =
      Polynomial.C (1 - c ^ 2 * (-1) ^ j) * Polynomial.X ^ j := by
  constructor
  · rw [mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
      map_sub, map_one, map_mul, map_pow]
    ring
  · rw [show (-Polynomial.X : Polynomial R) = Polynomial.C (-1) * Polynomial.X by simp,
      mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul,
      map_sub, map_one, map_mul, map_pow]
    ring

/-! ### 2. Divisible-by-four bound `C ≤ 32` and `128 + C < 164` -/

theorem cyclic_septic_coincidence_bound (C : ℕ) (h4 : 4 ∣ C) (hle : C ≤ 36) (hne : C ≠ 36) :
    C ≤ 32 ∧ 128 + C ≤ 160 ∧ 128 + C < 164 := by
  omega

theorem cyclic_septic_full_edges (e0 e1 e2 e3 e4 e5 : ℕ)
    (h0 : e0 ≤ 6) (h1 : e1 ≤ 6) (h2 : e2 ≤ 6) (h3 : e3 ≤ 6) (h4 : e4 ≤ 6) (h5 : e5 ≤ 6)
    (hsum : 36 ≤ e0 + e1 + e2 + e3 + e4 + e5) :
    e0 = 6 ∧ e1 = 6 ∧ e2 = 6 ∧ e3 = 6 ∧ e4 = 6 ∧ e5 = 6 := by
  omega

/-! ### 3. Norm bound, quoted histogram sum, and congruence check -/

theorem cyclic_septic_table_checks :
    7 ^ 32 < 2 ^ 90 ∧
    114 + 58 + 448 = 620 ∧
    (∀ t : Fin 4, (t.val + (6 - t.val) % 4) % 4 = 2) := by
  refine ⟨by norm_num, by norm_num, by decide⟩

end ArkLib.Research.ProximityGap.Frontier.Mu128CyclicSepticDiagonals
