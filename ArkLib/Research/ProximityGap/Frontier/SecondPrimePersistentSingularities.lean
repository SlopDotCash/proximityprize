/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Persistent singularities of a cubic carrying many polynomial sections
(`second-prime-persistent-singularities.md`)

Standalone Mathlib-only formalization of the Sylvester degree identities, the generic gcd defect
inequality (1), the local charge and received-point surplus inequalities, and the exact
`n = 2 ^ 30` production certificate arithmetic from
`docs/research/proximity-gap/second-prime-persistent-singularities.md`:

1. **`sylvester_degree_identities`:** for `m W d : ℕ` with `3 ≤ m` and `3 * d ≤ W`, verifies
   for `b = 3`:
   - `(b - 1) * m + b * (m - 1) - b * (b - 1) = 5 * m - 9`,
   - `2 * b * m - b * (b - 1) - 3 = 6 * m - 9`,
   - `2 * (6 * W - 9 * d - 3) - 2 * (W - d) = 10 * W - 16 * d - 6` (when `2 * d ≤ W` and
     `1 ≤ W - d`).
2. **`persistent_gcd_defect_bound`:** for `D J Hp M1 g : ℕ` with `Hp < M1`, `J ≤ D`, and
   `(M1 - Hp) * (2 * J - g) ≤ (2 * D - 2 * J) * Hp`, proves
   `2 * J - ((2 * D - 2 * J) * Hp) / (M1 - Hp) ≤ g`.
3. **`branch_charge_and_infinity_surplus`:** verifies over `ℚ`:
   - for `ℓ : ℕ` and `ν : ℚ` with `1 ≤ ℓ` and `(ℓ * (ℓ - 1) : ℚ) ≤ ν`,
     `((5 : ℚ) * ℓ - 2) / 3 ≤ (ℓ : ℚ) + ν / 3`, and at `ℓ = 0`, `(5 * 0 - 2 : ℚ) / 3 ≤ 0`;
   - for `j e f : ℚ` with `0 ≤ j`, `0 ≤ e`, and `ν = j + f - e`,
     `3 * j + 2 * f - 2 * e - (8 * ν / 3 - 2 * f / 3) = (j + 2 * e) / 3` and `0 ≤ (j + 2 * e) / 3`.
4. **`production_persistent_certificate`:** verifies the quoted integers at `n = 2 ^ 30`,
   `d = 2 ^ 26 - 1`, `t = 379125682`, `M = 2 * n + 1 - 33 = 2147483616`, `m = 10`,
   `M1 = M - (5 * m - 6) = 2147483572`, `Hp = 6 * m - 9 = 51`, `W = 248381592`,
   `μ = 4287`, `s = 715827867`:
   - `10 * 214748361 < M`,
   - `41742638856158859 < 41742639225021161`,
   - `((10 * W - 16 * d - 6) * Hp) / (M1 - Hp) ≤ 33`,
   - `(2 * n + 3 * (15 * W - 24 * d) - 8 * (2 * (W - d) - 33) + 2 * (W - 3 * d)) / 5 ≤ 1137312751`,
   - `3 * s + 2 * (10 - 3) = 2147483615 < M`,
   - `694616142 = n - t` and `694616143 = 694616142 + 1`.

This file does NOT formalize the fractional-linear chart change, the Sylvester resultant rank-loss
proof over local DVRs, the Puiseux/tame branch expansion of `N`, the normalized Hessian bound, or
`scripts/probes/probe_second_prime_persistent_singularities.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SecondPrimePersistentSingularities

/-! ### 1. Sylvester index-sum degree identities for `b = 3` -/

theorem sylvester_degree_identities (m W d : ℕ) (hm : 3 ≤ m) (hW : 3 * d + 1 ≤ W) :
    ((3 - 1) * m + 3 * (m - 1) - 3 * (3 - 1) = 5 * m - 9) ∧
    (2 * 3 * m - 3 * (3 - 1) - 3 = 6 * m - 9) ∧
    (2 * (6 * W - 9 * d - 3) - 2 * (W - d) = 10 * W - 16 * d - 6) := by
  omega

/-! ### 2. Generic gcd defect lower bound -/

theorem persistent_gcd_defect_bound (D J Hp M1 g : ℕ) (hM : Hp < M1)
    (hrank : (M1 - Hp) * (2 * J - g) ≤ (2 * D - 2 * J) * Hp) :
    2 * J - ((2 * D - 2 * J) * Hp) / (M1 - Hp) ≤ g := by
  have hdiv : 2 * J - g ≤ ((2 * D - 2 * J) * Hp) / (M1 - Hp) :=
    Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [Nat.mul_comm] using hrank)
  omega

/-! ### 3. Local received-point surplus and infinity charge comparison -/

theorem branch_charge_and_infinity_surplus (ℓ : ℕ) (ν j e f : ℚ)
    (hj : 0 ≤ j) (he : 0 ≤ e) :
    ((1 ≤ ℓ → ((ℓ : ℚ) * ((ℓ : ℚ) - 1)) ≤ ν →
        ((5 : ℚ) * (ℓ : ℚ) - 2) / 3 ≤ (ℓ : ℚ) + ν / 3) ∧
      ((5 : ℚ) * 0 - 2) / 3 ≤ 0) ∧
    (3 * j + 2 * f - 2 * e - (8 * (j + f - e) / 3 - 2 * f / 3) = (j + 2 * e) / 3 ∧
      0 ≤ (j + 2 * e) / 3) := by
  refine ⟨⟨fun hℓ hν => ?_, by norm_num⟩, ⟨by ring, by linarith⟩⟩
  have hℓq : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
  have hℓ2 : (2 : ℚ) * (ℓ : ℚ) - 2 ≤ (ℓ : ℚ) * ((ℓ : ℚ) - 1) := by
    rcases (by omega : ℓ = 1 ∨ 2 ≤ ℓ) with rfl | h2
    · norm_num
    · have h2q : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast h2
      nlinarith
  linarith

/-! ### 4. Second-prime production instance arithmetic -/

theorem production_persistent_certificate :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 379125682
    let m : ℕ := 10
    let M : ℕ := 2 * n + 1 - 33
    let M1 : ℕ := M - (5 * m - 6)
    let Hp : ℕ := 6 * m - 9
    let W : ℕ := 248381592
    let g : ℕ := 2 * (W - d) - 33
    let H : ℕ := 15 * W - 24 * d
    let s : ℕ := 715827867
    M = 2147483616 ∧
    M1 = 2147483572 ∧
    Hp = 51 ∧
    10 * 214748361 < M ∧
    41742638856158859 < 41742639225021161 ∧
    ((10 * W - 16 * d - 6) * Hp) / (M1 - Hp) ≤ 33 ∧
    (2 * n + 3 * H - 8 * g + 2 * (W - 3 * d)) / 5 ≤ 1137312751 ∧
    3 * s + 2 * (m - 3) = 2147483615 ∧
    2147483615 < M ∧
    n - t = 694616142 ∧
    694616142 + 1 = 694616143 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondPrimePersistentSingularities
