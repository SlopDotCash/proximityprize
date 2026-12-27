/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A two-locator test and restrictions at the smaller rates (`margin-one-projective.md`)

Standalone Mathlib-only formalization of the private-root and exterior population bounds, the
outer-determinant cap `r ≤ 1 + ⌊2u / (d - 1)⌋ = ⌊e / (d - 1)⌋`, the rate-`1/8` (`r ≤ 4`) and
rate-`1/16` (`r ≤ 9`) caps, and the exact common-symmetry exclusion excess formulas
`(n - 320) / 24` and `(n - 608) / 24` from `docs/research/proximity-gap/margin-one-projective.md`:

1. **`private_and_determinant_r_bound`:** for `d u e r : ℕ` with `2 ≤ d` and `e = d - 1 + 2 * u`:
   - `1 + 2 * u / (d - 1) = e / (d - 1)`,
   - if `2 ≤ r` and `(r - 1) * a ≤ u`, then `a ≤ u / (r - 1)`,
   - if `r ≤ 1 + 2 * u / (d - 1)`, then `r ≤ e / (d - 1)`.
2. **`symmetry_orbit_lower_bound`:** for `d u r ℓ : ℕ` with `2 ≤ r` and `ℓ + (r - 2) ≤ u`, proves
   `((r + 1 : ℤ) * (d - 1) + 2 * u - 2 * r + 2) ≤`
   `(d - 1 : ℤ) + r * (d - 1 + ℓ) + 2 * ((u - ℓ - (r - 2) : ℕ) : ℤ) - 2`.
3. **`rate_eighth_and_sixteenth_caps`:** for `q : ℕ`, setting `n = 48 * q`, `m = 16 * q - 1`
   (so `n = 3 * m + 3`), `u = m + 1 - d`, `e = 2 * m + 1 - d`:
   - rate `1/8` (`48 ∣ n`, `n ≥ 384`, `d = n / 8 - 1`): proves `e / (d - 1) ≤ 4` and at `r = 4`,
     `((r + 1) * (d - 1) + 2 * u - 2 * r + 2 : ℤ) - n = (n - 320) / 24` and `0 < (n - 320) / 24`;
   - rate `1/16` (`48 ∣ n`, `n ≥ 1008`, `d = n / 16 - 1`): proves `e / (d - 1) ≤ 9` and for all
     `7 ≤ r`, `((r + 1) * (d - 1) + 2 * u - 2 * r + 2 : ℤ) - n ≥ (n - 608) / 24` and
     `0 < (n - 608) / 24`.

This file does NOT formalize the two-locator projective test equivalence, the polynomial
cross-determinant argument, or the Möbius orbit classification on the grid.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.MarginOneProjective

/-! ### 1. Private-root and determinant degree caps on `r` -/

theorem private_and_determinant_r_bound (d u e r a : ℕ)
    (hd : 2 ≤ d) (he : e = d - 1 + 2 * u) :
    (1 + 2 * u / (d - 1) = e / (d - 1)) ∧
    (2 ≤ r → (r - 1) * a ≤ u → a ≤ u / (r - 1)) ∧
    (r ≤ 1 + 2 * u / (d - 1) → r ≤ e / (d - 1)) := by
  have h1 : 1 + 2 * u / (d - 1) = e / (d - 1) := by
    rw [he, show d - 1 + 2 * u = 2 * u + (d - 1) by omega,
      Nat.add_div_right _ (by omega : 0 < d - 1)]
    omega
  refine ⟨h1, fun hr ha => Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [mul_comm] using ha),
    fun hr => h1 ▸ hr⟩

/-! ### 2. Orbit-count simplification (coefficient of `ℓ` is `r - 2 ≥ 0`) -/

theorem symmetry_orbit_lower_bound (d u r ℓ : ℕ) (hr : 2 ≤ r)
    (hℓ : ℓ + (r - 2) ≤ u) :
    ((r + 1 : ℤ) * (d - 1) + 2 * u - 2 * r + 2) ≤
      (d - 1 : ℤ) + r * (d - 1 + ℓ) + 2 * ((u - ℓ - (r - 2) : ℕ) : ℤ) - 2 := by
  have hcast : ((u - ℓ - (r - 2) : ℕ) : ℤ) = (u : ℤ) - ℓ - (r - 2) := by omega
  rw [hcast]
  have hr2 : (0 : ℤ) ≤ ((r : ℤ) - 2) * (ℓ : ℤ) :=
    mul_nonneg (by omega) (Nat.cast_nonneg _)
  linarith

/-! ### 3. Rate `1/8` and `1/16` caps and common-symmetry excess -/

theorem rate_eighth_and_sixteenth_caps (q : ℕ) :
    (let n : ℕ := 48 * q
     let m : ℕ := 16 * q - 1
     let d : ℕ := 6 * q - 1
     let u : ℕ := m + 1 - d
     let e : ℕ := 2 * m + 1 - d
     8 ≤ q →
       n = 3 * m + 3 ∧
       e / (d - 1) ≤ 4 ∧
       (5 * ((d : ℤ) - 1) + 2 * u - 8 + 2 - n = ((n : ℤ) - 320) / 24) ∧
       (0 < ((n : ℤ) - 320) / 24)) ∧
    (let n : ℕ := 48 * q
     let m : ℕ := 16 * q - 1
     let d : ℕ := 3 * q - 1
     let u : ℕ := m + 1 - d
     let e : ℕ := 2 * m + 1 - d
     21 ≤ q →
       e / (d - 1) ≤ 9 ∧
       (∀ r : ℕ, 7 ≤ r →
         ((n : ℤ) - 608) / 24 ≤ ((r + 1 : ℤ) * ((d : ℤ) - 1) + 2 * u - 2 * r + 2) - n) ∧
       (0 < ((n : ℤ) - 608) / 24)) := by
  constructor
  · dsimp only
    intro hq
    have heq : 2 * (16 * q - 1) + 1 - (6 * q - 1) = 26 * q := by omega
    have hd1 : 6 * q - 1 - 1 = 6 * q - 2 := by omega
    have hcap : (2 * (16 * q - 1) + 1 - (6 * q - 1)) / (6 * q - 1 - 1) ≤ 4 := by
      rw [heq, hd1]
      have hlt : 26 * q < (6 * q - 2) * 5 := by omega
      have hdiv := Nat.div_lt_of_lt_mul hlt
      omega
    refine ⟨by omega, hcap, ?_, by omega⟩
    have hd_eq : ((6 * q - 1 : ℕ) : ℤ) - 1 = 6 * (q : ℤ) - 2 := by omega
    have hu_eq : ((16 * q - 1 + 1 - (6 * q - 1) : ℕ) : ℤ) = 10 * (q : ℤ) + 1 := by omega
    rw [hd_eq, hu_eq]
    omega
  · dsimp only
    intro hq
    have heq : 2 * (16 * q - 1) + 1 - (3 * q - 1) = 29 * q := by omega
    have hd1 : 3 * q - 1 - 1 = 3 * q - 2 := by omega
    have hcap : (2 * (16 * q - 1) + 1 - (3 * q - 1)) / (3 * q - 1 - 1) ≤ 9 := by
      rw [heq, hd1]
      have hlt : 29 * q < (3 * q - 2) * 10 := by omega
      have hdiv := Nat.div_lt_of_lt_mul hlt
      omega
    refine ⟨hcap, ?_, by omega⟩
    intro r hr
    have hd_eq : ((3 * q - 1 : ℕ) : ℤ) - 1 = 3 * (q : ℤ) - 2 := by omega
    have hu_eq : ((16 * q - 1 + 1 - (3 * q - 1) : ℕ) : ℤ) = 13 * (q : ℤ) + 1 := by omega
    have hbase : (((48 * q : ℕ) : ℤ) - 608) / 24 ≤ 2 * (q : ℤ) - 26 := by omega
    have hr7 : (8 : ℤ) * (3 * (q : ℤ) - 2) - 14 ≤
        ((r : ℤ) + 1) * (3 * (q : ℤ) - 2) - 2 * (r : ℤ) := by
      have hprod : (0 : ℤ) ≤ ((r : ℤ) - 7) * (3 * (q : ℤ) - 4) :=
        mul_nonneg (by omega) (by omega)
      linarith
    have htot : (8 : ℤ) * (3 * (q : ℤ) - 2) + 2 * (13 * (q : ℤ) + 1) - 14 + 2 -
        ((48 * q : ℕ) : ℤ) = 2 * (q : ℤ) - 26 := by omega
    rw [hd_eq, hu_eq]
    linarith

end ArkLib.Research.ProximityGap.Frontier.MarginOneProjective
