/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Every nonzero paired-ratio shift near the square-root scale (`paley-all-shifts.md`)

Standalone Mathlib-only formalization of the involution parameter map `[1 - t : b - a*t : b^2 -
a^2*t]`, the finite projective subgroup Riemann-Hurwitz classification (`q ≤ 60` for the
three-orbit icosahedral case), and the exponent comparisons from
`docs/research/proximity-gap/paley-all-shifts.md`:

1. **`involution_param_formula`:** over any field `K`, for `a b t : K` with `t ≠ 0` and `a ≠ b`,
   setting `U = 1 - t`, `V = b - a * t`, `W = b ^ 2 - a ^ 2 * t`, proves:
   - `V * a - W = b * (U * a - V)` (so `T(a) = b`),
   - `V * b - W = a * (U * b - V)` (so `T(b) = a`),
   - `V ^ 2 - U * W = t * (a - b) ^ 2` and `V ^ 2 - U * W ≠ 0`.
2. **`rh_three_orbit_icosahedral_bound`:** for `q m1 m2 m3 : ℕ` with `1 ≤ q`,
   `2 ≤ m1`, `m1 ≤ m2`, `m2 ≤ m3`, and
   `(1 - 1 / m1) + (1 - 1 / m2) + (1 - 1 / m3) = 2 - 2 / q` over `ℚ`, proves `m1 = 2` and `m2 ≤ 3`,
   and if `m2 = 3` then `m3 ≤ 5 ∧ q ≤ 60`.
3. **`rh_two_orbit_identity`:** for `q : ℕ`, proves
   `(1 - 1 / (q : ℚ)) + (1 - 1 / (q : ℚ)) = 2 - 2 / (q : ℚ)`.
4. **`all_shifts_exponent_checks`:** verifies:
   - for `0 < θ`, `0 < ζ`, `ζ ≤ θ / 4`: `ζ + θ / 2 ≤ θ`,
   - for `0 < σ`, `θ = σ / 128`: `θ - 3 * σ / 128 = -σ / 64` and `-σ / 64 < 0`.

This file does NOT formalize the projective surface estimate, Bourgain's Proposition 1, the
`SL_2(F_p)` subgroup generation check, or the energy obstruction on a repeated line.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyAllShifts

/-! ### 1. Involution parameterization `[1 - t : b - a*t : b^2 - a^2*t]` -/

theorem involution_param_formula {K : Type*} [Field K] (a b t : K)
    (ht : t ≠ 0) (hab : a ≠ b) :
    let U : K := 1 - t
    let V : K := b - a * t
    let W : K := b ^ 2 - a ^ 2 * t
    V * a - W = b * (U * a - V) ∧
    V * b - W = a * (U * b - V) ∧
    V ^ 2 - U * W = t * (a - b) ^ 2 ∧
    V ^ 2 - U * W ≠ 0 := by
  dsimp only
  have hdet : (b - a * t) ^ 2 - (1 - t) * (b ^ 2 - a ^ 2 * t) = t * (a - b) ^ 2 := by ring
  refine ⟨by ring, by ring, hdet, ?_⟩
  rw [hdet]
  exact mul_ne_zero ht (pow_ne_zero 2 (sub_ne_zero.mpr hab))

/-! ### 2. Riemann-Hurwitz orbit bounds for finite subgroups of `PGL_2` -/

theorem rh_two_orbit_identity (q : ℕ) :
    (1 - 1 / (q : ℚ)) + (1 - 1 / (q : ℚ)) = 2 - 2 / (q : ℚ) := by
  ring

theorem rh_three_orbit_icosahedral_bound (q m1 m2 m3 : ℕ)
    (hq : 1 ≤ q) (hm1 : 2 ≤ m1) (h12 : m1 ≤ m2) (h23 : m2 ≤ m3)
    (hrh : (1 - 1 / (m1 : ℚ)) + (1 - 1 / (m2 : ℚ)) + (1 - 1 / (m3 : ℚ)) = 2 - 2 / (q : ℚ)) :
    m1 = 2 ∧ m2 ≤ 3 ∧ (m2 = 3 → m3 ≤ 5 ∧ q ≤ 60) := by
  have hm1_pos : (0 : ℚ) < (m1 : ℚ) := by exact_mod_cast (by omega : 0 < m1)
  have hm2_pos : (0 : ℚ) < (m2 : ℚ) := by exact_mod_cast (by omega : 0 < m2)
  have hm3_pos : (0 : ℚ) < (m3 : ℚ) := by exact_mod_cast (by omega : 0 < m3)
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hsum : 1 / (m1 : ℚ) + 1 / (m2 : ℚ) + 1 / (m3 : ℚ) = 1 + 2 / (q : ℚ) := by linarith
  have h2m1 : m1 = 2 := by
    by_contra hne
    have h3 : (3 : ℚ) ≤ (m1 : ℚ) := by exact_mod_cast (by omega : 3 ≤ m1)
    have h1 : 1 / (m1 : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    have h2 : 1 / (m2 : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
      (le_trans h3 (by exact_mod_cast h12))
    have h3' : 1 / (m3 : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num)
      (le_trans h3 (by exact_mod_cast le_trans h12 h23))
    have hpos : (0 : ℚ) < 2 / (q : ℚ) := by positivity
    linarith
  subst h2m1
  have hsum2 : 1 / (m2 : ℚ) + 1 / (m3 : ℚ) = 1 / 2 + 2 / (q : ℚ) := by norm_num at hsum; linarith
  have hm2_le3 : m2 ≤ 3 := by
    by_contra hgt
    have h4 : (4 : ℚ) ≤ (m2 : ℚ) := by exact_mod_cast (by omega : 4 ≤ m2)
    have h1 : 1 / (m2 : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have h2 : 1 / (m3 : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
      (le_trans h4 (by exact_mod_cast h23))
    have hpos : (0 : ℚ) < 2 / (q : ℚ) := by positivity
    linarith
  refine ⟨rfl, hm2_le3, ?_⟩
  intro hm2_eq3
  subst hm2_eq3
  have hsum3 : 1 / (m3 : ℚ) = 1 / 6 + 2 / (q : ℚ) := by norm_num at hsum2; linarith
  have hm3_le5 : m3 ≤ 5 := by
    by_contra hgt
    have h6 : (6 : ℚ) ≤ (m3 : ℚ) := by exact_mod_cast (by omega : 6 ≤ m3)
    have h1 : 1 / (m3 : ℚ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h6
    have hpos : (0 : ℚ) < 2 / (q : ℚ) := by positivity
    linarith
  have hm3_ge3 : 3 ≤ m3 := h23
  have hq_le60 : q ≤ 60 := by
    have hq_eq : (q : ℚ) = 12 * (m3 : ℚ) / (6 - (m3 : ℚ)) := by
      have hm3_lt6 : (6 : ℚ) - (m3 : ℚ) ≠ 0 := by
        have : (m3 : ℚ) ≤ 5 := by exact_mod_cast hm3_le5
        linarith
      field_simp at hsum3 ⊢
      linarith
    have hstep : 12 * (m3 : ℚ) ≤ 60 * (6 - (m3 : ℚ)) := by
      have : (m3 : ℚ) ≤ 5 := by exact_mod_cast hm3_le5
      linarith
    have hpos6 : (0 : ℚ) < 6 - (m3 : ℚ) := by
      have : (m3 : ℚ) ≤ 5 := by exact_mod_cast hm3_le5
      linarith
    have hq_rat : (q : ℚ) ≤ 60 := by
      rw [hq_eq, div_le_iff₀ hpos6]
      exact hstep
    exact_mod_cast hq_rat
  exact ⟨hm3_le5, hq_le60⟩

/-! ### 3. List-count and strip exponent checks -/

theorem all_shifts_exponent_checks (θ ζ σ : ℝ)
    (hθ : 0 < θ) (hζ : ζ ≤ θ / 4) (hσ : 0 < σ) :
    ζ + θ / 2 ≤ θ ∧
    (σ / 128) - 3 * σ / 128 = -σ / 64 ∧
    -σ / 64 < 0 := by
  refine ⟨by linarith, by ring, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyAllShifts
