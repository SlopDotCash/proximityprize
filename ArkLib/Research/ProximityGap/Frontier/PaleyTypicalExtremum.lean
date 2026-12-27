/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The typical largest Paley rectangle from a random first set (`paley-typical-extremum.md`)

Standalone Mathlib-only formalization of the two-shift sign-population identity, falling-factorial
balance maximization, favorable-append tail bound algebra, and second-moment variance bound from
`docs/research/proximity-gap/paley-typical-extremum.md`:

1. **`two_shift_sign_population`:** over `ℚ`, for `s, t ∈ {-1, 1}` and `p, χbc, χcb : ℚ`, proves
   that summing `(1 + s * χ(x + b)) * (1 + t * χ(x + c)) / 4` over the `p - 2` non-exceptional
   sites (using `∑ χ(x + b) = -χ(b - c)`, `∑ χ(x + c) = -χ(c - b)`, and
   `∑ χ(x + b) * χ(x + c) = -1 - s_0`, here with `∑ χ(x+b)χ(x+c) = -1` over all `p - 2` sites
   since the two excluded terms vanish!) equals `(p - 2 - s * t - s * χbc - t * χcb) / 4`.
2. **`falling_prod_balanced_step`:** for `D a b : ℕ` with `a + 2 ≤ b` and `b ≤ D`, proves that
   moving one unit of count from the larger group `b` to the smaller group `a` strictly increases
   the falling-factorial product:
   `Nat.descFactorial D a * Nat.descFactorial D b <
    Nat.descFactorial D (a + 1) * Nat.descFactorial D (b - 1)`.
3. **`second_moment_chebyshev_bound`:** over `ℝ`, for `μ E2 : ℝ` with `0 < μ` and
   `E2 ≤ (1 + δ) * μ ^ 2`, proves `(E2 + μ - μ ^ 2) / μ ^ 2 ≤ δ + 1 / μ`.
4. **`typical_extremum_exponent_check`:** for `0 < ε < 1` and `0 < c`, verifies:
   - `c ^ 2 < 2 * (1 - ε) ↔ ε < 1 - c ^ 2 / 2`,
   - `2 * (1 - ε) < c ^ 2 ↔ 1 - c ^ 2 / 2 < ε`.

This file does NOT formalize Stirling's formula, the tilted-Bernoulli exponential Markov bound,
the likelihood-ratio transfer asymptotic `R(k) = 1 + o(1)`, the complete character correlation
`∑_x χ(x + b) χ(x + c) = -1`, or the random-domain upper bound (`paley-domain-tails.md`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTypicalExtremum

/-! ### 1. Exact two-shift sign population formula -/

theorem two_shift_sign_population {α : Type*} [DecidableEq α]
    (U : Finset α) (x0 x1 : α) (h0 : x0 ∈ U) (h1 : x1 ∈ U) (hne : x0 ≠ x1)
    (χ0 χ1 : α → ℚ) (s t : ℚ)
    (hχ0_z : χ0 x0 = 0) (hχ1_z : χ1 x1 = 0)
    (hsum0 : ∑ x ∈ U, χ0 x = 0) (hsum1 : ∑ x ∈ U, χ1 x = 0)
    (hprod : ∑ x ∈ U, χ0 x * χ1 x = -1) :
    let S : Finset α := (U.erase x0).erase x1
    ∑ x ∈ S, (1 + s * χ0 x) * (1 + t * χ1 x) / 4 =
      ((U.card : ℚ) - 2 - s * t - s * χ0 x1 - t * χ1 x0) / 4 := by
  dsimp only
  set S : Finset α := (U.erase x0).erase x1
  have h1_mem : x1 ∈ U.erase x0 := Finset.mem_erase.mpr ⟨hne.symm, h1⟩
  have hcard : (S.card : ℚ) = (U.card : ℚ) - 2 := by
    have hc : S.card = U.card - 2 := by
      rw [Finset.card_erase_of_mem h1_mem, Finset.card_erase_of_mem h0]; omega
    have hge : 2 ≤ U.card := by
      have hsub : ({x0, x1} : Finset α) ⊆ U := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h0
        · exact (Finset.mem_singleton.mp hz') ▸ h1
      have hc2 : ({x0, x1} : Finset α).card = 2 := Finset.card_pair hne
      exact hc2 ▸ Finset.card_le_card hsub
    rw [hc, Nat.cast_sub hge]
    norm_num
  have hS0 : ∑ x ∈ S, χ0 x = -χ0 x1 := by
    have ha := Finset.add_sum_erase (U.erase x0) χ0 h1_mem
    have hb := Finset.add_sum_erase U χ0 h0
    linarith
  have hS1 : ∑ x ∈ S, χ1 x = -χ1 x0 := by
    have ha := Finset.add_sum_erase (U.erase x0) χ1 h1_mem
    have hb := Finset.add_sum_erase U χ1 h0
    linarith
  have hSp : ∑ x ∈ S, χ0 x * χ1 x = -1 := by
    have ha := Finset.add_sum_erase (U.erase x0) (fun x => χ0 x * χ1 x) h1_mem
    have hb := Finset.add_sum_erase U (fun x => χ0 x * χ1 x) h0
    rw [hχ0_z, zero_mul, zero_add] at hb
    rw [hχ1_z, mul_zero, zero_add] at ha
    linarith
  rw [← Finset.sum_div]
  have hexp : ∀ x ∈ S, (1 + s * χ0 x) * (1 + t * χ1 x) =
      1 + s * χ0 x + t * χ1 x + (s * t) * (χ0 x * χ1 x) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hS0, hS1, hSp]
  ring

/-! ### 2. Balancing strictly increases falling-factorial products -/

theorem falling_prod_balanced_step (D a b : ℕ) (hab : a + 2 ≤ b) (hbD : b ≤ D) :
    Nat.descFactorial D a * Nat.descFactorial D b <
      Nat.descFactorial D (a + 1) * Nat.descFactorial D (b - 1) := by
  have hb1 : b = (b - 1) + 1 := by omega
  have ha_step : Nat.descFactorial D (a + 1) = (D - a) * Nat.descFactorial D a :=
    Nat.descFactorial_succ D a
  have hb_step : Nat.descFactorial D b = (D - (b - 1)) * Nat.descFactorial D (b - 1) := by
    conv_lhs => rw [hb1]
    exact Nat.descFactorial_succ D (b - 1)
  rw [ha_step, hb_step]
  have hposA : 0 < Nat.descFactorial D a := Nat.descFactorial_pos.mpr (by omega)
  have hposB : 0 < Nat.descFactorial D (b - 1) := Nat.descFactorial_pos.mpr (by omega)
  have hlt : D - (b - 1) < D - a := by omega
  have hprod : 0 < Nat.descFactorial D a * Nat.descFactorial D (b - 1) := Nat.mul_pos hposA hposB
  calc Nat.descFactorial D a * ((D - (b - 1)) * Nat.descFactorial D (b - 1))
      = (D - (b - 1)) * (Nat.descFactorial D a * Nat.descFactorial D (b - 1)) := by ring
    _ < (D - a) * (Nat.descFactorial D a * Nat.descFactorial D (b - 1)) :=
        Nat.mul_lt_mul_of_pos_right hlt hprod
    _ = (D - a) * Nat.descFactorial D a * Nat.descFactorial D (b - 1) := by ring

/-! ### 3. Second-moment variance ratio bound -/

theorem second_moment_chebyshev_bound (μ E2 δ : ℝ) (hμ : 0 < μ)
    (hE2 : E2 ≤ (1 + δ) * μ ^ 2) :
    (E2 + μ - μ ^ 2) / μ ^ 2 ≤ δ + 1 / μ := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  rw [div_le_iff₀ hμ2]
  have hrhs : (δ + 1 / μ) * μ ^ 2 = δ * μ ^ 2 + μ := by field_simp [hμ.ne']
  linarith

/-! ### 4. Extremal constant phase transition -/

theorem typical_extremum_exponent_check (ε c : ℝ) :
    (c ^ 2 < 2 * (1 - ε) ↔ ε < 1 - c ^ 2 / 2) ∧
    (2 * (1 - ε) < c ^ 2 ↔ 1 - c ^ 2 / 2 < ε) := by
  constructor <;> constructor <;> intro h <;> linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyTypicalExtremum
