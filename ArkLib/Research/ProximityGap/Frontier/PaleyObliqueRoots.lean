/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Cancellation for comparisons between different square-root charts (`paley-oblique-roots.md`)

Standalone Mathlib-only formalization of the cross-chart polynomial identity, the three mixed/
infinite chart normal forms for `T_{CD} = F_D^{-1} ∘ F_C`, and the chart-count and Walsh
exponent inequalities from `docs/research/proximity-gap/paley-oblique-roots.md`:

1. **`chart_graph_identity`:** over any field `K`, for `X Y ti tj th tl : K` with `X ≠ tj` and
   `Y ≠ tl`, proves
   `(X - ti) / (X - tj) = (Y - th) / (Y - tl) ↔ (X - ti) * (Y - tl) - (X - tj) * (Y - th) = 0`.
2. **`chart_normal_forms`:** over any field `K`:
   - both denominators infinite: `X - ti = Y - th ↔ Y = X + (th - ti)`,
   - only `l = ∞` (`X ≠ tj`): `(X - ti) / (X - tj) = Y - th ↔ Y = th + 1 + (tj - ti) / (X - tj)`,
   - only `j = ∞` (`Y ≠ tl`, `X ≠ ti + 1`):
     `X - ti = (Y - th) / (Y - tl) ↔ Y = tl + (tl - th) / (X - ti - 1)`.
3. **`chart_pair_count_bound`:** for `k : ℕ`, setting `d = k * (k + 1) / 2` and
   `s = 2 * d * (d - 1)`, proves `s ≤ k ^ 2 * (k + 1) ^ 2` (and in fact `2 * s ≤ (k*(k+1))^2`).
4. **`oblique_walsh_exponent_checks`:** for `β : ℝ` with `0 < β`, proves:
   - `β / 64 - β / 8 = -7 * β / 64`,
   - `-7 * β / 64 < -β / 10`,
   - `β / 32 < β / 8`.

This file does NOT formalize the irreducibility and nonassociate check over the algebraic closure,
the genus-five curve Hasse-Weil bound, Markov's inequality, or the Parseval/Walsh decoder bound.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyObliqueRoots

/-! ### 1. Bilinear graph equation for two finite charts -/

theorem chart_graph_identity {K : Type*} [Field K] (X Y ti tj th tl : K)
    (hX : X ≠ tj) (hY : Y ≠ tl) :
    (X - ti) / (X - tj) = (Y - th) / (Y - tl) ↔
      (X - ti) * (Y - tl) - (X - tj) * (Y - th) = 0 := by
  have h1 : X - tj ≠ 0 := sub_ne_zero.mpr hX
  have h2 : Y - tl ≠ 0 := sub_ne_zero.mpr hY
  rw [div_eq_div_iff h1 h2, sub_eq_zero, mul_comm (Y - th) (X - tj)]

/-! ### 2. Normal forms when one or both chart denominators are infinite -/

theorem chart_normal_forms {K : Type*} [Field K] (X Y ti tj th tl : K) :
    (X - ti = Y - th ↔ Y = X + (th - ti)) ∧
    (X ≠ tj →
      ((X - ti) / (X - tj) = Y - th ↔ Y = th + 1 + (tj - ti) / (X - tj))) ∧
    (Y ≠ tl → X ≠ ti + 1 →
      (X - ti = (Y - th) / (Y - tl) ↔ Y = tl + (tl - th) / (X - ti - 1))) := by
  refine ⟨⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩, ?_, ?_⟩
  · intro hX
    have h1 : X - tj ≠ 0 := sub_ne_zero.mpr hX
    have hrew : (X - ti) / (X - tj) = 1 + (tj - ti) / (X - tj) := by
      field_simp [h1]; ring
    rw [hrew]
    exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  · intro hY hX
    have h1 : Y - tl ≠ 0 := sub_ne_zero.mpr hY
    have h2 : X - ti - 1 ≠ 0 := fun hz => hX (by linear_combination hz)
    constructor
    · intro h
      have hmul : (X - ti) * (Y - tl) = Y - th := by
        have := congrArg (· * (Y - tl)) h
        simpa only [div_mul_cancel₀ _ h1] using this
      have hlin : (X - ti - 1) * (Y - tl) = tl - th := by linear_combination hmul
      have hyt : Y - tl = (tl - th) / (X - ti - 1) := by
        rw [eq_div_iff h2]; linear_combination hlin
      linear_combination hyt
    · intro h
      rw [eq_div_iff h1, h]
      field_simp [h2]
      ring

/-! ### 3. Chart pair count bound -/

theorem chart_pair_count_bound (k : ℕ) :
    let d : ℕ := k * (k + 1) / 2
    let s : ℕ := 2 * d * (d - 1)
    2 * s ≤ (k * (k + 1)) ^ 2 := by
  dsimp only
  set d : ℕ := k * (k + 1) / 2
  have h2d : 2 * d ≤ k * (k + 1) := Nat.mul_div_le _ _
  have h1 : 2 * (2 * d * (d - 1)) = (2 * d) * (2 * (d - 1)) := by ring
  have h2 : 2 * (d - 1) ≤ 2 * d := by omega
  calc 2 * (2 * d * (d - 1)) = (2 * d) * (2 * (d - 1)) := h1
    _ ≤ (2 * d) * (2 * d) := Nat.mul_le_mul_left _ h2
    _ ≤ (k * (k + 1)) * (k * (k + 1)) := Nat.mul_le_mul h2d h2d
    _ = (k * (k + 1)) ^ 2 := by ring

/-! ### 4. Walsh decoder exponent inequalities -/

theorem oblique_walsh_exponent_checks (β : ℝ) (hβ : 0 < β) :
    β / 64 - β / 8 = -7 * β / 64 ∧
    -7 * β / 64 < -β / 10 ∧
    β / 32 < β / 8 := by
  refine ⟨by ring, by linarith, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyObliqueRoots
