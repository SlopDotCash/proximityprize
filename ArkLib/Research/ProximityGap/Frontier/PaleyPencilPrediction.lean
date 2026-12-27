/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The cost of selecting a neighbor in the Paley pencil (`paley-pencil-prediction.md`)

Standalone Mathlib-only formalization of the AM-GM formal-mean elimination step
`q ≤ 2 * m + O(D^2 * 2^k / p)`, the neighbor-vote agreement triangle bound
`|S_a / G_a - S_a| ≤ |1 - G_a|`, the diffuse-vote variance exponent comparison (`N ≥ p^(1/3+ε)`),
and the `t ↦ (u - t) / (u' - t)` bijection identity from
`docs/research/proximity-gap/paley-pencil-prediction.md`:

1. **`formal_mean_amgm_bound`:** for `q m c T s : ℝ` with `0 ≤ q`, `0 ≤ T`, `s ^ 2 = q * T`,
   and `q - m ≤ c * s + T`, proves `q ≤ 2 * m + (c ^ 2 + 2) * T` (polynomial form of AM-GM).
2. **`conditional_vote_error_bound`:** for `S G : ℝ` with `0 ≤ G` and `|S| ≤ G`, proves:
   `|(if G = 0 then 0 else S / G) - S| ≤ |1 - G|`.
3. **`pencil_bijection_involution`:** over any field `K`, for `u u' t : K` with `u ≠ u'`,
   `t ≠ u'`, and `z = (u - t) / (u' - t)`, proves `z ≠ 1` and `t = (u - u' * z) / (1 - z)`
   (showing `t ↦ (u - t) / (u' - t)` is a bijection from `K \ {u'}` onto `K \ {1}`).
4. **`prediction_exponent_check`:** for `ε : ℝ` with `0 < ε`, proves
   `1 - 3 * (1 / 3 + ε) = -3 * ε` and `-3 * ε < 0` (so `p / N^3 ≤ p^(-3*ε)` at `N ≥ p^(1/3 + ε)`).

This file does NOT formalize the Walsh/Parseval expansion, the radial-derivative plane Weil bound,
the paired-product multiplicity/energy bounds, or the random lookup code construction.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPencilPrediction

/-! ### 1. AM-GM elimination of the formal mean `q` -/

theorem formal_mean_amgm_bound (q m c T s : ℝ)
    (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hsq : s ^ 2 = q * T) (hdiff : q - m ≤ c * s + T) :
    q ≤ 2 * m + (c ^ 2 + 2) * T := by
  have hamgm_sq : (2 * c * s) ^ 2 ≤ (q + c ^ 2 * T) ^ 2 := by
    have h1 : (q + c ^ 2 * T) ^ 2 - (2 * c * s) ^ 2 = (q - c ^ 2 * T) ^ 2 := by
      calc (q + c ^ 2 * T) ^ 2 - (2 * c * s) ^ 2
          = (q + c ^ 2 * T) ^ 2 - 4 * c ^ 2 * s ^ 2 := by ring
        _ = (q + c ^ 2 * T) ^ 2 - 4 * c ^ 2 * (q * T) := by rw [hsq]
        _ = (q - c ^ 2 * T) ^ 2 := by ring
    nlinarith [sq_nonneg (q - c ^ 2 * T)]
  have hamgm : 2 * c * s ≤ q + c ^ 2 * T := by
    have hnonneg : 0 ≤ q + c ^ 2 * T := by positivity
    nlinarith [sq_nonneg (q + c ^ 2 * T - 2 * c * s)]
  linarith

/-! ### 2. Conditional neighbor-vote agreement perturbation -/

theorem conditional_vote_error_bound (S G : ℝ) (hG : 0 ≤ G) (hSG : |S| ≤ G) :
    |(if G = 0 then 0 else S / G) - S| ≤ |1 - G| := by
  split_ifs with hz
  · have hS0 : S = 0 := abs_nonpos_iff.mp (hz ▸ hSG)
    simp [hz, hS0]
  · have hpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hz)
    have hrew : S / G - S = (S / G) * (1 - G) := by field_simp [hz]
    rw [hrew, abs_mul]
    have hratio : |S / G| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hSG
    calc |S / G| * |1 - G| ≤ 1 * |1 - G| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      _ = |1 - G| := one_mul _

/-! ### 3. Fractional-linear bijection `t ↦ (u - t) / (u' - t)` -/

theorem pencil_bijection_involution {K : Type*} [Field K] (u u' t : K)
    (huu' : u ≠ u') (ht : t ≠ u') :
    let z : K := (u - t) / (u' - t)
    z ≠ 1 ∧ t = (u - u' * z) / (1 - z) := by
  dsimp only
  have hden : u' - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hne1 : (u - t) / (u' - t) ≠ 1 := by
    intro h1
    have heq : u - t = u' - t := (div_eq_one_iff_eq hden).mp h1
    exact huu' (by linear_combination heq)
  have h1z : 1 - (u - t) / (u' - t) ≠ 0 := sub_ne_zero.mpr hne1.symm
  refine ⟨hne1, ?_⟩
  rw [eq_div_iff h1z]
  field_simp [hden]
  ring

/-! ### 4. Variance decay exponent at `N ≥ p^(1/3 + ε)` -/

theorem prediction_exponent_check (ε : ℝ) (hε : 0 < ε) :
    1 - 3 * (1 / 3 + ε) = -3 * ε ∧ -3 * ε < 0 := by
  exact ⟨by ring, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyPencilPrediction
