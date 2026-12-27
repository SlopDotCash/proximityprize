/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Prescribed row sets admit low-multiplicity pair and triple templates
(`paley-matched-templates.md`)

Standalone Mathlib-only formalization of the matching-size threshold, the disjoint-block
exposure probability factor bound, the inductive avoidance probability bound (`>= 1/2`), and the
`3/8` / `5/12` inverse-theorem exponent checks from
`docs/research/proximity-gap/paley-matched-templates.md`:

1. **`matching_threshold_bound`:** for `q edges : ℕ`, if `3 * (q - 1) < edges`, proves that
   greedily picking an edge and deleting at most `3` incident directed edges supports `q`
   vertex-disjoint edges (i.e. `3 * k < edges` for every `k < q`).
2. **`block_exposure_factor_bound`:** for `m i q : ℕ` with `i < 2 * q`, proves:
   - `8 * q ≤ m → 1 / C(m - 2*i - 1, 1) ≤ 2 / m` (pairs, `d = 2`),
   - `12 * q ≤ m → 1 / C(m - 3*i - 1, 2) ≤ 2 * (2 / m) ^ 2` (triples, `d = 3`).
3. **`avoidance_induction_step`:** for `pE sumNb pE_nonnb : ℝ` with `0 ≤ pE ≤ 1 / 4`,
   `sumNb ≤ 1 / 4`, and `pE_nonnb ≤ pE`, proves `1 / 2 ≤ 1 - 2 * sumNb`,
   `pE_nonnb / (1 - 2 * sumNb) ≤ 2 * pE`, and `1 / 2 ≤ 1 - 2 * pE`.
4. **`template_exponent_checks`:** verifies over `ℚ`:
   - `3 * (3 / 8) - 1 = 1 / 8`, `7 - 8 = -1`, `3 * (5 / 12) = 5 / 4`, and `(1 / 16) * 4 = 1 / 4`.

This file does NOT formalize the uniform random partition coupling, the rich-projectivity tail
`∑ r_h^6 ≪ m^7`, the point-line bound `∑ r_h^4 ≪ m^5`, or the full Lovasz/avoidance induction
over event graphs.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyMatchedTemplates

/-! ### 1. Directed-edge matching threshold -/

theorem matching_threshold_bound (q edges : ℕ) (h : 3 * (q - 1) < edges) (k : ℕ) (hk : k < q) :
    3 * k < edges := by
  omega

/-! ### 2. Exposure binomial bounds for `d = 2` and `d = 3` -/

theorem block_exposure_factor_bound (m i q : ℕ) (hi : i < 2 * q) :
    (8 * q ≤ m →
      1 / ((Nat.choose (m - 2 * i - 1) 1 : ℕ) : ℚ) ≤ (2 / (m : ℚ))) ∧
    (12 * q ≤ m →
      1 / ((Nat.choose (m - 3 * i - 1) 2 : ℕ) : ℚ) ≤ 2 * (2 / (m : ℚ)) ^ 2) := by
  constructor
  · intro hm
    rw [Nat.choose_one_right]
    have hlo : m ≤ 2 * (m - 2 * i - 1) := by omega
    have hpos1 : (0 : ℚ) < ((m - 2 * i - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < m - 2 * i - 1)
    have hpos2 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ hpos1 hpos2]
    have : (m : ℚ) ≤ 2 * ((m - 2 * i - 1 : ℕ) : ℚ) := by exact_mod_cast hlo
    linarith
  · intro hm
    set x : ℕ := m - 3 * i - 1
    have hx_lo : m ≤ 2 * x := by omega
    have hchoose_eq : 2 * Nat.choose x 2 = x * (x - 1) := by
      rw [Nat.choose_two_right]
      have hev : Even (x * (x - 1)) := Nat.even_mul_pred_self x
      rcases hev with ⟨t, ht⟩
      omega
    have hmx : m ^ 2 ≤ 8 * Nat.choose x 2 := by
      have h2x1 : m ≤ 2 * (x - 1) := by omega
      have hprod : m * m ≤ (2 * x) * (2 * (x - 1)) := Nat.mul_le_mul hx_lo h2x1
      nlinarith
    have hc_pos : (0 : ℚ) < (Nat.choose x 2 : ℚ) := by
      exact_mod_cast (by
        have : 0 < x * (x - 1) := Nat.mul_pos (by omega) (by omega)
        omega : 0 < Nat.choose x 2)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_pow, show (2 : ℚ) * ((2 : ℚ) ^ 2 / (m : ℚ) ^ 2) = 8 / (m : ℚ) ^ 2 by ring,
      div_le_div_iff₀ hc_pos (sq_pos_of_pos hm_pos)]
    have hcast : (m : ℚ) ^ 2 ≤ 8 * (Nat.choose x 2 : ℚ) := by exact_mod_cast hmx
    linarith

/-! ### 3. Avoidance induction step -/

theorem avoidance_induction_step (pE sumNb pE_nonnb : ℝ)
    (hpE0 : 0 ≤ pE) (hpE : pE ≤ 1 / 4) (hnb : sumNb ≤ 1 / 4) (hcond : pE_nonnb ≤ pE) :
    1 / 2 ≤ 1 - 2 * sumNb ∧
    pE_nonnb / (1 - 2 * sumNb) ≤ 2 * pE ∧
    1 / 2 ≤ 1 - 2 * pE := by
  have hden : 1 / 2 ≤ 1 - 2 * sumNb := by linarith
  have hden_pos : 0 < 1 - 2 * sumNb := by linarith
  refine ⟨hden, ?_, by linarith⟩
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-! ### 4. Exponent checks for pair and triple templates -/

theorem template_exponent_checks :
    (3 : ℚ) * (3 / 8) - 1 = 1 / 8 ∧
    (7 : ℤ) - 8 = -1 ∧
    (3 : ℚ) * (5 / 12) = 5 / 4 ∧
    (1 / (16 : ℚ)) * 4 = 1 / 4 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyMatchedTemplates
