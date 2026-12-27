/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Shortest top-weight terms at weights nine and thirteen (`adjacent-layers.md`)

Standalone Mathlib-only formalization of the layer-pricing weight inequalities, concave-quadratic
square completion, variance lower bound, and quoted parameter checks from
`docs/research/proximity-gap/adjacent-layers.md`:

1. **`beta_nine_fiftieths_layer_bound`:** for `0 ≤ p ≤ 1`, sets
   `beta = min (9 / 50) (min p (1 - p))`, proves `0 ≤ beta`, `beta ≤ p`, `p + beta ≤ 1`, and for
   any `v ≥ 0`, `l`, `sum_b_hi`, `ga : ℚ`, and `b, y : Fin r → ℚ` with
   `ga ≤ v + l + (∑ j, b j) + sum_b_hi + min r (v + ∑ j, y j)`, proves
   `p * ga ≤ v + p * l + p * sum_b_hi + ∑ j : Fin r, (p * (b j + 1) + beta * (y j - 1))`.
2. **`beta_three_lines_and_square_completion`:** proves that for `p, b, y, t, α, h, ku : ℚ` with
   `0 < ku` and `beta = min (9 / 50) (min p (1 - p))`:
   - if `1 ≤ y`, `p * (b + 1) + beta * (y - 1) ≤ p * (b + 1) + (9 / 50) * (y - 1)`,
   - if `y = 0`, `p * (b + 1) + beta * (y - 1)` equals the maximum of the three affine lines
     `p * (b + 1) - 9 / 50`, `p * b`, and `p * (b + 2) - 1`,
   - for every `k_u > 0`,
     `p * t - (h * (p - α) + k_u * (p - α)^2) ≤ α * t + (t - h)^2 / (4 * k_u)`.
3. **`adjacent_layers_variance_lower`:** for `0 < n`, `0 < K`, `0 < r`, and
   `x ≤ d1 + w + n * (C_K + K * r * V)`, proves `((x - d1 - w) / n - C_K) / (K * r) ≤ V`.
4. **`adjacent_layers_params_and_table`:** verifies
   `gamma = 722000000 - (2^29 - 1) + 4 = 185129093`, `gamma < 185645538`, the exact identity
   `2^30 * (u + 1) = 2 * ((u + 1) * (2^29 - 1) + u + 1)` for every `u : ℕ`, positivity of
   `S_x - y * M` from `y * M < S_x`, and on the 15 quoted rows of `adjacent-layers.md`:
   contiguous coverage of `d ∈ [11, 47]` (`q = 2`, 11 rows) and `d ∈ [15, 36]` (`q = 3`, 4 rows),
   strictly ascending `first_x ≤ gamma`, all minimum floors `≥ 5`, and
   `205032573688074279463436194799943680 < 341726320556025446173841759358156800`.

This file does NOT formalize the all-fibre discriminant inequality, the dynamic-program maximization
defining `P_K(u)` and `C_K`, the bounded-interval interpolation kernel, the regular section-charge
ceilings, or `scripts/probes/fourth_order_lists/adjacent_layers.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.AdjacentLayers

/-! ### 1. Layer-weight inequality with `beta = min(9/50, p, 1-p)` -/

theorem beta_nine_fiftieths_layer_bound {r : ℕ} (p v l sum_b_hi ga : ℚ)
    (b y : Fin r → ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv : 0 ≤ v)
    (hga : ga ≤ v + l + (∑ j : Fin r, b j) + sum_b_hi + min (r : ℚ) (v + ∑ j : Fin r, y j)) :
    let beta : ℚ := min (9 / 50) (min p (1 - p))
    0 ≤ beta ∧ beta ≤ p ∧ p + beta ≤ 1 ∧
    p * ga ≤ v + p * l + p * sum_b_hi +
      ∑ j : Fin r, (p * (b j + 1) + beta * (y j - 1)) := by
  dsimp only
  set beta : ℚ := min (9 / 50) (min p (1 - p))
  have hb0 : 0 ≤ beta := le_min (by norm_num) (le_min hp0 (by linarith))
  have hbp : beta ≤ p := (min_le_right _ _).trans (min_le_left _ _)
  have hb1 : beta ≤ 1 - p := (min_le_right _ _).trans (min_le_right _ _)
  have hpb1 : p + beta ≤ 1 := by linarith
  refine ⟨hb0, hbp, hpb1, ?_⟩
  have hmin :
      p * min (r : ℚ) (v + ∑ j : Fin r, y j) ≤
        (p - beta) * (r : ℚ) + beta * (v + ∑ j : Fin r, y j) := by
    have h1 : min (r : ℚ) (v + ∑ j : Fin r, y j) ≤ (r : ℚ) := min_le_left _ _
    have h2 : min (r : ℚ) (v + ∑ j : Fin r, y j) ≤ v + ∑ j : Fin r, y j := min_le_right _ _
    nlinarith
  have hsum :
      ∑ j : Fin r, (p * (b j + 1) + beta * (y j - 1)) =
        p * (∑ j : Fin r, b j) + (p - beta) * (r : ℚ) + beta * (∑ j : Fin r, y j) := by
    have : ∀ j : Fin r, p * (b j + 1) + beta * (y j - 1) = p * b j + beta * y j + (p - beta) := by
      intro j; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  nlinarith

/-! ### 2. Three-line upper envelope and concave-quadratic square completion -/

theorem beta_three_lines_and_square_completion (p b y t α h ku : ℚ) (hku : 0 < ku) :
    let beta : ℚ := min (9 / 50) (min p (1 - p))
    (1 ≤ y → p * (b + 1) + beta * (y - 1) ≤ p * (b + 1) + (9 / 50) * (y - 1)) ∧
    (y = 0 → p * (b + 1) + beta * (y - 1) =
      max (p * (b + 1) - 9 / 50) (max (p * b) (p * (b + 2) - 1))) ∧
    (p * t - (h * (p - α) + ku * (p - α) ^ 2) ≤ α * t + (t - h) ^ 2 / (4 * ku)) := by
  dsimp only
  set beta : ℚ := min (9 / 50) (min p (1 - p))
  refine ⟨fun hy => ?_, fun hy => ?_, ?_⟩
  · have hb : beta ≤ 9 / 50 := min_le_left _ _
    nlinarith
  · subst hy
    simp only [beta, min_def, max_def]
    split_ifs <;> linarith
  · have hpos : 0 < 4 * ku := by linarith
    have hsq : 0 ≤ (2 * ku * (p - α) - (t - h)) ^ 2 := sq_nonneg _
    rw [show α * t + (t - h) ^ 2 / (4 * ku) = (α * t * (4 * ku) + (t - h) ^ 2) / (4 * ku) by
      field_simp [hpos.ne']]
    rw [le_div_iff₀ hpos]
    nlinarith

/-! ### 3. Variance lower bound -/

theorem adjacent_layers_variance_lower (x d1 w n CK K r V : ℚ)
    (hn : 0 < n) (hK : 0 < K) (hr : 0 < r)
    (hx : x ≤ d1 + w + n * (CK + K * r * V)) :
    ((x - d1 - w) / n - CK) / (K * r) ≤ V := by
  have hKr : 0 < K * r := mul_pos hK hr
  have h1 : (x - d1 - w) / n ≤ CK + K * r * V := (div_le_iff₀ hn).mpr (by linarith)
  exact (div_le_iff₀ hKr).mpr (by linarith)

/-! ### 4. Parameters, identity, and quoted 15-row table checks -/

private def q2Rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (11, 14, 101309944, 5), (15, 16, 107572371, 33), (17, 17, 111003176, 112),
    (18, 18, 112801972, 20), (19, 19, 114659983, 18), (20, 20, 116579136, 11),
    (21, 21, 118559274, 5), (22, 22, 120598841, 11), (23, 23, 122695350, 41),
    (24, 25, 124845736, 43), (26, 47, 129294561, 25) ]

private def q3Rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (15, 20, 145284142, 158), (21, 23, 154504134, 7),
    (24, 27, 159567349, 54), (28, 36, 166858038, 78) ]

private def contiguousRange (lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => lo == hi + 1
  | (a, b, _, _) :: rest => a == lo && a ≤ b && contiguousRange (b + 1) hi rest

theorem adjacent_layers_params_and_table :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722000000
    let gamma : ℕ := A - D + 4
    gamma = 185129093 ∧
    gamma < 185645538 ∧
    (∀ u : ℕ, n * (u + 1) = 2 * ((u + 1) * D + u + 1)) ∧
    (∀ Sx y M : ℕ, y * M < Sx → 0 < Sx - y * M) ∧
    q2Rows.length = 11 ∧ q3Rows.length = 4 ∧
    contiguousRange 11 47 q2Rows = true ∧
    contiguousRange 15 36 q3Rows = true ∧
    q2Rows.all (fun r => r.2.2.1 ≤ gamma && 5 ≤ r.2.2.2) = true ∧
    q3Rows.all (fun r => r.2.2.1 ≤ gamma && 5 ≤ r.2.2.2) = true ∧
    [101309944, 107572371, 111003176, 112801972, 114659983, 116579136,
      118559274, 120598841, 122695350, 124845736, 129294561].Pairwise (· < ·) ∧
    [145284142, 154504134, 159567349, 166858038].Pairwise (· < ·) ∧
    205032573688074279463436194799943680 < 341726320556025446173841759358156800 := by
  refine ⟨by norm_num, by norm_num, fun u => by ring, fun Sx y M h => by omega,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.AdjacentLayers
