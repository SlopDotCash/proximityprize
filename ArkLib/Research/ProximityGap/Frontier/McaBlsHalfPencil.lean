/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Conditional scalar pencils at BLS half rate (`mca-bls-half-pencil.md`)

Standalone Mathlib-only formalization of the Turan / Cauchy-Schwarz nine-clique inequalities,
excess-hit incomplete-pair bound, and quoted table checks from
`docs/research/proximity-gap/mca-bls-half-pencil.md`:

1. **`turan_nine_clique_and_random_indep`:** for `M E : ℕ` with `220 ≤ M` and
   `2000 * E < 121 * M * (M - 1)`, proves:
   - `875 * M ^ 2 < 879 * M * (M - 1)` (exceeds the Turan threshold `7/8` for `K_9`),
   - `8 * (M + 2 * E) < M ^ 2` (so the Cauchy-Schwarz independent-set mean `M^2 / (M + 2*E) > 8`,
     forcing an independent set of size at least `9`).
2. **`incomplete_pair_density_bound`:** for `R Λ q Δ M : ℕ` with `Δ ≤ R`, `R - Δ ≤ M`,
   `2000 * Λ < 121 * R * (R - 1)`, `121 * R ≤ 1000 * q`, and `Δ * q ≤ Λ`, proves:
   `2000 * (Λ - Δ * q) < 121 * M * (M - 1)`.
3. **`direction_degree_zero_of_slack`:** for `R Λ w : ℕ` with `2 ≤ R` and `Λ < Nat.choose R 2`,
   proves `w * Nat.choose R 2 ≤ Λ → w = 0`.
4. **`bls_half_pencil_quoted_rows`:** checks the 4 quoted `(err, t0, g, g')` rows
   `(520093652, 553648173, 56921728, 56916521)`,
   `(520093644, 553648181, 56921727, 56916519)`,
   `(520091409, 553650416, 56921205, 56915996)`,
   `(520091386, 553650438, 56921200, 56915991)`
   (note: first three rows satisfy `err + t0 = 2^30 + 1`, fourth row satisfies `err + t0 = 2^30`
   at `22` errors below `520091409 - 1`), strict monotonicity, `g' < g`, slack bounds
   `2 * 45742 / 1000000 < 121 / 1000`, `1 - 118 / 1000 = 882 / 1000`, and the 4 quoted
   `(anchors, common_neighbors_exp)` pairs `(128, 102), (256, 79), (384, 55), (500, 33)`.

This file does NOT formalize the BLS modulus `q`, the scalar-pencil `u = β = γ = 0` exclusion,
the center kernel dimension `k + 3`, the column frequency variance bound, the convexity lower bound
`M * (0.879 * (M - 1) / M)^a - C(a, 2)`, or `scripts/probes/probe_mca_bls_half_pencil.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaBlsHalfPencil

/-! ### 1. Turan nine-clique and Cauchy-Schwarz independent-set bounds -/

theorem turan_nine_clique_and_random_indep (M E : ℕ)
    (hM : 220 ≤ M) (hE : 2000 * E < 121 * M * (M - 1)) :
    875 * M ^ 2 < 879 * M * (M - 1) ∧
    8 * (M + 2 * E) < M ^ 2 := by
  constructor
  · have hM1 : M - 1 + 1 = M := by omega
    zify [show 1 ≤ M by omega]
    nlinarith
  · zify [show 1 ≤ M by omega] at hE ⊢
    nlinarith

/-! ### 2. Incomplete-pair density under excess-hit vertex deletion -/

theorem incomplete_pair_density_bound (R Λ q Δ M : ℕ)
    (hΔR : Δ ≤ R) (hM : R - Δ ≤ M)
    (hΛ : 2000 * Λ < 121 * R * (R - 1))
    (hq : 121 * R ≤ 1000 * q)
    (hΔq : Δ * q ≤ Λ) :
    2000 * (Λ - Δ * q) < 121 * M * (M - 1) := by
  have h1 : (R - Δ) * (R - Δ - 1) ≤ M * (M - 1) :=
    Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)
  have h2 : 121 * ((R - Δ) * (R - Δ - 1)) ≤ 121 * (M * (M - 1)) :=
    Nat.mul_le_mul_left 121 h1
  have hsubΛ : ((Λ - Δ * q : ℕ) : ℤ) = (Λ : ℤ) - (Δ : ℤ) * (q : ℤ) := by
    rw [Int.ofNat_sub hΔq, Nat.cast_mul]
  have hMsub : ((R - Δ : ℕ) : ℤ) = (R : ℤ) - (Δ : ℤ) := Int.ofNat_sub hΔR
  have hΛZ : 2000 * (Λ : ℤ) < 121 * (R : ℤ) * ((R : ℤ) - 1) := by
    by_cases hR0 : R = 0
    · subst hR0; norm_num at hΛ
    · have hR1 : 1 ≤ R := by omega
      have h : (2000 * Λ : ℤ) < (121 * R * (R - 1 : ℕ) : ℤ) := by exact_mod_cast hΛ
      have hr : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := Int.ofNat_sub hR1
      rw [hr] at h
      exact h
  have hqZ : 121 * (R : ℤ) ≤ 1000 * (q : ℤ) := by exact_mod_cast hq
  by_cases hRΔ : R - Δ = 0
  · have hEq : Δ = R := by omega
    have hq_lb : 121 * (R : ℤ) ^ 2 ≤ 1000 * ((Δ : ℤ) * (q : ℤ)) := by
      rw [hEq]; nlinarith
    have hgoalZ : 2000 * ((Λ - Δ * q : ℕ) : ℤ) < 121 * (M : ℤ) * ((M - 1 : ℕ) : ℤ) := by
      rw [hsubΛ]
      have : (0 : ℤ) ≤ 121 * (M : ℤ) * ((M - 1 : ℕ) : ℤ) := by positivity
      nlinarith
    exact_mod_cast hgoalZ
  · have hRM1 : 1 ≤ R - Δ := by omega
    have hM1 : 1 ≤ M := by omega
    have h2Z : 121 * (((R : ℤ) - (Δ : ℤ)) * ((R : ℤ) - (Δ : ℤ) - 1)) ≤
        121 * ((M : ℤ) * ((M : ℤ) - 1)) := by
      have h : (121 * ((R - Δ : ℕ) * (R - Δ - 1 : ℕ)) : ℤ) ≤ (121 * (M * (M - 1 : ℕ)) : ℤ) := by
        exact_mod_cast h2
      have ha : ((R - Δ - 1 : ℕ) : ℤ) = (R : ℤ) - (Δ : ℤ) - 1 := by omega
      have hb : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Int.ofNat_sub hM1
      rw [hMsub, ha, hb] at h
      exact h
    have hdrop : (R : ℤ) * ((R : ℤ) - 1) - ((R : ℤ) - (Δ : ℤ)) * ((R : ℤ) - (Δ : ℤ) - 1) ≤
        2 * (R : ℤ) * (Δ : ℤ) := by nlinarith
    have hb : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Int.ofNat_sub hM1
    have hgoalZ : 2000 * ((Λ - Δ * q : ℕ) : ℤ) < 121 * (M : ℤ) * ((M - 1 : ℕ) : ℤ) := by
      rw [hsubΛ, hb]
      nlinarith
    exact_mod_cast hgoalZ

/-! ### 3. Zero direction degree from `Λ < C(R, 2)` -/

theorem direction_degree_zero_of_slack (R Λ w : ℕ) (hR : 2 ≤ R)
    (hΛ : Λ < Nat.choose R 2) (hw : w * Nat.choose R 2 ≤ Λ) : w = 0 := by
  have hpos : 0 < Nat.choose R 2 := Nat.choose_pos hR
  by_contra hne
  have : 1 * Nat.choose R 2 ≤ w * Nat.choose R 2 := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### 4. Quoted BLS half-rate table and anchor rows -/

theorem bls_half_pencil_quoted_rows :
    let n : ℕ := 2 ^ 30
    520093652 + 553648173 = n + 1 ∧
    520093644 + 553648181 = n + 1 ∧
    520091409 + 553650416 = n + 1 ∧
    520091386 + 553650438 = n ∧
    520091409 - 22 = 520091387 ∧
    56916521 < 56921728 ∧ 56916519 < 56921727 ∧
    56915996 < 56921205 ∧ 56915991 < 56921200 ∧
    56921200 < 56921205 ∧ 56921205 < 56921727 ∧ 56921727 < 56921728 ∧
    (2 * (45742 : ℚ) / 1000000 < 121 / 1000) ∧
    ((1 : ℚ) - 118 / 1000 = 882 / 1000) ∧
    (128 < 256 ∧ 256 < 384 ∧ 384 < 500) ∧
    (33 < 55 ∧ 55 < 79 ∧ 79 < 102) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaBlsHalfPencil
