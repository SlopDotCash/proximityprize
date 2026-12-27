/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# An eighth-rate list would force 112 million inequivalent split maps
(`first-eighth-split-neighbors.md`)

Standalone Mathlib-only formalization of the Cauchy-Schwarz degree-square bound, the outer-degree
`r = 2` map count `C(3, 2) * C(5, 2) * 2 = 60`, and the exact `n = 2 ^ 30` table and
affinely-independent neighbor arithmetic from
`docs/research/proximity-gap/first-eighth-split-neighbors.md`:

1. **`degree_sum_sq_cauchy`:** for `m : ℕ` (`1 ≤ m`) and `deg : Fin m → ℕ`, proves
   `(∑ i, deg i) ^ 2 ≤ m * ∑ i, (deg i) ^ 2`.
2. **`outer_degree_two_cap`:** verifies `Nat.choose 3 2 * Nat.choose 5 2 * 2 = 60`,
   `449965880 ≤ 60 * 7499432`, and `60 * 7499431 < 449965880`.
3. **`split_neighbors_table_checks`:** verifies at `n = 2 ^ 30`, `m = n + 1`, `d = 2 ^ 27 - 1`,
   `t = 379625061`, `E = 410960812476257241`:
   - `n - t = 694116763`,
   - `(4 * E + m - 1) / m - m = 457206502`,
   - `86864594 - 86664595 + 1 = 200000`,
   - `276190944 = 4 * 69047736`, `449965880 = 4 * 112491470`, `457134096 = 4 * 114283524`,
   - `13 * 14 = 182`,
   - `(n - d) ^ 12 < 13131286 * (t - d) ^ 12` and `(n - d) ^ 11 < 3616017 * (t - d) ^ 11`.

This file does NOT formalize the deficit Gram spectral bound `‖G‖ ≤ 2L`, the field-descent proof
for `F_h`, the Möbius fiber-counting bound, Jensen's inequality for independent `h`-tuples, or
`scripts/probes/probe_first_eighth_split_neighbors.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FirstEighthSplitNeighbors

/-! ### 1. Cauchy-Schwarz lower bound on `∑ deg(i)^2` -/

theorem degree_sum_sq_cauchy (m : ℕ) (deg : Fin m → ℕ) :
    (∑ i : Fin m, deg i) ^ 2 ≤ m * ∑ i : Fin m, (deg i) ^ 2 := by
  have h : (∑ i : Fin m, (deg i : ℤ)) ^ 2 ≤
      (Finset.univ : Finset (Fin m)).card * ∑ i : Fin m, (deg i : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ i : Fin m, ∑ j : Fin m, ((deg i : ℤ) - (deg j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin m, ∑ j : Fin m, ((deg i : ℤ) - (deg j : ℤ)) ^ 2 =
        2 * ((m : ℤ) * (∑ i : Fin m, (deg i : ℤ) ^ 2) - (∑ i : Fin m, (deg i : ℤ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    simp only [Finset.card_univ, Fintype.card_fin]
    linarith
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-! ### 2. Outer-degree-two map cap per inner map `V` -/

theorem outer_degree_two_cap :
    Nat.choose 3 2 * Nat.choose 5 2 * 2 = 60 ∧
    449965880 ≤ 60 * 7499432 ∧
    60 * 7499431 < 449965880 := by
  norm_num [Nat.choose]

/-! ### 3. Exact production parameters and independent-neighbor thresholds -/

theorem split_neighbors_table_checks :
    let n : ℕ := 2 ^ 30
    let m : ℕ := n + 1
    let d : ℕ := 2 ^ 27 - 1
    let t : ℕ := 379625061
    let E : ℕ := 410960812476257241
    n - t = 694116763 ∧
    (4 * E + m - 1) / m - m = 457206502 ∧
    86864594 - 86664595 + 1 = 200000 ∧
    276190944 = 4 * 69047736 ∧
    449965880 = 4 * 112491470 ∧
    457134096 = 4 * 114283524 ∧
    13 * 14 = 182 ∧
    (n - d) ^ 12 < 13131286 * (t - d) ^ 12 ∧
    (n - d) ^ 11 < 3616017 * (t - d) ^ 11 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.FirstEighthSplitNeighbors
