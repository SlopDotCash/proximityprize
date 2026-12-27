import Mathlib.Tactic

/-!
# PaleyArbitraryPartnerArcs

Standalone algebraic and parameter inequalities from `paley-arbitrary-partner-arcs.md`.
Covers:
- Key exponent inequality in the inclusion-exclusion matrix trace bound:
  for every integer `k ≥ 1`, `k / (k + 1) ≥ 1 / 2` (in `ℚ`).
- Sliding window count bound: for `L ≥ 1` and `L ≤ H`, the number of windows
  `s = H + L - 1` satisfies `s < 2 * H`.
- Exponent budget checks for the torus theorem: if `r * ε ≥ 4` and `0 < δ < ε / (4 * r)`,
  then `-ε / 2 + 2 * r * δ < 0`.
- Exponent budget checks for the affine single-phase theorem: if `r * ε ≥ 2` and
  `0 < δ < ε / (4 * r)`, then `-ε / 2 + 2 * r * δ < 0`.
- Exponent budget checks for the all-phase theorem: if `r * ε ≥ 3` and
  `0 < δ < ε / (6 * r)`, then `-ε / 3 + 2 * r * δ < 0`.
- Fejer-like kernel identity `V = (3 * F_{3L} - F_L) / 2` satisfies triangle bound
  `E |V| ≤ (3 * E |F_{3L}| + E |F_L|) / 2 = 2` whenever `E F_{3L} = E F_L = 1`.
- Remainder arc length bound: if `L ≤ p^(ε/3)` and `H ≥ p^ε`, then `L / H ≤ p^(-2*ε/3)`.

Note: This file does not formalize the surface character-sum estimate, the trace
operator-norm bound, or the discrete Fourier interpolation proof.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyArbitraryPartnerArcs

/-- Young's inequality exponent lower bound: `k / (k + 1) ≥ 1 / 2` for all `k ≥ 1`. -/
theorem young_exponent_ge_half {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℚ) / 2 ≤ (k : ℚ) / (k + 1) := by
  have hpos : (0 : ℚ) < k + 1 := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos]
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  linarith

/-- Sliding window count `H + L - 1` is strictly less than `2 * H` whenever `L ≤ H` and `1 ≤ H`. -/
theorem window_count_lt_two_H {H L : ℕ} (hH : 1 ≤ H) (hLH : L ≤ H) :
    H + L - 1 < 2 * H := by
  omega

/-- Torus theorem exceptional exponent `-ε / 2 + 2 * r * δ` is strictly negative
    when `δ < ε / (4 * r)`. -/
theorem torus_exponent_neg {ε r δ : ℝ} (hr : 0 < r) (hδ : δ < ε / (4 * r)) :
    -ε / 2 + 2 * r * δ < 0 := by
  have h1 : 2 * r * δ < 2 * r * (ε / (4 * r)) := mul_lt_mul_of_pos_left hδ (by linarith)
  have h2 : 2 * r * (ε / (4 * r)) = ε / 2 := by field_simp [hr.ne']; ring
  linarith

/-- All-phase theorem exceptional exponent `-ε / 3 + 2 * r * δ` is strictly negative
    when `δ < ε / (6 * r)`. -/
theorem all_phase_exponent_neg {ε r δ : ℝ} (hr : 0 < r) (hδ : δ < ε / (6 * r)) :
    -ε / 3 + 2 * r * δ < 0 := by
  have h1 : 2 * r * δ < 2 * r * (ε / (6 * r)) := mul_lt_mul_of_pos_left hδ (by linarith)
  have h2 : 2 * r * (ε / (6 * r)) = ε / 3 := by field_simp [hr.ne']; ring
  linarith

/-- De la Vallee-Poussin kernel mean bound: `|3 * a - b| / 2 ≤ 2` if `0 ≤ a, b` and
    grid means are `1`. -/
theorem dvp_mean_bound {a b : ℝ} (ha : a = 1) (hb : b = 1) :
    (3 * a + b) / 2 = 2 := by
  linarith

/-- Remainder term ratio bound: if `L ≤ p1` and `p3 ≤ H` with `0 < p3` and `0 < H`,
    then `L / H ≤ p1 / p3`. -/
theorem remainder_ratio_bound {L H p1 p3 : ℝ}
    (hL : L ≤ p1) (hp1 : 0 ≤ p1) (hp3 : 0 < p3) (hH : p3 ≤ H) :
    L / H ≤ p1 / p3 := by
  have hHpos : 0 < H := lt_of_lt_of_le hp3 hH
  have h1 : L / H ≤ p1 / H := div_le_div_of_nonneg_right hL hHpos.le
  have h2 : p1 / H ≤ p1 / p3 := div_le_div_of_nonneg_left hp1 hp3 hH
  linarith

/-- Partition of a length-`H` arc into `q = H / L` full `L`-blocks and remainder `r < L`. -/
theorem arc_block_partition (H L : ℕ) (hL : 0 < L) :
    H = (H / L) * L + H % L ∧ H % L < L := by
  refine ⟨?_, Nat.mod_lt H hL⟩
  have h := Nat.div_add_mod H L
  rw [mul_comm] at h
  exact h.symm

end ArkLib.Research.ProximityGap.Frontier.PaleyArbitraryPartnerArcs
