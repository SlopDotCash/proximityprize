/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Half-size Paley rectangles at production Fourier peaks (`paley-frequency-rectangles.md`)

Standalone Mathlib-only formalization of the autocorrelation triangle-weight identities, the
sine lower-bound step, and the exact production table arithmetic from
`docs/research/proximity-gap/paley-frequency-rectangles.md`:

1. **`triangle_autocorr_properties`:** defining `D d v = min v (d - v)` and
   `triW d v = (d : ℤ) - 4 * (D d v : ℤ)` for `d` with `4 ∣ d` and `v < d`:
   - `D d (d - v) = D d v` for `0 < v < d`,
   - `-(d : ℤ) ≤ triW d v ∧ triW d v ≤ (d : ℤ)`,
   - for `v < d / 2`, `D d (v + d / 2) = d / 2 - D d v` and
     `triW d (v + d / 2) = -triW d v` (exact sign flip on the complementary half).
2. **`frequency_rectangle_sin_bound`:** for `d : ℕ` with `4 ≤ d` and `n lam : ℝ` with `0 < n`,
   `0 ≤ lam`, proves:
   `n * lam / (2 * Real.pi) ≤ n * lam / (2 * (d : ℝ) * Real.sin (Real.pi / (d : ℝ)))`.
3. **`production_frequency_table_checks`:** verifies all exact parameters and sums at `n = 2^30`:
   - First domain: `k = 439526299`, `l = k`, `Nat.gcd k n = 1`, `d = n`, `h = 0`, `s = -30929`,
     `n * s / 4 = -8302440218624`, `-8302440218624 + (-43505992671568) = -51808432890192`,
     and `82 / 100 * (n * 197063 / 4) < 43505992671568`.
   - Second domain: `k = 388143450`, `l = 925014362`, `l = k + n / 2`, `Nat.gcd k n = 2`,
     `Nat.gcd l n = 2`, `d = n / 2 = 536870912`, `4 ∣ d`, `h = 8388608`,
     `82 / 100 * (n * 146018 / 4) < 32176352715824`, and `145493 + 40 < 146018`.

This file does NOT formalize the DFT evaluation of `Q_h`, the cosine `L^1` extremizer
`2 * csc(pi / d)`, the certified spectra `197063, 146018, 145493`, the quoted raw/centered sums
`-51808432890192, -43505992671568, -32176352715824`, or
`scripts/probes/probe_sponsor_paley_half_rectangles.cpp`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyFrequencyRectangles

/-! ### 1. Triangle autocorrelation weight properties -/

def D (d v : ℕ) : ℕ := min v (d - v)

def triW (d v : ℕ) : ℤ := (d : ℤ) - 4 * (D d v : ℤ)

theorem triangle_autocorr_properties (d v : ℕ) (hd4 : 4 ∣ d) (hv : v < d) :
    (0 < v → D d (d - v) = D d v) ∧
    (-(d : ℤ) ≤ triW d v ∧ triW d v ≤ (d : ℤ)) ∧
    (v < d / 2 → D d (v + d / 2) = d / 2 - D d v ∧ triW d (v + d / 2) = -triW d v) := by
  simp only [D, triW]
  rcases hd4 with ⟨m, rfl⟩
  refine ⟨fun _ => by omega, ⟨?_, ?_⟩, fun hlt => ⟨?_, ?_⟩⟩
  · have : min v (4 * m - v) ≤ 2 * m := by omega
    omega
  · omega
  · have hhalf : 4 * m / 2 = 2 * m := by omega
    rw [hhalf]
    have h1 : min v (4 * m - v) = v := Nat.min_eq_left (by omega)
    have h2 : min (v + 2 * m) (4 * m - (v + 2 * m)) = 2 * m - v := by
      rw [Nat.min_eq_right (by omega)]; omega
    rw [h1, h2]
  · have hhalf : 4 * m / 2 = 2 * m := by omega
    rw [hhalf]
    have h1 : min v (4 * m - v) = v := Nat.min_eq_left (by omega)
    have h2 : min (v + 2 * m) (4 * m - (v + 2 * m)) = 2 * m - v := by
      rw [Nat.min_eq_right (by omega)]; omega
    rw [h1, h2]
    omega

/-! ### 2. Half-interval sine inequality -/

theorem frequency_rectangle_sin_bound (d : ℕ) (hd : 4 ≤ d) (n lam : ℝ)
    (hn : 0 < n) (hlam : 0 ≤ lam) :
    n * lam / (2 * Real.pi) ≤ n * lam / (2 * (d : ℝ) * Real.sin (Real.pi / (d : ℝ))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg_pos : 0 < Real.pi / (d : ℝ) := div_pos hpi hdpos
  have harg_lt : Real.pi / (d : ℝ) < Real.pi := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact div_lt_self hpi hd1
  have hsin_pos : 0 < Real.sin (Real.pi / (d : ℝ)) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hsin_le : Real.sin (Real.pi / (d : ℝ)) ≤ Real.pi / (d : ℝ) :=
    (Real.sin_lt harg_pos).le
  have hden_le : 2 * (d : ℝ) * Real.sin (Real.pi / (d : ℝ)) ≤ 2 * Real.pi := by
    have hmul := mul_le_mul_of_nonneg_left hsin_le (by positivity : 0 ≤ 2 * (d : ℝ))
    have heq : 2 * (d : ℝ) * (Real.pi / (d : ℝ)) = 2 * Real.pi := by field_simp [hdpos.ne']
    linarith
  have hden_pos : 0 < 2 * (d : ℝ) * Real.sin (Real.pi / (d : ℝ)) := by positivity
  exact div_le_div_of_nonneg_left (mul_nonneg hn.le hlam) hden_pos hden_le

/-! ### 3. Production frequency-rectangle table checks -/

theorem production_frequency_table_checks :
    let n : ℕ := 2 ^ 30
    let k1 : ℕ := 439526299
    let k2 : ℕ := 388143450
    let l2 : ℕ := 925014362
    let d2 : ℕ := 536870912
    Nat.gcd k1 n = 1 ∧
    ((n : ℤ) * (-30929) / 4 = -8302440218624) ∧
    (-8302440218624 + (-43505992671568) : ℤ) = -51808432890192 ∧
    (82 / 100 : ℚ) * ((n : ℚ) * 197063 / 4) < 43505992671568 ∧
    l2 = k2 + n / 2 ∧
    Nat.gcd k2 n = 2 ∧
    Nat.gcd l2 n = 2 ∧
    d2 = n / 2 ∧
    4 ∣ d2 ∧
    8388608 < d2 ∧
    (82 / 100 : ℚ) * ((n : ℚ) * 146018 / 4) < 32176352715824 ∧
    145493 + 40 < 146018 := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyFrequencyRectangles
