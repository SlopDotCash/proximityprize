/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Exact sign cost of the 131-root pole transfer (`mca-quarter-slots.md`)

Standalone Mathlib-only verification of the Fourier-inversion upper bounds, sharpness margin,
chord bound on `[0, pi / 4]`, and parameter checks from
`docs/research/proximity-gap/mca-quarter-slots.md`:

1. **`quarter_slots_quoted_bounds`:** using the quoted constants
   `tau = 592024764603655293827104550654328832`, `S = 207736`,
   `C = 174224081937298547096149948462764817541384`,
   `E = 46485208623413763453662333682629630`, and `m = 2^22`, verifies:
   - `(C + 2 * E) / 512 = 340281591616632410007181358959828482032` and is `< 2^128`,
   - `m / 21 = 199728`, and
     `(C + 2 * E - (S - m / 21) * tau) / 512 = 331021954282753363927166801847250620144`
     (strictly below `2^128`),
   - `C + tau - 512 * (2^128 + 256) = 102098542657458195976562250147473672` (strictly positive),
   - `2 * 103868 = S`, `103777 + 91 = 103868`, `m - 20 * (S + 1) = 39564`.
2. **`cos_chord_bound`:** for every `r : ℝ` with `0 ≤ r ≤ 128`, proves
   `Real.cos (Real.pi * r / 256) ≤ 1 - r^2 / 128^2` via `1 - cos(2u) = 2 sin(u)^2` and
   concavity of `Real.sin` on `[0, Real.pi / 4]` (`strictConcaveOn_sin_Icc.concaveOn`).
3. **`slot_budget_mono`:** for `s0 ≤ s1`,
   `C - (S - s0) * tau + 2 * E ≤ C - (S - s1) * tau + 2 * E`.

This file does NOT formalize the quarter-tree DP producing `C` (quoted literal), the Fourier
transform sum producing `E` (quoted literal), the Eisenstein irreducibility of `X^128 + 1`, the
`1,540` target profiles, or `scripts/probes/probe_mca_quarter_slots.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaQuarterSlots

/-! ### 1. Quoted Fourier-inversion and sharpness arithmetic -/

theorem quarter_slots_quoted_bounds :
    let tau : ℕ := 592024764603655293827104550654328832
    let S : ℕ := 207736
    let C : ℕ := 174224081937298547096149948462764817541384
    let E : ℕ := 46485208623413763453662333682629630
    let m : ℕ := 2 ^ 22
    (C + 2 * E) / 512 = 340281591616632410007181358959828482032 ∧
    340281591616632410007181358959828482032 < 2 ^ 128 ∧
    m / 21 = 199728 ∧
    (C + 2 * E - (S - m / 21) * tau) / 512 = 331021954282753363927166801847250620144 ∧
    331021954282753363927166801847250620144 < 2 ^ 128 ∧
    C + tau - 512 * (2 ^ 128 + 256) = 102098542657458195976562250147473672 ∧
    2 * 103868 = S ∧
    103777 + 91 = 103868 ∧
    m - 20 * (S + 1) = 39564 := by
  norm_num

/-! ### 2. Exact chord upper bound `cos (pi * r / 256) ≤ 1 - r^2 / 128^2` on `0 ≤ r ≤ 128` -/

theorem cos_chord_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 128) :
    Real.cos (Real.pi * r / 256) ≤ 1 - r ^ 2 / 128 ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set u : ℝ := Real.pi * r / 512
  set t : ℝ := r / 128
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (Set.left_mem_Icc.mpr hpi.le)
    (show Real.pi / 4 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    ht1 ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at hconc
  have harg : t * (Real.pi / 4) = u := by dsimp only [t, u]; ring
  rw [harg] at hconc
  have hsin : Real.sqrt 2 * r / 256 ≤ Real.sin u := by
    have : t * (Real.sqrt 2 / 2) = Real.sqrt 2 * r / 256 := by dsimp only [t]; ring
    linarith
  have hnonneg : 0 ≤ Real.sqrt 2 * r / 256 := by positivity
  have hsq : (Real.sqrt 2 * r / 256) ^ 2 ≤ Real.sin u ^ 2 := by nlinarith
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hbound : r ^ 2 / 128 ^ 2 ≤ 2 * Real.sin u ^ 2 := by
    have heq2 : 2 * (Real.sqrt 2 * r / 256) ^ 2 = r ^ 2 / 128 ^ 2 := by
      have : (Real.sqrt 2 * r / 256) ^ 2 = (Real.sqrt 2) ^ 2 * r ^ 2 / 256 ^ 2 := by ring
      rw [this, hsqrt]
      ring
    linarith
  have hcos : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    have h1 := Real.cos_two_mul' u
    have h2 := Real.sin_sq_add_cos_sq u
    linarith
  have heq : Real.pi * r / 256 = 2 * u := by dsimp only [u]; ring
  rw [heq, hcos]
  linarith

/-! ### 3. Monotonicity in slot count -/

theorem slot_budget_mono (C tau E S s0 s1 : ℕ) (h01 : s0 ≤ s1) :
    C - (S - s0) * tau + 2 * E ≤ C - (S - s1) * tau + 2 * E := by
  have hle : (S - s1) * tau ≤ (S - s0) * tau := Nat.mul_le_mul_right tau (Nat.sub_le_sub_left h01 S)
  omega

end ArkLib.Research.ProximityGap.Frontier.McaQuarterSlots
