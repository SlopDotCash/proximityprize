/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PolarNonlinearComponentCap

/-! # Iterated Veronese polar levels as a nonlinear component cap

`PolarNonlinearComponentCap.polar_logarithmic_component_cap` combines one Veronese polar level
`(s, a)` (valid when the actual total scalar/value degree of the component exceeds `s (s - 1)`)
with the logarithmic price below that degree. This module allows an arbitrary cap below the
threshold, so that several polar levels can be stacked, as in the written Veronese level ladders
of `docs/research/proximity-gap/tangent-polar-windows.md` and
`docs/research/proximity-gap/half-core-weighted-jets.md`.

## What is proved

1. `levelPrice_cap`: if `low` is a `NonlinearComponentCap`, then so is `levelPrice low s a`, which
   prices a component of actual total degree above `z = s (s - 1)` by the Veronese polar price
   `polarExtraPrice s a` (under the arithmetic guards `0 < s`, `a ≤ s`, a positive determinant
   gap and `m (m - 1) ≤ max(A, b)`), components of actual degree at most `z` by `low` at total
   degree `z`, and falls back to `low` when a guard fails. On the vacuous range `W < b d` or
   `m < b` the price is `0`.
2. `chainPrice_cap`: for every list of polar levels, `chainPrice levels` is a
   `NonlinearComponentCap` (the empty list is the logarithmic price).

No new geometry enters: the two inputs are
`PolarNonlinearComponentCap.polar_component_cap_of_totalDegree_gt` and
`LogarithmicComponentCap.logarithmic_component_cap`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimeLevelPrice

open Polynomial
open ArkLib.ProximityGap.Frontier.TwoSurfaceFactorAccounting
open ArkLib.ProximityGap.Frontier.PolarNonlinearComponentCap

/-- The arithmetic guard of a Veronese polar level `(s, a)` at total degree `m`. -/
def levelGuard (s a n d t W m b : ℕ) : Prop :=
  0 < s ∧ s * (s - 1) < m ∧ a ≤ s ∧
    (a + 2).choose 3 * n + (s * (s + 1) * (s + 2) / 3) * d < a * (s + 2).choose 2 * t ∧
    m * (m - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b

instance (s a n d t W m b : ℕ) : Decidable (levelGuard s a n d t W m b) := by
  unfold levelGuard; infer_instance

/-- One Veronese polar level `(s, a)` on top of a lower cap `low`. -/
def levelPrice (low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s a : ℕ) (n d t W m b : ℕ) : ℕ :=
  if W < b * d ∨ m < b then 0
  else if levelGuard s a n d t W m b then
    max (polarExtraPrice s a n d t W m b)
      (if b ≤ s * (s - 1) then low n d t W (s * (s - 1)) b else 0)
  else low n d t W m b

/-- A stack of polar levels, outermost first, over the logarithmic price. -/
def chainPrice : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [] => LogarithmicComponentCap.logDerivPrice
  | (s, a) :: rest => levelPrice (chainPrice rest) s a

/-- A polar level on top of any nonlinear component cap is again a nonlinear component cap. -/
theorem levelPrice_cap {low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hlow : NonlinearComponentCap low)
    (s a : ℕ) : NonlinearComponentCap (levelPrice low s a) := by
  intro K I _ _ _ _ _ dom u₀ u₁ d t W m F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree
  have hlc := leadingCoeff_ne_zero.mpr hFirr.ne_zero
  have hlc2 := leadingCoeff_ne_zero.mpr hlc
  have hlc3 := leadingCoeff_ne_zero.mpr hlc2
  have hm := hTot F.natDegree _ _ hlc3
  have hw := hWt F.natDegree _ _ hlc3
  have hnv : ¬ (W < F.natDegree * d ∨ m < F.natDegree) := by
    rintro (h | h)
    · exact absurd (le_trans (Nat.le_add_left _ _) hw) (Nat.not_le.mpr h)
    · exact absurd (le_trans (Nat.le_add_left _ _) hm) (Nat.not_le.mpr h)
  unfold levelPrice
  rw [if_neg hnv]
  by_cases hg : levelGuard s a (Fintype.card I) d t W m F.natDegree
  · rw [if_pos hg]
    obtain ⟨hs, hzm, has, hgap, hmm⟩ := hg
    by_cases hlow_deg : ∀ j i, (F.coeff j).coeff i ≠ 0 → i + j ≤ s * (s - 1)
    · have hb_le_z : F.natDegree ≤ s * (s - 1) := by
        have := hlow_deg F.natDegree _ hlc2
        omega
      have hTot_z : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ s * (s - 1) :=
        fun j i a' hne => hlow_deg j i (fun h0 => hne (by simp [h0]))
      have hcap := hlow dom u₀ u₁ F hFirr hb hTot_z hWt hJ hchar S q hq hF0 hAgree
      rw [if_pos hb_le_z]
      exact hcap.trans (le_max_right _ _)
    · push_neg at hlow_deg
      have hchar' : ∀ r : ℕ, 0 < r →
          r ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d)
            F.natDegree) (m * (m - 1)) → (r : K) ≠ 0 :=
        fun r hr hle => hchar r hr (hle.trans (max_le le_rfl hmm))
      exact (polar_component_cap_of_totalDegree_gt dom u₀ u₁ F hFirr hb hTot hWt has hgap
        hchar' hlow_deg S q hq hF0 hAgree).trans (le_max_left _ _)
  · rw [if_neg hg]
    exact hlow dom u₀ u₁ F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree

/-- Every stack of polar levels over the logarithmic price is a nonlinear component cap. -/
theorem chainPrice_cap : ∀ levels : List (ℕ × ℕ), NonlinearComponentCap (chainPrice levels)
  | [] => LogarithmicComponentCap.logarithmic_component_cap
  | (s, a) :: rest => levelPrice_cap (chainPrice_cap rest) s a

/-- The minimum of two nonlinear component caps is a nonlinear component cap. -/
theorem min_cap {p₁ p₂ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : NonlinearComponentCap p₁)
    (h₂ : NonlinearComponentCap p₂) :
    NonlinearComponentCap (fun n d t W m b => min (p₁ n d t W m b) (p₂ n d t W m b)) := by
  intro K I _ _ _ _ _ dom u₀ u₁ d t W m F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree
  exact le_min (h₁ dom u₀ u₁ F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree)
    (h₂ dom u₀ u₁ F hFirr hb hTot hWt hJ hchar S q hq hF0 hAgree)

#print axioms levelPrice_cap
#print axioms chainPrice_cap
#print axioms min_cap

end ArkLib.ProximityGap.Frontier.SecondPrimeLevelPrice
