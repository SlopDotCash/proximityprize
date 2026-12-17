/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrizeSecantGain

/-! # A population ceiling at combined dimension 133

This module checks the numerical consequence of restricting to any flat,
the path arithmetic, and assembly conditional on the stated population
inequalities. The all-prefix dynamic program and the geometric inputs
are documented in `combined-133-ceiling.md`.
-/

set_option autoImplicit false
namespace ProximityGap.Combined133Ceiling

open PrizeSecantGain

def cap : ℕ := 150469827954098399851709981857327777419

/-- The omitted set has rank p and nullity x in the parity-check matrix.
The loss b < s only strengthens the conclusion. -/
theorem flat_cost {s c b t j p x β : ℕ}
    (hsize : t + j + p + x = c)
    (hres : β + x = b) (hb : b ≤ s)
    (hcubic : s + 13 + t ≤ c + 4 + 4 * β) :
    9 + 4 * (s - b) ≤ 3 * (s - x) + j + p := by
  omega

/-- If p is the number of classes, their span has rank q ≤ p. -/
theorem prefix_cost {s c b t j q u β p x : ℕ}
    (hsize : t + j + q + u = c)
    (hres : β + u = b) (hb : b ≤ s)
    (hcubic : s + 13 + t ≤ c + 4 + 4 * β)
    (hclasses : q ≤ p) (hcount : p + x = q + u) :
    x ≤ s ∧ (9 - (j+p) + 2) / 3 ≤ s - x := by
  have := flat_cost hsize hres hb hcubic
  omega

def checks (r : ℕ) : Prop :=
  path r 7 10 14 ≤ cap ∧ path r 8 10 0 ≤ cap ∧
  (r ≠ 65 → r ≠ 66 → r ≠ 67 → path r 6 10 17 ≤ cap) ∧
  binom 142 (133-r) ≤ binom (135-r) 2 * cap ∧
  binom 136 (133-r) ≤ (134-r) * cap ∧
  binom 135 r ≤ (r+1-43) * cap

instance (r : ℕ) : Decidable (checks r) := by unfold checks; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem tabulate :
    ((List.range 12).all fun i => decide (checks (i+61))) = true := by
  decide +kernel

theorem paths {r : ℕ} (hl : 61 ≤ r) (hu : r ≤ 72) : checks r := by
  have t := List.all_eq_true.mp tabulate (r-61) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel hl] using of_decide_eq_true t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem endpoints :
    path 60 4 10 0 ≤ cap ∧ binom 137 73 ≤ 74 * cap ∧
    binom 135 60 ≤ 18 * cap ∧
    path 65 6 12 17 ≤ cap ∧ path 66 7 10 14 = cap ∧
    524287869 / (6 * 6291522) + 1 = 14 ∧
    cap + 3625359667860256577112172669573747066 = budget := by
  decide +kernel

/-- Combine the numerical bounds for the common-field case. The three explicit
non-path prices are hypotheses supplied by the separate integer calculation. -/
theorem combine {r k w M : ℕ} (hl : 61 ≤ r) (hu : r ≤ 72)
    (hsmall : k ≤ 3 → M ≤ 108982728866675380672102408485111675691)
    (hdual : k = 4 → (r = 65 ∧ w ≤ 10) ∨ r = 66 ∨ r = 67 →
      M ≤ 150424431750621875203490126428122628956)
    (hwide : k = 4 → r = 65 → 11 ≤ w → M ≤ path 65 6 12 17)
    (hfour : k = 4 → M ≤ path r 6 10 17)
    (hfive : k = 5 → M ≤ path r 7 10 14)
    (hsix : 6 ≤ k → M ≤ path r 8 10 0) : M ≤ cap := by
  obtain ⟨h5,h6,h4,_⟩ := paths hl hu
  by_cases hk : k ≤ 3
  · exact (hsmall hk).trans (by decide)
  by_cases h : k = 4
  · by_cases he : (r = 65 ∧ w ≤ 10) ∨ r = 66 ∨ r = 67
    · exact (hdual h he).trans (by decide)
    by_cases hr : r = 65
    · exact (hwide h hr (by omega)).trans endpoints.2.2.2.1
    exact (hfour h).trans (h4 hr (by omega) (by omega))
  by_cases h : k = 5
  · exact (hfive h).trans h5
  exact (hsix (by omega)).trans h6

#print axioms flat_cost
#print axioms prefix_cost
#print axioms paths
#print axioms endpoints
#print axioms combine
end ProximityGap.Combined133Ceiling
