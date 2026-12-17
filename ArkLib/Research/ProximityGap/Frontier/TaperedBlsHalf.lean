/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalf
import ArkLib.Research.ProximityGap.Frontier.TaperedLayersHalf
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsHalf

/-! # Tapered all-width list safety at rate 1/2

The derivative limit decreases with degree. The price uses a single
affine grade for the interpolation polynomial and ordinary elimination
for its singular part. Both the interpolation surplus and the final
list price are checked at the stated number of agreements.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedBlsHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨536870912, 725958943, 598, 353, 808, 117, 132818857531, 142613162550357006890⟩

def budget : ℕ := 154092301008344017385100335474619800265

private theorem mult : WeightedPinnedTaylor.multiplicity 3 3 13 = 58464 := by
  decide +kernel

private theorem admissible :
    GradedPinnedLists.Admissible 3 (2 ^ 30) 725958943 536870912 6913 3 13 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, AffineGradeTaylor.cost, AffineGradeTaylor.loss]

set_option maxHeartbeats 5000000 in
-- Compare the exact rational charge, including the recursive terms, to the list budget.
private theorem charge :
    GradedPinnedLists.charge 2 (2 ^ 30) 725958943 536870912 117 808 6913 3 13 ≤
      (budget : ℚ) := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, WeightedPinnedTaylor.rate,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, mult, PinnedResultantLists.price,
    PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound :
    GradedLayeredLists.OutputSound profile 6913 3 13 budget TaperedLayersHalf.weight := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    TaperedLayersHalf.decreasing, LayerBounds.constant_clip _ _,
    TaperedLayersHalf.block TaperedPrefixHalf.block,
    TaperedLayersHalf.cols, TaperedLayersHalf.surplus,
    TaperedLayersHalf.grade_bound, admissible, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 347782881 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 347782881 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    347782882 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 347782881 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 347782882 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := PinnedBlsHalf.bracket hlo hhi D width
  exact ⟨e, he, max_le (floor_of_answer hlo D width he) ((le_max_right _ _).trans hl), hu⟩

theorem gain : 347782882 = 347761964 + 20918 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.TaperedBlsHalf
