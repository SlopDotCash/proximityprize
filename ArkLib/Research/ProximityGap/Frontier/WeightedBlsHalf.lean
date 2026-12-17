/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedCappedList
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalf
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfSource
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsHalf

/-! # A weighted Taylor list certificate at rate 1/2

The weights are 2 + 9i on the four initial jets. The product of
these weights pays for all lifts of one solution. The singular part uses
the recursive resultant count, and no numerical optimizer is trusted.
-/
namespace ProximityGap.WeightedBlsHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨536870912, 725979861, 592, 348, 796, 116, 125042302824, 134263150544970837538⟩

def budget : ℕ := 153916265199270856767560966756581666904

private theorem mult : WeightedPinnedTaylor.multiplicity 3 2 9 = 12760 := by
  decide +kernel

private theorem guards :
    WeightedPinnedLists.Admissible 3 (2 ^ 30) 725979861 536870912 796 348 2 9 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss]

set_option maxHeartbeats 5000000 in
-- Evaluate the rational list charges and compare to the integral ceiling.
private theorem charge :
    WeightedPinnedLists.charge 2 (2 ^ 30) 725979861 536870912 116 796 348 2 9 ≤
      (budget : ℚ) := by
  norm_num [WeightedPinnedLists.charge, WeightedPinnedTaylor.price,
    WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss,
    mult, PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : WeightedCappedLists.OutputSound profile 2 9 budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    WeightedProfileHalf.block, WeightedProfileHalfSource.cols,
    WeightedProfileHalfSource.surplus, guards, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 347761963 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 347761963 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    347761964 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 347761963 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 347761964 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := PinnedBlsHalf.bracket hlo hhi D width
  exact ⟨e, he, max_le (floor_of_answer hlo D width he) ((le_max_right _ _).trans hl), hu⟩

theorem gain : 347761964 = 347262784 + 499180 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.WeightedBlsHalf
