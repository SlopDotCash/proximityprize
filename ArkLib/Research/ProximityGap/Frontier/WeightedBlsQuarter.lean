/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedCappedList
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarter
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterSource
import ArkLib.Research.ProximityGap.Frontier.PinnedBlsQuarter

/-! # A weighted Taylor list certificate at rate 1/4

The weights are 25 + 107i on the four initial jets. The product of
these weights pays for all lifts of one solution. The singular part uses
the recursive resultant count, and no numerical optimizer is trusted.
-/
namespace ProximityGap.WeightedBlsQuarter
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨268435456, 479082834, 537, 433, 958, 144, 168372793871, 180788911573378632234⟩

def budget : ℕ := 153848539561498898475725603123241461091

private theorem mult : WeightedPinnedTaylor.multiplicity 3 25 107 = 272890200 := by
  decide +kernel

private theorem guards :
    WeightedPinnedLists.Admissible 3 (2 ^ 30) 479082834 268435456 958 433 25 107 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss]

set_option maxHeartbeats 5000000 in
-- Evaluate the rational list charges and compare to the integral ceiling.
private theorem charge :
    WeightedPinnedLists.charge 2 (2 ^ 30) 479082834 268435456 144 958 433 25 107 ≤
      (budget : ℚ) := by
  norm_num [WeightedPinnedLists.charge, WeightedPinnedTaylor.price,
    WeightedPinnedTaylor.rate, WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss,
    mult, PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : WeightedCappedLists.OutputSound profile 25 107 budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    WeightedProfileQuarter.block, WeightedProfileQuarterSource.cols,
    WeightedProfileQuarterSource.surplus, guards, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 594658990 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 594658990 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    594658991 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 594658990 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      594658991 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e, he, _, hu⟩ := PinnedBlsQuarter.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 594658991 = 594075857 + 583134 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.WeightedBlsQuarter
