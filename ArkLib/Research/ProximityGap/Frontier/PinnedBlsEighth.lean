/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedCappedList
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighth
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthSource
import ArkLib.Research.ProximityGap.Frontier.SaturatedBlsEighth

/-! # Operational rate 1/8 list bounds from pinned Taylor cuts

At each elimination order the cut uses previously fixed agreements. This
saves enough of the BLS list budget to increase the certified error count.
The integer source boundary only applies to this profile.
-/
namespace ProximityGap.PinnedBlsEighth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨134217728, 317295506, 286, 284, 674, 94, 12402816486, 13317422874036059452⟩
def budget : ℕ := 154005882061731594184717194011971870019

set_option maxHeartbeats 10000000 in
-- Evaluate the exact rational charges for the four possible stopping orders.
private theorem charge : (674 : ℚ) *
    PinnedResultantLists.price (2 ^ 30) 317295506 134217728 3 94 674 ≤ (budget : ℚ) := by
  norm_num [PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : PinnedCappedLists.OutputSound profile budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    PinnedProfileEighth.block, PinnedProfileEighthSource.cols,
    PinnedProfileEighthSource.surplus, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 756446318 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 756446318 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e) :
    756446319 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 2)
    (by rw [Fintype.card_fin]; decide : 756446318 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      756446319 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 2 := by
  obtain ⟨e, he, _, hu⟩ := SaturatedBlsEighth.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 756446319 = 755903577 + 542742 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.PinnedBlsEighth
