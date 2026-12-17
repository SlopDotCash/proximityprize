/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedCappedList
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenth
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthSource
import ArkLib.Research.ProximityGap.Frontier.SaturatedBlsSixteenth

/-! # Operational rate 1/16 list bounds from pinned Taylor cuts

At each elimination order the cut uses previously fixed agreements. This
saves enough of the BLS list budget to increase the certified error count.
The integer source boundary only applies to this profile.
-/
namespace ProximityGap.PinnedBlsSixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨67108864, 210996451, 267, 321, 834, 107, 14314425803, 15369997795000781850⟩
def budget : ℕ := 153607481441334012659822955558440096177

set_option maxHeartbeats 10000000 in
-- Evaluate the exact rational charges for the four possible stopping orders.
private theorem charge : (834 : ℚ) *
    PinnedResultantLists.price (2 ^ 30) 210996451 67108864 3 107 834 ≤ (budget : ℚ) := by
  norm_num [PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : PinnedCappedLists.OutputSound profile budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    PinnedProfileSixteenth.block, PinnedProfileSixteenthSource.cols,
    PinnedProfileSixteenthSource.surplus, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 862745373 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 862745373 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    862745374 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 862745373 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      862745374 ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e, he, _, hu⟩ := SaturatedBlsSixteenth.bracket hlo hhi D width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

theorem gain : 862745374 = 862312162 + 433212 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.PinnedBlsSixteenth
