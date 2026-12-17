/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedCappedList
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileHalf
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileHalfSource
import ArkLib.Research.ProximityGap.Frontier.RecursiveHalf

/-! # Operational rate 1/2 list bounds from pinned Taylor cuts

At each elimination order the cut uses previously fixed agreements. This
saves enough of the BLS list budget to increase the certified error count.
The integer source boundary only applies to this profile.
-/
namespace ProximityGap.PinnedBlsHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderCappedLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section

def profile : CapProfile :=
  ⟨536870912, 726479041, 330, 194, 443, 64, 6910745930, 7420356949760508215⟩
def budget : ℕ := 152897994896295316042862945298145660764

set_option maxHeartbeats 10000000 in
-- Evaluate the exact rational charges for the four possible stopping orders.
private theorem charge : (443 : ℚ) *
    PinnedResultantLists.price (2 ^ 30) 726479041 536870912 3 64 443 ≤ (budget : ℚ) := by
  norm_num [PinnedResultantLists.price, PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound : PinnedCappedLists.OutputSound profile budget := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    PinnedProfileHalf.block, PinnedProfileHalfSource.cols,
    PinnedProfileHalfSource.surplus, charge⟩

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 profile.c profile.v < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety for every received word, injected domain, and interleaving width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 347262783 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = profile.k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An (by decide : 347262783 = 2 ^ 30 - profile.A)]
  apply (sound.all_width (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the new closed safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    347262784 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 347262783 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional existence and bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      max 347262784 (StaircaseHalfAdaptive.adaptiveFloor p) ≤ e.val ∧
      e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := RecursiveHalf.bracket hlo hhi D width
  exact ⟨e, he, max_le (floor_of_answer hlo D width he) ((le_max_right _ _).trans hl), hu⟩

theorem gain : 347262784 = 346562532 + 700252 := by decide +kernel

#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.PinnedBlsHalf
