/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointAllWidth
import ArkLib.Research.ProximityGap.Frontier.ThirdJointTerminalCount
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.LayerBounds
import ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket

/-! # Joint high-jet cap at rate 1/2

One decreasing weight ceiling protects the affine price. The independent
cap on the combined exponents of jets two and three is 152 throughout.
The implication to the prize bracket is conditional on three explicit
finite sums. The integer replay gives candidate values for these sums.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateHalf
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  LayerBounds.schedule 353
    [(775, 352), (779, 351), (784, 350), (788, 349), (792, 348), (793, 345),
      (794, 342), (795, 339), (796, 336), (797, 332), (798, 328), (799, 324),
      (800, 320), (801, 315), (802, 309), (803, 303), (804, 296), (805, 288),
      (806, 279), (807, 267), (808, 249)]

theorem decreasing : Antitone weight := LayerBounds.antitone _ _

theorem weight_le (t : ℕ) : weight t ≤ 353 := by
  unfold weight
  exact LayerBounds.schedule_le _ _ _

theorem grade_bound : ∀ t ≤ 808, 3 * t + 13 * weight t ≤ 6912 := by
  apply LayerBounds.grade
  decide +kernel

private theorem first : ∀ t < 775, weight t = 353 := by
  intro t ht
  simp only [weight, LayerBounds.schedule, ite_eq_left ht]

/-- The three large kernel evaluations still needed for this profile. -/
structure Counts : Prop where
  prefixRank : ThirdJointPrefixCount.rankPrefix 598 353 152 775 = 131684739521
  terminalRank :
    ThirdJointTerminalCount.tail 598 775 (808 + 1) weight (fun _ => 152) = 94831221
  columns :
    ThirdJointSourceCount.source (536870912 - 1) (598 * 725938806) 808
      weight (fun _ => 152) = 141497236734795947609

-- Keep the kernel from normalizing the large sums while matching addition.
private theorem combine {total x y a b r : ℕ}
    (h : total = x + y) (hx : x = a) (hy : y = b) (hr : a + b = r) : total = r := by
  rw [h, hx, hy, hr]

theorem rank_sum (counts : Counts) :
    ThirdJointGradeCount.profile 598 808 weight (fun _ => 152) = 131779570742 := by
  have guard : ∀ t ∈ Finset.Ico 775 (808 + 1),
      weight t ≤ t ∧ 2 * (598 + weight t - t) ≤ weight t := by
    clear counts
    intro t ht
    have hlo := (Finset.mem_Ico.mp ht).1
    have hw := weight_le t
    omega
  have split := ThirdJointTerminalCount.profile_terminal 598 808 775 353 152
    weight (fun _ => 152) (by decide) first (fun _ _ => rfl)
    (fun t ht => (guard t ht).1) (fun t ht => (guard t ht).2)
  exact combine split counts.prefixRank counts.terminalRank (by decide)

theorem surplus (counts : Counts) :
    2 ^ 30 * ThirdJointGradeCount.profile 598 808 weight (fun _ => 152) <
      ThirdJointInterpolationRank.sourceCount (536870912 - 1) (598 * 725938806) 808
        weight (fun _ => 152) := by
  unfold ThirdJointInterpolationRank.sourceCount
  rw [rank_sum counts, ← ThirdJointSourceCount.source_eq (536870912 - 1) (598 * 725938806) 808
    weight (fun _ => 152), counts.columns]
  decide +kernel

def budget : ℕ := 154015640003232186479127796804470934590

private theorem mult : WeightedPinnedTaylor.multiplicity 3 3 13 = 58464 := by
  decide +kernel

private theorem admissible :
    GradedPinnedLists.Admissible 3 (2 ^ 30) 725938806 536870912 6912 3 13 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, AffineGradeTaylor.cost, AffineGradeTaylor.loss]

set_option maxHeartbeats 5000000 in
theorem charge :
    GradedPinnedLists.charge 2 (2 ^ 30) 725938806 536870912 117 808 6912 3 13 ≤
      (budget : ℚ) := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, WeightedPinnedTaylor.rate,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, mult, PinnedResultantLists.price,
    PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound (counts : Counts) :
    ThirdJointProfileList.Sound (2 ^ 30) 536870912 725938806 598 808 117 6912 3 13
      weight (fun _ => 152) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, decreasing,
    fun _ _ _ => le_rfl, ?_, grade_bound, surplus counts, admissible⟩
  intro t _
  exact lt_of_le_of_lt (weight_le t) (by decide)

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 117 808 < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety at every center, domain and width. -/
theorem safe (counts : Counts) (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 0) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 347803018 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = 536870912 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (sound counts).An
    (by decide : 347803018 = 2 ^ 30 - 725938806)]
  apply ((sound counts).all_width charge (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the safe error count. -/
theorem floor_of_answer (counts : Counts) (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e) :
    347803019 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; decide : 347803018 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe counts hp D width) he

/-- Operational bracket with the preceding ceiling. -/
theorem bracket (counts : Counts) (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) width = some e ∧
      347803019 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, _, hu⟩ := StaircaseListBracket.bracket hlo hhi D 0 width
  exact ⟨e, he, floor_of_answer counts hlo D width he, hu⟩

/-- Numerical comparison to the earlier lower bound, assuming the candidate values. -/
theorem gain : 347803019 = 347782882 + 20137 := by decide +kernel

#print axioms rank_sum
#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
end
end ProximityGap.ThirdJointRateHalf
