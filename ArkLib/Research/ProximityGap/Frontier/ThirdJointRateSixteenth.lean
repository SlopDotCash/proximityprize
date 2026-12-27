/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointAllWidth
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSixteenthProof
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRankSupport
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.LayerBounds
import ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket

/-! # Unconditional joint high-jet cap at rate 1/16

One decreasing weight ceiling protects the affine price. The independent
cap on the combined exponents of jets two and three is 271 throughout.
All counts (`prefixRank` via `ThirdJointPrefixSat` saturated pure-`ℕ` rows,
`columns` via `ThirdJointSourceCount`) are proved unconditionally by
kernel reduction with zero external hypotheses. Beyond degree 1599 the
rank cost vanishes (`profile_zero_tail`).
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateSixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  LayerBounds.schedule 631
    [(1599, 630), (1605, 629), (1610, 628), (1615, 627), (1621, 626),
      (1626, 625), (1631, 624), (1637, 623), (1642, 622), (1647, 621)]

theorem decreasing : Antitone weight := LayerBounds.antitone _ _

theorem weight_le (t : ℕ) : weight t ≤ 631 := by
  unfold weight
  exact LayerBounds.schedule_le _ _ _

theorem grade_bound : ∀ t ≤ 1649, 3 * t + 16 * weight t ≤ 14892 := by
  apply LayerBounds.grade
  decide +kernel

private theorem first : ∀ t < 1599, weight t = 631 := by
  intro t ht
  simp only [weight, LayerBounds.schedule, ite_eq_left ht]

theorem prefixRank : ThirdJointPrefixCount.rankPrefix 526 631 271 1599 = 409401473708 :=
  ThirdJointPrefixSixteenthProof.prefixRank

theorem columns :
    ThirdJointSourceCount.source (67108864 - 1) (526 * 210432923) 1649
      weight (fun _ => 271) = 439591487252264964643 := by
  decide +kernel

theorem rank_sum :
    ThirdJointGradeCount.profile 526 1649 weight (fun _ => 271) = 409401473708 := by
  have hz : ∀ t ∈ Finset.Ico 1599 (1649 + 1), 526 + weight t ≤ t := by
    intro t ht
    have hlo := (Finset.mem_Ico.mp ht).1
    have hw := weight_le t
    omega
  rw [ThirdJointRankSupport.profile_zero_tail 526 1649 1599 631 271
    weight (fun _ => 271) (by decide) first (fun _ _ => rfl) hz]
  exact prefixRank

theorem surplus :
    2 ^ 30 * ThirdJointGradeCount.profile 526 1649 weight (fun _ => 271) <
      ThirdJointInterpolationRank.sourceCount (67108864 - 1) (526 * 210432923) 1649
        weight (fun _ => 271) := by
  unfold ThirdJointInterpolationRank.sourceCount
  rw [rank_sum, ← ThirdJointSourceCount.source_eq (67108864 - 1) (526 * 210432923) 1649
    weight (fun _ => 271), columns]
  decide +kernel

def budget : ℕ := 154085201361259146940042515157291438366

private theorem mult : WeightedPinnedTaylor.multiplicity 3 3 16 = 101745 := by
  decide +kernel

private theorem admissible :
    GradedPinnedLists.Admissible 3 (2 ^ 30) 210432923 67108864 14892 3 16 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, AffineGradeTaylor.cost, AffineGradeTaylor.loss]

set_option maxHeartbeats 5000000 in
theorem charge :
    GradedPinnedLists.charge 2 (2 ^ 30) 210432923 67108864 210 1649 14892 3 16 ≤
      (budget : ℚ) := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, WeightedPinnedTaylor.rate,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, mult, PinnedResultantLists.price,
    PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound :
    ThirdJointProfileList.Sound (2 ^ 30) 67108864 210432923 526 1649 210 14892 3 16
      weight (fun _ => 271) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, decreasing,
    fun _ _ _ => le_rfl, ?_, grade_bound, surplus, admissible⟩
  intro t _
  exact lt_of_le_of_lt (weight_le t) (by decide)

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 210 1649 < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Unconditional closed-radius safety at every center, domain, and width. -/
theorem safe (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 3) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 863308901 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = 67108864 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 sound.An
    (by decide : 863308901 = 2 ^ 30 - 210432923)]
  apply (sound.all_width charge (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the safe error count. -/
theorem floor_of_answer (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e) :
    863308902 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 3)
    (by rw [Fintype.card_fin]; decide : 863308901 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe hp D width) he

/-- Unconditional operational bracket in the sponsor BLS-to-256 regime. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) width = some e ∧
      863308902 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 3 := by
  obtain ⟨e, he, _, hu⟩ := StaircaseListBracket.bracket hlo hhi D 3 width
  exact ⟨e, he, floor_of_answer hlo D width he, hu⟩

/-- Numerical gain over `WeightedBlsSixteenth` (863,267,039). -/
theorem gain : 863308902 = 863267039 + 41863 := by decide +kernel

#print axioms prefixRank
#print axioms columns
#print axioms rank_sum
#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms gain
end
end ProximityGap.ThirdJointRateSixteenth
