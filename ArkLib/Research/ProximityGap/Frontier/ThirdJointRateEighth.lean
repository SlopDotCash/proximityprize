/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointAllWidth
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRankSupport
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.LayerBounds
import ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket

/-! # Joint high-jet cap at rate 1/8

One decreasing weight ceiling protects the affine price. The independent
cap on the combined exponents of jets two and three is 231 throughout.
Every tapered layer at `t ≥ 1220` lies beyond the finite rank support
`m + W(t) ≤ t`, so the terminal tail vanishes identically via
`ThirdJointRankSupport.profile_zero_tail`. The implication to the prize
bracket is conditional on two explicit finite sums.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateEighth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  LayerBounds.schedule 525
    [(1220, 524), (1225, 523), (1229, 522), (1234, 521),
      (1239, 520), (1244, 519), (1248, 518)]

theorem decreasing : Antitone weight := LayerBounds.antitone _ _

theorem weight_le (t : ℕ) : weight t ≤ 525 := by
  unfold weight
  exact LayerBounds.schedule_le _ _ _

theorem grade_bound : ∀ t ≤ 1250, 4 * t + 19 * weight t ≤ 14852 := by
  apply LayerBounds.grade
  decide +kernel

private theorem first : ∀ t < 1220, weight t = 525 := by
  intro t ht
  simp only [weight, LayerBounds.schedule, ite_eq_left ht]

/-- The two large kernel evaluations needed for this profile (terminal tail vanishes). -/
structure Counts : Prop where
  prefixRank : ThirdJointPrefixCount.rankPrefix 530 525 231 1220 = 262140585147
  columns :
    ThirdJointSourceCount.source (134217728 - 1) (530 * 316695773) 1250
      weight (fun _ => 231) = 281471310353991264463

theorem rank_sum (counts : Counts) :
    ThirdJointGradeCount.profile 530 1250 weight (fun _ => 231) = 262140585147 := by
  have guard : ∀ t ∈ Finset.Ico 1220 (1250 + 1), 530 + weight t ≤ t := by
    clear counts
    intro t ht
    have hlo := (Finset.mem_Ico.mp ht).1
    have hw := weight_le t
    omega
  rw [ThirdJointRankSupport.profile_zero_tail 530 1250 1220 525 231
    weight (fun _ => 231) (by decide) first (fun _ _ => rfl) guard]
  exact counts.prefixRank

theorem surplus (counts : Counts) :
    2 ^ 30 * ThirdJointGradeCount.profile 530 1250 weight (fun _ => 231) <
      ThirdJointInterpolationRank.sourceCount (134217728 - 1) (530 * 316695773) 1250
        weight (fun _ => 231) := by
  unfold ThirdJointInterpolationRank.sourceCount
  rw [rank_sum counts, ← ThirdJointSourceCount.source_eq (134217728 - 1) (530 * 316695773) 1250
    weight (fun _ => 231), counts.columns]
  decide +kernel

def budget : ℕ := 154076189045194339478178884114113562353

private theorem mult : WeightedPinnedTaylor.multiplicity 3 4 19 = 235704 := by
  decide +kernel

private theorem admissible :
    GradedPinnedLists.Admissible 3 (2 ^ 30) 316695773 134217728 14852 4 19 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, AffineGradeTaylor.cost, AffineGradeTaylor.loss]

set_option maxHeartbeats 5000000 in
theorem charge :
    GradedPinnedLists.charge 2 (2 ^ 30) 316695773 134217728 175 1250 14852 4 19 ≤
      (budget : ℚ) := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, WeightedPinnedTaylor.rate,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, mult, PinnedResultantLists.price,
    PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound (counts : Counts) :
    ThirdJointProfileList.Sound (2 ^ 30) 134217728 316695773 530 1250 175 14852 4 19
      weight (fun _ => 231) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, decreasing,
    fun _ _ _ => le_rfl, ?_, grade_bound, surplus counts, admissible⟩
  intro t _
  exact lt_of_le_of_lt (weight_le t) (by decide)

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 175 1250 < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety at every center, domain and width. -/
theorem safe (counts : Counts) (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 2) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 757046051 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = 134217728 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (sound counts).An
    (by decide : 757046051 = 2 ^ 30 - 316695773)]
  apply ((sound counts).all_width charge (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the safe error count. -/
theorem floor_of_answer (counts : Counts) (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e) :
    757046052 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 2)
    (by rw [Fintype.card_fin]; decide : 757046051 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe counts hp D width) he

/-- Operational bracket with the preceding ceiling. -/
theorem bracket (counts : Counts) (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 2) width = some e ∧
      757046052 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 2 := by
  obtain ⟨e, he, _, hu⟩ := StaircaseListBracket.bracket hlo hhi D 2 width
  exact ⟨e, he, floor_of_answer counts hlo D width he, hu⟩

/-- Numerical comparison to the earlier lower bound, assuming the candidate values. -/
theorem gain : 757046052 = 757021939 + 24113 := by decide +kernel

#print axioms rank_sum
#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
end
end ProximityGap.ThirdJointRateEighth
