/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointAllWidth
import ArkLib.Research.ProximityGap.Frontier.ThirdJointTerminalCount
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.LayerBounds
import ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket

/-! # Joint high-jet cap at rate 1/4

One decreasing weight ceiling protects the affine price. The independent
cap on the combined exponents of jets two and three is 194 throughout.
The implication to the prize bracket is conditional on three explicit
finite sums. The integer replay gives candidate values for these sums.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointRateQuarter
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal
noncomputable section
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  LayerBounds.schedule 437
    [(943, 436), (947, 435), (951, 434), (955, 433), (960, 432), (964, 431)]

theorem decreasing : Antitone weight := LayerBounds.antitone _ _

theorem weight_le (t : ℕ) : weight t ≤ 437 := by
  unfold weight
  exact LayerBounds.schedule_le _ _ _

theorem grade_bound : ∀ t ≤ 965, 4 * t + 17 * weight t ≤ 11197 := by
  apply LayerBounds.grade
  decide +kernel

private theorem first : ∀ t < 943, weight t = 437 := by
  intro t ht
  simp only [weight, LayerBounds.schedule, ite_eq_left ht]

/-- The three large kernel evaluations still needed for this profile. -/
structure Counts : Prop where
  prefixRank : ThirdJointPrefixCount.rankPrefix 541 437 194 943 = 174736876947
  terminalRank :
    ThirdJointTerminalCount.tail 541 943 (965 + 1) weight (fun _ => 194) = 69289
  columns :
    ThirdJointSourceCount.source (268435456 - 1) (541 * 479063281) 965
      weight (fun _ => 194) = 187622367552734299618

-- Keep the kernel from normalizing the large sums while matching addition.
private theorem combine {total x y a b r : ℕ}
    (h : total = x + y) (hx : x = a) (hy : y = b) (hr : a + b = r) : total = r := by
  rw [h, hx, hy, hr]

theorem rank_sum (counts : Counts) :
    ThirdJointGradeCount.profile 541 965 weight (fun _ => 194) = 174736946236 := by
  have guard : ∀ t ∈ Finset.Ico 943 (965 + 1),
      weight t ≤ t ∧ 2 * (541 + weight t - t) ≤ weight t := by
    clear counts
    intro t ht
    have hlo := (Finset.mem_Ico.mp ht).1
    have hw := weight_le t
    omega
  have split := ThirdJointTerminalCount.profile_terminal 541 965 943 437 194
    weight (fun _ => 194) (by decide) first (fun _ _ => rfl)
    (fun t ht => (guard t ht).1) (fun t ht => (guard t ht).2)
  exact combine split counts.prefixRank counts.terminalRank (by decide)

theorem surplus (counts : Counts) :
    2 ^ 30 * ThirdJointGradeCount.profile 541 965 weight (fun _ => 194) <
      ThirdJointInterpolationRank.sourceCount (268435456 - 1) (541 * 479063281) 965
        weight (fun _ => 194) := by
  unfold ThirdJointInterpolationRank.sourceCount
  rw [rank_sum counts, ← ThirdJointSourceCount.source_eq (268435456 - 1) (541 * 479063281) 965
    weight (fun _ => 194), counts.columns]
  decide +kernel

def budget : ℕ := 154091698906602751463470873763970484318

private theorem mult : WeightedPinnedTaylor.multiplicity 3 4 17 = 175560 := by
  decide +kernel

private theorem admissible :
    GradedPinnedLists.Admissible 3 (2 ^ 30) 479063281 268435456 11197 4 17 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [mult]
  norm_num [WeightedPinnedTaylor.rate, AffineGradeTaylor.cost, AffineGradeTaylor.loss]

set_option maxHeartbeats 5000000 in
theorem charge :
    GradedPinnedLists.charge 2 (2 ^ 30) 479063281 268435456 145 965 11197 4 17 ≤
      (budget : ℚ) := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, WeightedPinnedTaylor.rate,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, mult, PinnedResultantLists.price,
    PinnedJetCuts.rate, PinnedJetCuts.unitCost, budget]

theorem sound (counts : Counts) :
    ThirdJointProfileList.Sound (2 ^ 30) 268435456 479063281 541 965 145 11197 4 17
      weight (fun _ => 194) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, decreasing,
    fun _ _ _ => le_rfl, ?_, grade_bound, surplus counts, admissible⟩
  intro t _
  exact lt_of_le_of_lt (weight_le t) (by decide)

theorem budget_bls : budget ≤ BlsScalarSubgroup.P / 2 ^ 128 := by decide +kernel

theorem guard_bls :
    RecursiveResultantLists.height 3 145 965 < BlsScalarSubgroup.P := by
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety at every center, domain and width. -/
theorem safe (counts : Counts) (hp : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) 1) : Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) 594678543 : ℝ≥0) : ℝ) ≤
          ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = 268435456 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk, SponsorRegimeBracketV2.grid_real30 (sound counts).An
    (by decide : 594678543 = 2 ^ 30 - 479063281)]
  apply ((sound counts).all_width charge (guard_bls.trans_le hp) D width).trans
  exact_mod_cast budget_bls.trans (Nat.div_le_div_right hp)

/-- Every returned operational answer exceeds the safe error count. -/
theorem floor_of_answer (counts : Counts) (hp : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e) :
    594678544 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 1)
    (by rw [Fintype.card_fin]; decide : 594678543 ≤ Fintype.card (Fin (2 ^ 30)))
    (safe counts hp D width) he

/-- Operational bracket with the preceding ceiling. -/
theorem bracket (counts : Counts) (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 1) width = some e ∧
      594678544 ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 1 := by
  obtain ⟨e, he, _, hu⟩ := StaircaseListBracket.bracket hlo hhi D 1 width
  exact ⟨e, he, floor_of_answer counts hlo D width he, hu⟩

/-- Numerical comparison to the earlier lower bound, assuming the candidate values. -/
theorem gain : 594678544 = 594662866 + 15678 := by decide +kernel

#print axioms rank_sum
#print axioms sound
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
end
end ProximityGap.ThirdJointRateQuarter
