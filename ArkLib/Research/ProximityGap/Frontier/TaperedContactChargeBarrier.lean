/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedPinnedList
import Mathlib.Tactic.GCongr

/-! # The charge bottleneck for the four published tapered schedules

These are exact thresholds for the existing full regular-plus-singular price,
not list lower bounds or failure witnesses. They hold independently of the
interpolation rank or of how many further contact relations are supplied.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedContactChargeBarrier
noncomputable section

def budget : ℚ :=
  (52435875175126190479447740508185965837690552500527637822603658699938581184513 /
    2^128 : ℕ)

/-- For positive agreement, the full third-order charge decreases with agreement. -/
theorem charge_antitone (n k c V J u b A B : ℕ) (ha : 0 < A) (hab : A ≤ B) :
    GradedPinnedLists.charge 2 n B k c V J u b ≤
      GradedPinnedLists.charge 2 n A k c V J u b := by
  simp only [GradedPinnedLists.charge, AffineGradeTaylor.price, PinnedResultantLists.price,
    WeightedPinnedTaylor.rate, PinnedJetCuts.rate]
  gcongr

/-- One adjacent price test excludes every smaller positive agreement. -/
theorem threshold_iff (n k c V J u b a A : ℕ) (ha : 0 < a) (hA : 0 < A)
    (hgood : GradedPinnedLists.charge 2 n a k c V J u b ≤ budget)
    (hbad : budget < GradedPinnedLists.charge 2 n (a-1) k c V J u b) :
    GradedPinnedLists.charge 2 n A k c V J u b ≤ budget ↔ a ≤ A := by
  constructor
  · intro h
    by_contra hn
    have he : A ≤ a-1 := by omega
    have hh := charge_antitone n k c V J u b A (a-1) hA he
    exact (not_le_of_gt hbad) (hh.trans h)
  · intro h
    exact (charge_antitone n k c V J u b a A ha h).trans hgood

private theorem half_edge :
    GradedPinnedLists.charge 2 (2^30) 725954410 (2^29) 117 808 6913 3 13 ≤ budget ∧
    budget < GradedPinnedLists.charge 2 (2^30) 725954409 (2^29) 117 808 6913 3 13 := by
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, AffineGradeTaylor.cost,
    AffineGradeTaylor.loss, WeightedPinnedTaylor.rate, WeightedPinnedTaylor.multiplicity,
    WeightedPinnedTaylor.weight, PinnedResultantLists.price, PinnedJetCuts.rate,
    PinnedJetCuts.unitCost, Fin.prod_univ_succ, budget]

/-- No rank improvement alone can lower the half-rate agreement past this value. -/
theorem half_threshold (A : ℕ) (hA : 0 < A) :
    GradedPinnedLists.charge 2 (2^30) A (2^29) 117 808 6913 3 13 ≤ budget ↔
      725954410 ≤ A :=
  threshold_iff _ _ _ _ _ _ _ _ _ (by decide) hA half_edge.1 half_edge.2

/-- Exact price thresholds for the three lower-rate schedules. -/
theorem lower_thresholds (A : ℕ) (hA : 0 < A) :
    (GradedPinnedLists.charge 2 (2^30) A (2^28) 145 965 11197 4 17 ≤ budget ↔
      479059666 ≤ A) ∧
    (GradedPinnedLists.charge 2 (2^30) A (2^27) 175 1250 14853 4 19 ≤ budget ↔
      316711252 ≤ A) ∧
    (GradedPinnedLists.charge 2 (2^30) A (2^26) 210 1649 14894 3 16 ≤ budget ↔
      210466114 ≤ A) := by
  refine ⟨threshold_iff _ _ _ _ _ _ _ _ _ (by decide) hA ?_ ?_,
    threshold_iff _ _ _ _ _ _ _ _ _ (by decide) hA ?_ ?_,
    threshold_iff _ _ _ _ _ _ _ _ _ (by decide) hA ?_ ?_⟩ <;>
  norm_num [GradedPinnedLists.charge, AffineGradeTaylor.price, AffineGradeTaylor.cost,
    AffineGradeTaylor.loss, WeightedPinnedTaylor.rate, WeightedPinnedTaylor.multiplicity,
    WeightedPinnedTaylor.weight, PinnedResultantLists.price, PinnedJetCuts.rate,
    PinnedJetCuts.unitCost, Fin.prod_univ_succ, budget]

/-- Increasing the Taylor order while retaining these grades already fails on
regular solutions, even at full agreement. This says nothing about smaller
auxiliary equations used in a component cut. -/
theorem fourth_regular_at_full_agreement :
    budget < (6913:ℚ) * AffineGradeTaylor.price 4 (2^30) (2^30) (2^29) 3 13 6913 ∧
    budget < (11197:ℚ) * AffineGradeTaylor.price 4 (2^30) (2^30) (2^28) 4 17 11197 ∧
    budget < (14853:ℚ) * AffineGradeTaylor.price 4 (2^30) (2^30) (2^27) 4 19 14853 ∧
    budget < (14894:ℚ) * AffineGradeTaylor.price 4 (2^30) (2^30) (2^26) 3 16 14894 := by
  norm_num [AffineGradeTaylor.price, AffineGradeTaylor.cost, AffineGradeTaylor.loss,
    WeightedPinnedTaylor.rate, WeightedPinnedTaylor.multiplicity,
    WeightedPinnedTaylor.weight, Fin.prod_univ_succ, budget]

/-- A regular charge cannot be decreased by reducing the agreement count. -/
theorem regular_exceeds_of_full (r n k J u b A : ℕ) (hA : 0 < A) (hAn : A ≤ n)
    (h : budget < (J:ℚ) * AffineGradeTaylor.price r n n k u b J) :
    budget < (J:ℚ) * AffineGradeTaylor.price r n A k u b J := by
  apply h.trans_le
  unfold AffineGradeTaylor.price WeightedPinnedTaylor.rate
  gcongr

/-- All four unscaled fourth-order replacements fail their regular charge
throughout the legal positive-agreement range, independently of local rank. -/
theorem fourth_regular_obstruction (A : ℕ) (hA : 0 < A) (hAn : A ≤ 2^30) :
    budget < (6913:ℚ) * AffineGradeTaylor.price 4 (2^30) A (2^29) 3 13 6913 ∧
    budget < (11197:ℚ) * AffineGradeTaylor.price 4 (2^30) A (2^28) 4 17 11197 ∧
    budget < (14853:ℚ) * AffineGradeTaylor.price 4 (2^30) A (2^27) 4 19 14853 ∧
    budget < (14894:ℚ) * AffineGradeTaylor.price 4 (2^30) A (2^26) 3 16 14894 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := fourth_regular_at_full_agreement
  exact ⟨regular_exceeds_of_full _ _ _ _ _ _ _ hA hAn h₀,
    regular_exceeds_of_full _ _ _ _ _ _ _ hA hAn h₁,
    regular_exceeds_of_full _ _ _ _ _ _ _ hA hAn h₂,
    regular_exceeds_of_full _ _ _ _ _ _ _ hA hAn h₃⟩

#print axioms charge_antitone
#print axioms threshold_iff
#print axioms half_threshold
#print axioms lower_thresholds
#print axioms fourth_regular_at_full_agreement
#print axioms regular_exceeds_of_full
#print axioms fourth_regular_obstruction
end
end ProximityGap.TaperedContactChargeBarrier
