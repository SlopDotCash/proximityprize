/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# A necessary overlap inequality for lists with arbitrary agreement profiles

Take the most frequent prediction on each entire fibre. The total number
of matches with those predictions is controlled by interpolation. At a
site with more hits than its fibre's mode, two messages must sometimes
hit together while predicting different words on the rest of the fibre.
-/

set_option autoImplicit false
namespace ProximityGap.ListFibreModes
open Finset

/-- The line between the first two nonzero levels of the counting bound. -/
theorem choose_line (a b : ℕ) : a ≤ b + a.choose (b+1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : b ≤ a
    · have hpos := Nat.choose_pos h
      rw [Nat.choose_succ_succ']
      omega
    · omega

/-- Each matching set records where a message attains one designated
symbol, which can independently be chosen to be a mode at each label. -/
theorem modal_count {I J : Type*} (words : Finset I) (labels : Finset J)
    (agrees : I → Finset J) (b : ℕ)
    (inside : ∀ i ∈ words, agrees i ⊆ labels)
    (unique : ∀ i ∈ words, ∀ j ∈ words, ∀ s : Finset J,
      s ⊆ agrees i → s ⊆ agrees j → s.card = b+1 → i = j) :
    ∑ i ∈ words, (agrees i).card ≤ words.card * b + labels.card.choose (b+1) := by
  classical
  let sets := fun i => powersetCard (b+1) (agrees i)
  have disj : (words : Set I).PairwiseDisjoint sets := by
    intro i hi j hj ne
    refine Finset.disjoint_left.mpr ?_
    intro s si sj
    obtain ⟨si',hs⟩ := mem_powersetCard.mp si
    exact ne (unique i hi j hj s si' (mem_powersetCard.mp sj).1 hs)
  have sub : words.biUnion sets ⊆ powersetCard (b+1) labels := by
    intro s hs
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hs
    exact powersetCard_mono (inside i hi) mem
  calc
    _ ≤ ∑ i ∈ words, (b + (sets i).card) := by
      apply sum_le_sum
      intro i _
      simpa only [sets, card_powersetCard] using choose_line (agrees i).card b
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_biUnion disj]
      exact Nat.add_le_add_left ((card_le_card sub).trans (le_of_eq (card_powersetCard _ _))) _

/-- A supporting line for the probability of hitting with different
fibre predictions. The two lower bounds come from nonnegativity and
from bounding the masses of the individual symbols by the mode. -/
theorem local_overlap (s u c t : ℚ) (hs : s ≤ 1) (hu : 0 ≤ u) (mode : u ≤ 1)
    (nonneg : 0 ≤ c) (pairs : s * (s - u) ≤ c) (ht : 0 ≤ t) :
    2*t*s - t^2 - (2*t-t^2)*u ≤ c := by
  by_cases h : s ≤ u
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h),
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr mode)]
  have hu1 : u ≠ 1 := by linarith
  have he : (s-u)^2 ≤ c*(1-u) := by
    have a := mul_le_mul_of_nonneg_right pairs (sub_nonneg.mpr mode)
    have b := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge h))) (sub_nonneg.mpr hs)
    nlinarith
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (lt_of_le_of_ne mode hu1))
  nlinarith [sq_nonneg (s-u-t*(1-u))]

/-- If the total counts of hits and fibre modes are known, any
parameter in [0,1] gives a lower bound on the sum of collision masses. -/
theorem global_overlap {I : Type*} (sites : Finset I) (s u c : I → ℚ)
    (hits modes t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hit : hits ≤ ∑ i ∈ sites, s i) (modal : ∑ i ∈ sites, u i ≤ modes)
    (hs : ∀ i ∈ sites, s i ≤ 1)
    (hu : ∀ i ∈ sites, 0 ≤ u i ∧ u i ≤ 1)
    (nonneg : ∀ i ∈ sites, 0 ≤ c i)
    (pairs : ∀ i ∈ sites, s i * (s i - u i) ≤ c i) :
    2*t*hits - sites.card*t^2 - (2*t-t^2)*modes ≤ ∑ i ∈ sites, c i := by
  have a : 0 ≤ 2*t-t^2 := by nlinarith
  have b : 0 ≤ 2*t := by positivity
  calc
    _ ≤ 2*t*(∑ i ∈ sites, s i) - sites.card*t^2 - (2*t-t^2)*(∑ i ∈ sites, u i) :=
      sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hit b) (le_refl _))
        (mul_le_mul_of_nonneg_left modal a)
    _ = ∑ i ∈ sites, (2*t*s i - t^2 - (2*t-t^2)*u i) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum, mul_sum]
    _ ≤ _ := sum_le_sum (fun i hi => local_overlap _ _ _ _ (hs i hi) (hu i hi).1
      (hu i hi).2 (nonneg i hi) (pairs i hi) ht)

#print axioms choose_line
#print axioms modal_count
#print axioms local_overlap
#print axioms global_overlap
end ProximityGap.ListFibreModes
