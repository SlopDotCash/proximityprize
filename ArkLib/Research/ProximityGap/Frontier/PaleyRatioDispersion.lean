/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyResidueWitness
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Positive one-set cubic scores on many affine ratio classes

The finite step takes a bound on the sum of squared ratio populations.
The prime-field incidence estimate supplying such a bound is separate.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyRatioDispersion
open Finset ProximityGap.PaleyInducedCubic

variable {p : ℕ} [Fact p.Prime]

/-- Ordered field triples. -/
abbrev Triple (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- Ordered triples of distinct members of the supplied set. -/
def triples (U : Finset (ZMod p)) : Finset (Triple p) :=
  (U ×ˢ (U ×ˢ U)).filter fun x => ¬(x.1=x.2.1 ∨ x.2.1=x.2.2 ∨ x.1=x.2.2)

/-- Normalize the first and third entries to zero and one. -/
def ratio (x : Triple p) : ZMod p := (x.1-x.2.1)/(x.1-x.2.2)

/-- Triple population at a given ratio. -/
def count (U : Finset (ZMod p)) (a : ZMod p) : ℝ :=
  ((triples U).filter fun x => ratio x = a).card

/-- Sum of the genuine cubic residue scores in this class. -/
def score (U : Finset (ZMod p)) (a : ZMod p) : ℝ :=
  ∑ x ∈ (triples U).filter (fun x => ratio x = a), residue x.1 x.2.1 x.2.2

/-- The ordered affine-ratio collision count. -/
def energy (U : Finset (ZMod p)) : ℝ := ∑ a, count U a ^ 2

/-- Classes whose conditional mean strictly exceeds the cutoff.
Empty classes do not contribute. -/
def good (U : Finset (ZMod p)) (c : ℝ) : Finset (ZMod p) :=
  univ.filter fun a => c * count U a < score U a

theorem total_count (U : Finset (ZMod p)) :
    ∑ a, count U a = ((triples U).card : ℝ) := by
  have hm : ∀ x ∈ triples U, ratio x ∈ (univ : Finset (ZMod p)) :=
    fun _ _ => mem_univ _
  simpa [count] using (sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)))

theorem total_score (U : Finset (ZMod p)) :
    ∑ a, score U a = ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k := by
  have hm : ∀ x ∈ triples U, ratio x ∈ (univ : Finset (ZMod p)) :=
    fun _ _ => mem_univ _
  unfold score
  rw [sum_fiberwise_of_maps_to hm (fun x => residue x.1 x.2.1 x.2.2)]
  unfold triples
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : i = j ∨ j = k ∨ i = k
  · simp [h, residue]
  · simp [h]

private theorem upper (U : Finset (ZMod p)) (a : ZMod p) :
    score U a ≤ count U a := by
  unfold score count
  let C := (triples U).filter fun x => ratio x = a
  calc
    _ ≤ ∑ _x ∈ C, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      unfold residue
      split_ifs <;> norm_num <;> split <;> norm_num
    _ = _ := by simp [C]

/-- An arbitrary collection of labels captures at most this much mass squared. -/
theorem mask_cost (U H : Finset (ZMod p)) :
    (∑ a ∈ H, count U a)^2 ≤ (H.card : ℝ) * energy U := by
  have he : (∑ a ∈ H, count U a ^ 2) ≤ energy U :=
    sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)
  exact (sq_sum_le_card_mul_sum_sq (s := H) (f := count U)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

/-- One-sided deletion of arbitrary ratio classes. -/
theorem delete (U H : Finset (ZMod p)) :
    (∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k) ≤
    (∑ a ∈ univ \ H, score U a) + ∑ a ∈ H, count U a := by
  rw [← total_score U, ← sum_sdiff (f := score U) (subset_univ H)]
  exact add_le_add le_rfl (sum_le_sum fun a _ => upper U a)

/-- A large positive score forces many ratio classes with positive bias. -/
theorem many_good (U : Finset (ZMod p)) {δ E : ℝ} (hd : 0 ≤ δ)
    (he : energy U ≤ E)
    (hb : δ * (triples U).card ≤ ∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k) :
    (δ / 2 * (triples U).card)^2 ≤ ((good U (δ/2)).card : ℝ) * E := by
  let H := good U (δ/2)
  have h : (∑ a, score U a) ≤
      (δ/2) * (triples U).card + ∑ a ∈ H, count U a := by
    calc
      _ ≤ ∑ a, (δ / 2 * count U a + if a ∈ H then count U a else 0) := by
        refine sum_le_sum fun a _ => ?_
        split_ifs with hm
        · exact (upper U a).trans (le_add_of_nonneg_left (by unfold count; positivity))
        · have hle : score U a ≤ δ / 2 * count U a :=
            le_of_not_gt fun hg => hm (mem_filter.mpr ⟨mem_univ _, hg⟩)
          rwa [add_zero]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, total_count, sum_ite_mem, univ_inter]
  rw [total_score] at h
  have hv : δ / 2 * (triples U).card ≤ ∑ a ∈ H, count U a := by
    linarith only [hb, h]
  exact (pow_le_pow_left₀ (by positivity) hv 2).trans ((mask_cost U H).trans
    (mul_le_mul_of_nonneg_left he (by positivity)))

end ProximityGap.PaleyRatioDispersion
