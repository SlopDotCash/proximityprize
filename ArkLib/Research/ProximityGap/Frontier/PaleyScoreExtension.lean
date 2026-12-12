/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyGraphGain
import ArkLib.Research.ProximityGap.Frontier.PaleyDistinctTournament
import ArkLib.Research.ProximityGap.Frontier.PaleyScoreSampling

/-! # Extending small graph sets while preserving the corrected cubic sum -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
variable {p : ℕ} [Fact p.Prime]

open ProximityGap.PaleyDistinctTournament
open ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

private theorem complete (hp : p%4=1) (i j : ZMod p) :
    (∑ k, residue i j k) = ((p : ℝ)-3)/2 * (paley i j : ℝ) := by
  by_cases he : i = j
  · subst j; simp [residue,paley]
  have h (k : ZMod p) : residue i j k = (vote i j k : ℝ) := by
    by_cases h₁ : k = i
    · subst k; simp [residue,vote]
    by_cases h₂ : k = j
    · subst k; simp [residue,vote]
    simp [residue,vote,hp,he,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  rw [sum_congr rfl (fun k _ => h k)]
  have hh := congrArg (Int.cast (R := ℝ)) (vote_sum hp he)
  push_cast at hh
  linarith only [hh]

private theorem zero_column (hp : p%4=1) (i : ZMod p) :
    (∑ x, (paley x i : ℝ)) = 0 := by
  have h : ∑ x, paley x i = 0 := by
    unfold paley
    refine Eq.trans ((Equiv.subRight i).bijective.sum_comp (quadraticChar (ZMod p))) ?_
    exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  rw [← Int.cast_sum,h,Int.cast_zero]

private theorem add_score (X : Finset (ZMod p)) (x : ZMod p) (hx : x ∉ X) :
    score (insert x X) = score X + 3*(∑ i ∈ X, ∑ j ∈ X, residue i j x) := by
  have a (i : ZMod p) : residue i x x = 0 := by simp [residue]
  have b (i : ZMod p) : residue x i x = 0 := by simp [residue]
  have c (i : ZMod p) : residue x x i = 0 := by simp [residue]
  have d : (∑ i ∈ X, ∑ j ∈ X, residue x i j) = ∑ i ∈ X, ∑ j ∈ X, residue i j x :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => residue_rotate _ _ _
  have e : (∑ i ∈ X, ∑ j ∈ X, residue i x j) = ∑ i ∈ X, ∑ j ∈ X, residue x i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => residue_rotate _ _ _
  unfold score
  simp only [sum_insert hx, sum_add_distrib, a, b, c, sum_const_zero, zero_add]
  rw [e,d]
  ring

private theorem add_internal (hp : p%4=1) (X : Finset (ZMod p)) (x : ZMod p) (hx : x ∉ X) :
    internal (insert x X) = internal X + 2*(∑ j ∈ X, (paley x j : ℝ)) := by
  have h (i : ZMod p) : paley i x = paley x i := graph_symmetric hp i x
  have hz : paley x x = 0 := by simp [paley]
  unfold internal
  simp only [sum_insert hx, sum_add_distrib, hz, Int.cast_zero, zero_add]
  rw [sum_congr (s₁ := X) (s₂ := X) rfl (fun i _ => congrArg (Int.cast (R := ℝ)) (h i))]
  ring

/-- The cubic score plus the degree-two correction for a target size L,
cleared of its common denominator. -/
def corrected (L : ℕ) (X : Finset (ZMod p)) : ℝ :=
  ((p : ℝ)-L-2)*score X + 3*(((p : ℝ)-3)/2)*((L : ℝ)-X.card)*internal X

theorem outside_size (X : Finset (ZMod p)) :
    ((univ \ X).card : ℝ) = (p : ℝ) - X.card := by
  have he := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ, ZMod.card] at he
  exact eq_sub_of_add_eq (by exact_mod_cast he)

/-- Averaging one-point extensions multiplies the corrected score by the
same factor as the probability of missing three distinguished points. -/
theorem corrected_step (hp : p%4=1) (L : ℕ) (X : Finset (ZMod p)) :
    (∑ x ∈ univ \ X, corrected L (insert x X)) =
      ((p : ℝ)-X.card-3)*corrected L X := by
  let f (x : ZMod p) := ∑ i ∈ X, ∑ j ∈ X, residue i j x
  let g (x : ZMod p) := ∑ i ∈ X, (paley x i : ℝ)
  have hf : (∑ x ∈ univ \ X, f x) = ((p : ℝ)-3)/2 * internal X - score X := by
    apply eq_sub_of_add_eq
    have ht : (∑ x ∈ X, f x) = score X := by
      unfold f score
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [← ht, sum_sdiff (subset_univ X)]
    unfold f internal
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun j _ => complete hp i j
  have hg : (∑ x ∈ univ \ X, g x) = -internal X := by
    apply eq_neg_of_add_eq_zero_left
    change (∑ x ∈ univ \ X, g x) + (∑ x ∈ X, g x) = 0
    rw [sum_sdiff (subset_univ X)]
    unfold g
    rw [sum_comm]
    exact sum_eq_zero fun i _ => zero_column hp i
  have he (x : ZMod p) (hx : x ∈ univ \ X) :
      corrected L (insert x X) = ((p : ℝ)-L-2)*(score X + 3*f x) +
        3*(((p : ℝ)-3)/2)*((L : ℝ)-(X.card+1 : ℝ))*(internal X + 2*g x) := by
    have h := (mem_sdiff.mp hx).2
    unfold corrected
    rw [add_internal hp X x h,add_score X x h,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
  rw [sum_congr rfl he]
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, outside_size, hf, hg]
  unfold corrected
  ring

#print axioms corrected_step
end ProximityGap.PaleyInducedCubic
