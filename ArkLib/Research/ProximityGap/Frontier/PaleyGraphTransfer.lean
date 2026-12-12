/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyGraphGain

/-!
# A graph discrepancy bound from the induced cubic sums

A quadratic bound with coefficient K on the single-set statistic of every
subset of the union gives a linear bound with coefficient K+3 on the
original rectangle. The two input sets can overlap.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
open ArkLib.ProximityGap.Frontier.R16LegendreCosetFace
variable {p : ℕ} [Fact p.Prime]

private theorem crude (W : Finset (ZMod p)) : |internal W| ≤ (W.card : ℝ)^2 := by
  have h (i j : ZMod p) : |(paley i j : ℝ)| ≤ 1 := by
    by_cases e : i = j
    · subst j; simp [paley]
    have hh : paley i j = 1 ∨ paley i j = -1 :=
      quadraticChar_dichotomy (sub_ne_zero.mpr e)
    rcases hh with r|r <;> norm_num [r]
  calc
    _ ≤ ∑ i ∈ W, ∑ j ∈ W, (1:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j)
    _ = _ := by simp [sq]

/-- It suffices to bound the induced statistic on subsets of the set in question. -/
theorem internal_of_cubic (hp : p % 4 = 1) (W : Finset (ZMod p)) (K : ℝ)
    (h : ∀ U ⊆ W, |∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k| ≤ K*(U.card : ℝ)^2) :
    |internal W| ≤ (K+3)*W.card := by
  by_cases hW : W = ∅
  · simp [hW,internal]
  let F (X : Finset (ZMod p)) := |internal X| / X.card
  let R := W.powerset.filter (fun X => X.Nonempty)
  have hw : W ∈ R := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,nonempty_iff_ne_empty.mpr hW⟩
  obtain ⟨X,hx,hmax⟩ := R.exists_max_image F ⟨W,hw⟩
  obtain ⟨hX,hne⟩ := mem_filter.mp hx
  have hsub := mem_powerset.mp hX
  have hn : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hc : 0 ≤ F X := by unfold F; positivity
  have he : |internal X| = F X * X.card := (div_mul_cancel₀ _ hn.ne').symm
  have hm (Y : Finset (ZMod p)) (hy : Y ⊆ X) : |internal Y| ≤ F X * Y.card := by
    by_cases hz : Y = ∅
    · simp [hz,internal]
    have hpos : 0 < (Y.card : ℝ) := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    exact (div_le_iff₀ hpos).mp (hmax Y (mem_filter.mpr
      ⟨mem_powerset.mpr (hy.trans hsub),nonempty_iff_ne_empty.mpr hz⟩))
  have ht := (graph_gain hp X (F X) hc he hm).trans (h X hsub)
  have hc' : F X ≤ K+3 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
    have h0 := crude X
    rw [he] at ht h0
    linarith only [ht,h0]
  have hwpos : 0 < (W.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hW)
  exact (div_le_iff₀ hwpos).mp ((hmax W hw).trans hc')

private def cut (A B : Finset (ZMod p)) : ℝ := ∑ i ∈ A, ∑ j ∈ B, (paley i j : ℝ)

private theorem swap (hp : p%4=1) (A B : Finset (ZMod p)) : cut A B = cut B A := by
  have h : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    decide
  unfold cut
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold paley
  rw [show i-j = -1*(j-i) by ring,map_mul,h,one_mul]

private theorem polar (hp : p%4=1) (A B : Finset (ZMod p)) :
    2*cut A B = internal (A ∪ B) + internal (A ∩ B) -
      internal (A \ B) - internal (B \ A) := by
  let X := A \ B
  let Y := B \ A
  let T := A ∪ B
  let J := A ∩ B
  have u (Z) : cut T Z + cut J Z = cut A Z + cut B Z :=
    sum_union_inter
  have x (Z) : cut X Z + cut J Z = cut A Z := by
    have e : X = A \ J := by ext; simp [X,J] <;> tauto
    rw [e]
    exact sum_sdiff (show J ⊆ A from inter_subset_left)
  have y (Z) : cut Y Z + cut J Z = cut B Z := by
    have e : Y = B \ J := by ext; simp [Y,J] <;> tauto
    rw [e]
    exact sum_sdiff (show J ⊆ B from inter_subset_right)
  change 2*cut A B = cut T T + cut J J - cut X X - cut Y Y
  linarith only [u T,u A,u B,u J,x X,x A,x J,y Y,y B,y J,swap hp A T,swap hp B T,swap hp J T,
    swap hp A B,swap hp J A,swap hp J B,swap hp A X,swap hp J X,swap hp B Y,swap hp J Y]

/-- A single-set hypothesis implies discrepancy on arbitrary graph rectangles. -/
theorem graph_transfer (hp : p % 4 = 1) (A B : Finset (ZMod p)) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ U ⊆ A ∪ B, |∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k| ≤ K*(U.card : ℝ)^2) :
    |∑ i ∈ A, ∑ j ∈ B, (paley i j : ℝ)| ≤ (K+3)*((A.card : ℝ)+B.card) := by
  have H (W : Finset (ZMod p)) (hw : W ⊆ A ∪ B) :=
    internal_of_cubic hp W K fun U hu => h U (hu.trans hw)
  have ht := abs_le.mp (H _ Subset.rfl)
  have hj := abs_le.mp (H (A ∩ B) (inter_subset_left.trans subset_union_left))
  have hx := abs_le.mp (H (A \ B) (sdiff_subset.trans subset_union_left))
  have hy := abs_le.mp (H (B \ A) (sdiff_subset.trans subset_union_right))
  have hc : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + (B.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter A B
  have h₁ : ((A \ B).card : ℝ) ≤ A.card := by
    exact_mod_cast card_le_card (show A \ B ⊆ A from sdiff_subset)
  have h₂ : ((B \ A).card : ℝ) ≤ B.card := by
    exact_mod_cast card_le_card (show B \ A ⊆ B from sdiff_subset)
  have e := congrArg (fun z : ℝ => (K+3)*z) hc
  have e₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K+3 by linarith)
  have e₂ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K+3 by linarith)
  change |cut A B| ≤ _
  rw [abs_le]
  constructor <;> linarith only [polar hp A B,ht,hj,hx,hy,e,e₁,e₂]

#print axioms graph_transfer
end ProximityGap.PaleyInducedCubic
