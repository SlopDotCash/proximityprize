/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyResidueWitness
import ArkLib.Research.ProximityGap.Frontier.PaleySliceSampling

/-! # Sampling the mod-eight statistic at one fixed size -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
variable {p : ℕ} [Fact p.Prime]

open ArkLib.ProximityGap.Frontier.PaleySliceSampling

/-- Ordered sum of the cubic scores. Repeated labels have weight zero. -/
def score (X : Finset (ZMod p)) : ℝ := ∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, residue i j k

/-- Real-valued count of the ordered distinct triples. -/
def triples (n : ℝ) : ℝ := n*(n-1)*(n-2)

private theorem erase_score (X : Finset (ZMod p)) (x : ZMod p) (hx : x ∈ X) :
    score (X.erase x) = score X - 3*(∑ i ∈ X, ∑ j ∈ X, residue i j x) := by
  have a (i : ZMod p) : residue i x x = 0 := by simp [residue]
  have b (i : ZMod p) : residue x i x = 0 := by simp [residue]
  have c (i : ZMod p) : residue x x i = 0 := by simp [residue]
  have d : (∑ i ∈ X, ∑ j ∈ X, residue x i j) = ∑ i ∈ X, ∑ j ∈ X, residue i j x :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => residue_rotate _ _ _
  have e : (∑ i ∈ X, ∑ j ∈ X, residue i x j) = ∑ i ∈ X, ∑ j ∈ X, residue x i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => residue_rotate _ _ _
  unfold score
  simp only [sum_erase_eq_sub hx, sum_sub_distrib, a, b, c, sum_const_zero, sub_zero]
  rw [e,d]
  ring

/-- Deleting a single point counts each distinct triple exactly n minus three times. -/
theorem sum_erase_score (X : Finset (ZMod p)) :
    (∑ x ∈ X, score (X.erase x)) = ((X.card : ℝ)-3)*score X := by
  rw [sum_congr rfl (erase_score X), sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have h : (∑ x ∈ X, ∑ i ∈ X, ∑ j ∈ X, residue i j x) = score X := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h]
  ring

/-- A one-sided estimate on a single size propagates to every larger set
with precisely the falling-factorial normalization. -/
theorem score_larger {L : ℕ} (hL : 3 ≤ L) {s ε : ℝ}
    (h : ∀ W : Finset (ZMod p), W.card = L → s*score W ≤ ε*triples L)
    (X : Finset (ZMod p)) (hx : L ≤ X.card) :
    s*score X ≤ ε*triples X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases hx.eq_or_lt with he|hl
    · rw [← he]; exact h X he.symm
    have hn : 3 < (X.card : ℝ) := by exact_mod_cast lt_of_le_of_lt hL hl
    have hstep (x : ZMod p) (hmem : x ∈ X) :
        s*score (X.erase x) ≤ ε*triples ((X.card : ℝ)-1) := by
      have hc := card_erase_of_mem hmem
      have hc' : ((X.erase x).card : ℝ) = (X.card : ℝ)-1 := by
        rw [hc, Nat.cast_sub (by omega : 1 ≤ X.card), Nat.cast_one]
      rw [← hc']
      exact ih _ (erase_ssubset hmem) (by omega)
    have hb := sum_le_sum hstep
    rw [← mul_sum, sum_erase_score, sum_const, nsmul_eq_mul] at hb
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hn)).mp
    unfold triples at *
    linarith only [hb]

/-- Independent sampling on both sides extends a bound for equal-sized
sets to arbitrary rectangles, including overlapping sets. -/
theorem sample_both {L : ℕ} (hl : 1 ≤ L) {C : ℝ}
    (h : ∀ X Y : Finset (ZMod p), X.card = L → Y.card = L →
      |∑ i ∈ X, ∑ j ∈ Y, (paley i j : ℝ)| ≤ C*(L : ℝ)^2)
    (A B : Finset (ZMod p)) (ha : L ≤ A.card) (hb : L ≤ B.card) :
    |∑ i ∈ A, ∑ j ∈ B, (paley i j : ℝ)| ≤ C*A.card*B.card := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hx (X : Finset (ZMod p)) (hX : X ∈ A.powersetCard L) :
      |∑ i ∈ X, ∑ j ∈ B, (paley i j : ℝ)| ≤ C*L*B.card := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [sum_comm]
    have e : C*L*B.card*L = B.card*(C*(L : ℝ)^2) := by ring
    rw [e]
    refine abs_sum_mul_card_sample _ B hl hb fun Y hY => ?_
    rw [sum_comm]
    exact h X Y (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hY).2
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [show C*A.card*B.card*L = A.card*(C*L*B.card) by ring]
  exact abs_sum_mul_card_sample _ A hl ha hx

#print axioms score_larger
#print axioms sample_both
end ProximityGap.PaleyInducedCubic
