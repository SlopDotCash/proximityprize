/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyGraphEnvelope

/-! # One-sided testing at a single size for Paley graphs -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
variable {p : ℕ} [Fact p.Prime]

open ArkLib.ProximityGap.Frontier.PaleySliceSampling
open ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

private theorem flip_residue (hp : p%4=1) {a : ZMod p} (ha : quadraticChar (ZMod p) a = -1)
    (hin : Function.Injective (fun x => a*x)) (i j k : ZMod p) :
    residue (a*i) (a*j) (a*k) = -residue i j k := by
  have e (x y : ZMod p) : (a*x = a*y) ↔ x = y := hin.eq_iff
  have h (x y : ZMod p) : paley (a*x) (a*y) = -paley x y := by
    unfold paley
    rw [← mul_sub,map_mul,ha,neg_one_mul]
  by_cases r : i=j ∨ j=k ∨ i=k
  · simp only [residue,e,r,ite_true,neg_zero]
  have hij : i ≠ j := fun he => r (.inl he)
  have hjk : j ≠ k := fun he => r (.inr (.inl he))
  have hik : i ≠ k := fun he => r (.inr (.inr he))
  have sign {x y : ZMod p} (hxy : x ≠ y) :
      paley x y = 1 ∨ paley x y = -1 := quadraticChar_dichotomy (sub_ne_zero.mpr hxy)
  simp only [residue,e,hij,hik,hjk,hp,or_self,ite_false,ite_true,
    cubic_mod_eight hp hij hik hjk,
    cubic_mod_eight hp (mt (e i j).mp hij) (mt (e i k).mp hik) (mt (e j k).mp hjk),h]
  rcases sign hij with b|b <;> rcases sign hik with c|c <;> rcases sign hjk with d|d <;>
    norm_num [b,c,d]

/-- Dilation by a nonsquare reverses the entire score and preserves size. -/
theorem graph_flip (hp : p%4=1) (W : Finset (ZMod p)) :
    ∃ U : Finset (ZMod p), U.card = W.card ∧ score U = -score W := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  let f : ZMod p ↪ ZMod p := ⟨(fun x => a*x),fun _ _ h => mul_left_cancel₀ hn h⟩
  refine ⟨W.map f,card_map _,?_⟩
  unfold score
  simp only [sum_map,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    flip_residue hp ha f.injective i j k

/-- For graph primes, a one-sided test on exactly L vertices controls all
rectangles with both sides of size at least L. There is no additive loss. -/
theorem graph_one_size (hp : p%4=1) {L : ℕ} (hl : 21 ≤ L) (hP : 10*L ≤ p)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ W : Finset (ZMod p), W.card = L → score W ≤ ε*triples L)
    (A B : Finset (ZMod p)) (ha : L ≤ A.card) (hb : L ≤ B.card) :
    |∑ i ∈ A, ∑ j ∈ B, (paley i j : ℝ)| ≤ 12*ε*A.card*B.card := by
  have h' (W : Finset (ZMod p)) (hw : W.card = L) : |score W| ≤ ε*triples L := by
    obtain ⟨U,hu,hs⟩ := graph_flip hp W
    exact abs_le.mpr ⟨by linarith only [hs,h U (hu.trans hw)],h W hw⟩
  refine sample_both (by omega : 1 ≤ L) ?_ A B ha hb
  intro X Y hx hy
  have hu := card_union_le X Y
  have h1 := card_le_card (show X \ Y ⊆ X from sdiff_subset)
  have h2 := card_le_card (show Y \ X ⊆ Y from sdiff_subset)
  have h3 := card_le_card (show X ∩ Y ⊆ X from inter_subset_left)
  have hf := graph_envelope hp hl hP he h'
  have ht := abs_le.mp (hf (X ∪ Y) (by omega))
  have hi := abs_le.mp (hf (X ∩ Y) (by omega))
  have hm := abs_le.mp (hf (X \ Y) (by omega))
  have hn := abs_le.mp (hf (Y \ X) (by omega))
  have hc : ((X ∪ Y).card : ℝ)+(X ∩ Y).card+(X \ Y).card+(Y \ X).card ≤ 4*L := by
    exact_mod_cast (show (X ∪ Y).card+(X ∩ Y).card+(X \ Y).card+(Y \ X).card ≤ 4*L by
      have := card_union_add_card_inter X Y; omega)
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*ε*L by positivity)
  have hy' : 2*(∑ i ∈ X, ∑ j ∈ Y, (paley i j : ℝ)) =
      internal (X ∪ Y) - internal (X \ Y) - internal (Y \ X) + internal (X ∩ Y) :=
    cut_polarization (fun i j => (paley i j : ℝ))
      (fun i j => by rw [graph_symmetric hp i j]) X Y
  rw [abs_le]
  constructor <;> linarith only [ht,hi,hm,hn,hc',hy']

#print axioms graph_flip
#print axioms graph_one_size
end ProximityGap.PaleyInducedCubic
