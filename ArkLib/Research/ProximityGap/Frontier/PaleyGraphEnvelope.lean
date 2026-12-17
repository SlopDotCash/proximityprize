/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyScoreSmaller

/-! # An affine bound on internal sums at sizes up to twice the test size -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
variable {p : ℕ} [Fact p.Prime]

private theorem bound_small {n L ε R t Q D W : ℝ}
    (hn : 0 ≤ n) (hl : 21 ≤ L) (hnl : n ≤ L) (he : 0 ≤ ε)
    (hr : 0 < R) (ht : R*(L-n) ≤ t)
    (hh : D = 2*(n-2)*Q - W)
    (hw : |W| ≤ 3*ε*L*n*(n-1+2*L))
    (hd : |R*D+t*Q| ≤ 2*R*(ε*L^3)) :
    |Q| ≤ 3*ε*L*(n+L) := by
  have hc : 0 < R*(n+L-4) := mul_pos hr (by linarith)
  have hT : R*(n+L-4) ≤ 2*R*(n-2)+t := by linarith only [ht]
  have hq : 0 < 2*R*(n-2)+t := hc.trans_le hT
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ ≤ (2*R*(n-2)+t)*|Q| := mul_le_mul_of_nonneg_right hT (abs_nonneg _)
    _ = |(R*D+t*Q)+R*W| := by rw [hh,← abs_of_pos hq,← abs_mul]; congr 1; ring
    _ ≤ |R*D+t*Q| + |R*W| := abs_add_le _ _
    _ ≤ 2*R*(ε*L^3) + R*(3*ε*L*n*(n-1+2*L)) := by
      rw [abs_mul R,abs_of_pos hr]
      exact add_le_add hd (mul_le_mul_of_nonneg_left hw hr.le)
    _ ≤ _ := by
      have ha : 0 ≤ L^2-9*n-12*L := by nlinarith only [hl,hnl,show 0 ≤ L by linarith]
      linarith only [mul_nonneg (mul_nonneg (mul_nonneg hr.le he) (show 0 ≤ L by linarith)) ha]

private theorem bound_large {n L ε Q D W : ℝ}
    (hl : 21 ≤ L) (hnl : L ≤ n) (hn : n ≤ 2*L) (he : 0 ≤ ε)
    (hh : D = 2*(n-2)*Q - W)
    (hw : |W| ≤ 3*ε*L*n*(n-1+2*L)) (hd : |D| ≤ ε*n^3) :
    |Q| ≤ 3*ε*L*(n+L) := by
  have hc : 0 < 2*(n-2) := by linarith
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ = |D+W| := by rw [hh, sub_add_cancel, abs_mul, abs_of_pos hc]
    _ ≤ |D|+|W| := abs_add_le _ _
    _ ≤ ε*n^3 + 3*ε*L*n*(n-1+2*L) := add_le_add hd hw
    _ ≤ _ := by
      have ha : 0 ≤ n^2-9*n-12*L := by
        have h21 : 21 ≤ n := hl.trans hnl
        nlinarith only [h21,hnl,show 0 ≤ n by linarith]
      have hb : 0 ≤ 2*L-n := by linarith
      have hL : 0 ≤ L := by linarith
      linarith only [mul_nonneg (mul_nonneg he hL) ha,
        mul_nonneg (mul_nonneg he hb) (sq_nonneg n)]

private theorem side_step (X : Finset (ZMod p)) {L M : ℝ} (hm : 0 ≤ M)
    (h : ∀ Y ⊂ X, |internal Y| ≤ M*(Y.card+L)) :
    |∑ i ∈ X, (internal (side X i 1) + internal (side X i (-1)))| ≤
      M*X.card*((X.card : ℝ)-1+2*L) := by
  have hi (i : ZMod p) (hx : i ∈ X) :
      |internal (side X i 1) + internal (side X i (-1))| ≤ M*((X.card : ℝ)-1+2*L) := by
    have hs (s : ℤ) (hz : s ≠ 0) : side X i s ⊂ X := by
      refine ⟨filter_subset _ _,fun ha => hz ?_⟩
      have ht := (mem_filter.mp (ha hx)).2
      simpa [paley] using ht.symm
    apply (abs_add_le _ _).trans
    have hp := h _ (hs 1 one_ne_zero)
    have hn := h _ (hs (-1) (by decide))
    linarith only [hp,hn,mul_le_mul_of_nonneg_left (graph_side_sizes X i hx) hm]
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hi)
  rw [sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

/-- A single test size controls *every* smaller set and sets up to twice
as large with no error term depending only on the minimum size. -/
theorem graph_envelope (hp : p%4=1) {L : ℕ} (hl : 21 ≤ L) (hP : 10*L ≤ p)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ W : Finset (ZMod p), W.card = L → |score W| ≤ ε*triples L)
    (X : Finset (ZMod p)) (hx : X.card ≤ 2*L) :
    |internal X| ≤ 3*ε*L*(X.card+(L : ℝ)) := by
  have hL : (21:ℝ) ≤ L := by exact_mod_cast hl
  have hl' : 3 ≤ L := by omega
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have hw := side_step (L:=L) X (show 0 ≤ 3*ε*L by positivity)
      (fun Y hy => ih Y hy ((card_le_card hy.1).trans hx))
    rcases le_total X.card L with hn|hn
    · have hq : 10*(L:ℝ) ≤ p := by exact_mod_cast hP
      have hn' : (X.card:ℝ) ≤ L := by exact_mod_cast hn
      have hh := score_smaller hp hl' hP he h X hn
      unfold corrected at hh
      exact bound_small (Nat.cast_nonneg _) hL hn' he (by linarith : 0 < (p:ℝ)-L-2)
        (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hn'))
        (graph_sum hp X) hw hh
    · have hb : |score X| ≤ ε*(X.card : ℝ)^3 := by
        refine le_trans (b := ε*triples X.card) ?_
          (mul_le_mul_of_nonneg_left (triples_le_cube
            (by exact_mod_cast (show 2 ≤ X.card by omega))) he)
        have hm := score_larger hl' (s:=-1) (ε:=ε)
          (fun W hW => by linarith only [(abs_le.mp (h W hW)).1]) X hn
        have hp' := score_larger hl' (s:=1) (ε:=ε)
          (fun W hW => by linarith only [(abs_le.mp (h W hW)).2]) X hn
        exact abs_le.mpr ⟨by linarith only [hm],by linarith only [hp']⟩
      exact bound_large hL (by exact_mod_cast hn) (by exact_mod_cast hx) he
        (graph_sum hp X) hw hb

#print axioms graph_envelope
end ProximityGap.PaleyInducedCubic
