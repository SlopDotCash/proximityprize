/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyTournamentTransfer
import ArkLib.Research.ProximityGap.Frontier.PaleyScoreSampling

import Mathlib.Analysis.Real.Sqrt

/-! # A fixed-size one-sided cycle test for arbitrary tournament rectangles -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
variable {p : ℕ} [Fact p.Prime]

private theorem half_rows (hp : p%4=3) {S X : Finset (ZMod p)} (hs : S ⊆ X) :
    (2*tournamentRect S X)^2 ≤
      (X.card : ℝ)*(∑ i ∈ X, (∑ j ∈ X, (paley i j : ℝ))^2) := by
  let r (i : ZMod p) := ∑ j ∈ X, (paley i j : ℝ)
  let w (i : ZMod p) : ℝ := if i ∈ S then 1 else -1
  have hz : (∑ i ∈ X, r i) = 0 := by
    change tournamentRect X X = 0
    linarith only [tournament_rect_skew hp X X]
  have hn : (∑ i ∈ X, (w i)^2) = X.card := by
    have he (i : ZMod p) : (w i)^2 = 1 := by unfold w; split <;> norm_num
    simp [he]
  have he : (∑ i ∈ X, w i*r i) = 2*tournamentRect S X := by
    have h (i : ZMod p) : w i*r i = 2*(if i ∈ S then r i else 0) - r i := by
      unfold w; split <;> ring
    have hf : X.filter (· ∈ S) = S := by
      ext i
      exact mem_filter.trans ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩
    simp only [h,sum_sub_distrib,← mul_sum,← sum_filter,hf,hz,sub_zero]
    rfl
  have hcs := sum_mul_sq_le_sq_mul_sq X w r
  rw [hn,he] at hcs
  exact hcs

private theorem rows_of_score (hp : p%4=3) {L : ℕ} (hl : 3 ≤ L)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ W : Finset (ZMod p), W.card = L → score W ≤ ε*triples L)
    {S X : Finset (ZMod p)} (hs : S ⊆ X) (hx : L ≤ X.card) :
    |tournamentRect S X| ≤ Real.sqrt (ε/3+1/L)*(X.card : ℝ)^2/2 := by
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn : (L:ℝ) ≤ X.card := by exact_mod_cast hx
  have hn' : (2:ℝ) ≤ X.card := by exact_mod_cast (show 2 ≤ X.card by omega)
  have h1 : score X ≤ ε*(X.card : ℝ)^3 := by
    have hh := score_larger hl (s:=1) (ε:=ε) (fun W hw => by simpa using h W hw) X hx
    rw [one_mul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ he)
    unfold triples
    nlinarith only [hn']
  unfold score at h1
  rw [tournament_sum hp] at h1
  have hi : (1:ℝ) ≤ 1/L*X.card := by
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div hL).mpr hn
  have hb : (∑ i ∈ X, (∑ j ∈ X, (paley i j : ℝ))^2) ≤
      (ε/3+1/L)*(X.card : ℝ)^3 := by
    linarith only [h1,hn',mul_le_mul_of_nonneg_right hi (sq_nonneg (X.card : ℝ))]
  have hc := (half_rows hp hs).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have hsq : |tournamentRect S X|^2 ≤ (Real.sqrt (ε/3+1/L)*(X.card : ℝ)^2/2)^2 := by
    rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hc]
  exact le_of_sq_le_sq hsq (by positivity)

/-- A one-sided bound at size L controls every rectangle of minimum side L.
The only loss under the square root besides the cycle deficit is 1/L. -/
theorem tournament_one_size (hp : p%4=3) {L : ℕ} (hl : 3 ≤ L)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ W : Finset (ZMod p), W.card = L → score W ≤ ε*triples L)
    (A B : Finset (ZMod p)) (ha : L ≤ A.card) (hb : L ≤ B.card) :
    |∑ i ∈ A, ∑ j ∈ B, (paley i j : ℝ)| ≤
      (5/2*Real.sqrt (ε/3+1/L))*A.card*B.card := by
  refine sample_both (by omega : 1 ≤ L) ?_ A B ha hb
  intro X Y hx hy
  have hu := rows_of_score hp hl he h (S:=X) (X:=X ∪ Y) subset_union_left
    (hx.ge.trans (card_le_card subset_union_left))
  have hx' := rows_of_score hp hl he h (S:=X \ Y) sdiff_subset hx.ge
  have hn : ((X ∪ Y).card : ℝ) ≤ 2*L := by
    exact_mod_cast (show (X ∪ Y).card ≤ 2*L by have := card_union_le X Y; omega)
  have hb' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2)
    (Real.sqrt_nonneg (ε/3+1/L))
  rw [hx] at hx'
  change |tournamentRect X Y| ≤ _
  rw [tournament_rect_split hp]
  apply (abs_add_le _ _).trans
  linarith only [hu,hx',hb']

#print axioms tournament_one_size
end ProximityGap.PaleyInducedCubic
