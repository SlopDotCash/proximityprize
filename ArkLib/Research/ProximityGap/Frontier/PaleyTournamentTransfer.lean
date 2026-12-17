/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyTournamentSum

/-! # From one-sided induced cubic bounds to tournament rectangles -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive

variable {p : ℕ} [Fact p.Prime]

/-- The signed Paley sum on a rectangle. -/
def tournamentRect (S U : Finset (ZMod p)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ U, (paley i j : ℝ)

/-- The tournament rectangle changes sign on transposition. -/
theorem tournament_rect_skew (hp : p % 4 = 3) (S U : Finset (ZMod p)) :
    tournamentRect S U = -tournamentRect U S := by
  have h : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    simp
  unfold tournamentRect
  rw [sum_comm]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold paley
  rw [show i-j = -1 * (j-i) by ring, map_mul, h, neg_one_mul, Int.cast_neg]

/-- Split a rectangle into two sums of restricted rows. -/
theorem tournament_rect_split (hp : p % 4 = 3) (A B : Finset (ZMod p)) :
    tournamentRect A B = tournamentRect A (A ∪ B) + tournamentRect (A \ B) A := by
  have hd : (A ∪ B) \ B = A \ B := by
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
  have e : tournamentRect A (A ∪ B) = tournamentRect A (A \ B) + tournamentRect A B := by
    unfold tournamentRect
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := sum_sdiff (show B ⊆ A ∪ B from subset_union_right)
      (f := fun j => (paley i j : ℝ))
    rw [hd] at h
    exact h.symm
  rw [e, tournament_rect_skew hp (A \ B) A]
  ring

private theorem row_subset_bound (hp : p % 4 = 3) {K : ℝ} (hk : 0 ≤ K)
    {S U : Finset (ZMod p)} (hs : S ⊆ U)
    (hu : (∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k) ≤ K * (U.card : ℝ)^2)
    {N : ℝ} (hn : (U.card : ℝ) ≤ N) :
    tournamentRect S U ^ 2 ≤ (K+1)*N^3 := by
  rw [tournament_sum hp] at hu
  let r := fun i => ∑ j ∈ U, (paley i j : ℝ)
  have hrow : (∑ i ∈ U, (r i)^2) ≤ (K+1)*(U.card : ℝ)^2 := by
    dsimp only [r]
    linarith only [hu, mul_nonneg hk (sq_nonneg (U.card : ℝ)),
      show 0 ≤ (U.card : ℝ) by positivity]
  have hS : (S.card : ℝ) ≤ N :=
    le_trans (by exact_mod_cast card_le_card hs : (S.card : ℝ) ≤ U.card) hn
  have hN : 0 ≤ N := le_trans (by positivity : 0 ≤ (U.card : ℝ)) hn
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) r
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  calc
    tournamentRect S U ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (r i)^2 := hcs
    _ ≤ N * ∑ i ∈ U, (r i)^2 := mul_le_mul hS
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)) hN
    _ ≤ N * ((K+1) * N^2) := mul_le_mul_of_nonneg_left (hrow.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2)
        (by positivity))) hN
    _ = _ := by ring

/-- A one-sided quadratic bound on induced tournament residues controls every
rectangle, including overlapping sets. Only the union and A itself are needed. -/
theorem tournament_transfer (hp : p % 4 = 3) (A B : Finset (ZMod p))
    (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ U ⊆ A ∪ B, (∑ i ∈ U, ∑ j ∈ U, ∑ k ∈ U, residue i j k) ≤
      K * (U.card : ℝ)^2) :
    |∑ i ∈ A, ∑ j ∈ B, (paley i j : ℝ)|^2 ≤
      4 * (K+1) * ((A.card : ℝ) + (B.card : ℝ))^3 := by
  have hn : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast card_union_le A B
  have ha : (A.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) :=
    le_add_of_nonneg_right (by positivity)
  have h₁ := row_subset_bound hp hk (S:=A) subset_union_left (h (A ∪ B) Subset.rfl) hn
  have h₂ := row_subset_bound hp hk (S:=A \ B) sdiff_subset (h A subset_union_left) ha
  change |tournamentRect A B|^2 ≤ _
  rw [sq_abs, tournament_rect_split hp]
  linarith only [h₁,h₂,sq_nonneg (tournamentRect A (A ∪ B) - tournamentRect (A \ B) A)]

#print axioms tournament_transfer
end ProximityGap.PaleyInducedCubic
