/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyResidueWitness
import ArkLib.Research.ProximityGap.Frontier.PaleyDistinctTournament

/-! # The induced tournament score is a centered sum of squared row sums -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
open ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

variable {p : ℕ} [Fact p.Prime]

private theorem tournament_skew (hp : p % 4 = 3) (i j : ZMod p) :
    paley i j = -paley j i := by
  have h : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    simp
  unfold paley
  rw [show i-j = -1 * (j-i) by ring, map_mul, h, neg_one_mul]

private theorem tournament_diag (i : ZMod p) : paley i i = 0 := by simp [paley]

private theorem tournament_sign {i j : ZMod p} (h : i ≠ j) :
    paley i j = 1 ∨ paley i j = -1 := quadraticChar_dichotomy (sub_ne_zero.mpr h)

private def arm (i j k : ZMod p) : ℝ :=
  if j = k then 0 else (paley i j : ℝ) * (paley i k : ℝ)

private theorem tournament_point (hp : p % 4 = 3) (i j k : ZMod p) :
    residue i j k = arm i j k + arm j k i + arm k i j := by
  by_cases hij : i = j
  · subst j
    simp [residue,arm,tournament_diag]
  by_cases hik : i = k
  · subst k
    simp [residue,arm,tournament_diag]
  by_cases hjk : j = k
  · subst k
    simp [residue,arm,tournament_diag]
  have hc : ((p : ℤ) - 3 + cubic i j k) % 8 = 0 ↔
      paley k i = paley i j ∧ paley k j = -paley i j := by
    simpa only [PaleyDistinctTournament.cycle,hij,hik,hjk,ne_eq,not_false_eq_true,true_and]
      using PaleyDistinctTournament.cycle_iff (k:=k) hp hij
  have h1 : p % 4 ≠ 1 := by omega
  simp only [residue,arm,hij,hik,hjk,(Ne.symm hik),h1,or_self,ite_false,hc]
  rw [tournament_skew hp i k, tournament_skew hp j i, tournament_skew hp j k]
  rcases tournament_sign hij with a|a <;>
    rcases tournament_sign (Ne.symm hik) with b|b <;>
    rcases tournament_sign (Ne.symm hjk) with c|c <;> norm_num [a,b,c]

private theorem tournament_row (X : Finset (ZMod p)) (i : ZMod p) (hi : i ∈ X) :
    (∑ j ∈ X, ∑ k ∈ X, arm i j k) =
      (∑ j ∈ X, (paley i j : ℝ)) ^ 2 - ((X.card : ℝ) - 1) := by
  have sq (j : ZMod p) : (paley i j : ℝ) ^ 2 = 1 - (if i = j then 1 else 0 : ℝ) := by
    by_cases h : i = j
    · subst j
      simp [tournament_diag]
    rcases tournament_sign h with a|a <;> norm_num [a,h]
  have e (j k : ZMod p) : arm i j k = (paley i j : ℝ) * (paley i k : ℝ) -
      (if j = k then (paley i j : ℝ)^2 else 0) := by
    by_cases h : j = k
    · subst k
      simp [arm,pow_two]
    simp [arm,h]
  have inner (j : ZMod p) (hj : j ∈ X) : (∑ k ∈ X, arm i j k) =
      (paley i j : ℝ) * (∑ k ∈ X, (paley i k : ℝ)) - (paley i j : ℝ)^2 := by
    simp only [e,sum_sub_distrib,← mul_sum]
    simp [hj]
  rw [sum_congr rfl inner, sum_sub_distrib, ← sum_mul, ← pow_two]
  have hs : (∑ j ∈ X, (paley i j : ℝ)^2) = (X.card : ℝ) - 1 := by
    simp only [sq,sum_sub_distrib]
    simp [hi]
  rw [hs]

omit [Fact p.Prime] in
private theorem tournament_rotate (X : Finset (ZMod p)) (K : ZMod p → ZMod p → ZMod p → ℝ) :
    (∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, K j k i) =
      ∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, K i j k := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

/-- At tournament primes the induced cubic residue is determined by row sums. -/
theorem tournament_sum (hp : p % 4 = 3) (X : Finset (ZMod p)) :
    (∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, residue i j k) =
      3 * (∑ i ∈ X, (∑ j ∈ X, (paley i j : ℝ)) ^ 2) -
        3 * (X.card : ℝ) * ((X.card : ℝ) - 1) := by
  have second := tournament_rotate X arm
  have third := tournament_rotate X (fun i j k => arm j k i)
  simp only [tournament_point hp,sum_add_distrib]
  rw [third,second,sum_congr rfl (tournament_row X),sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

#print axioms tournament_sum
end ProximityGap.PaleyInducedCubic
