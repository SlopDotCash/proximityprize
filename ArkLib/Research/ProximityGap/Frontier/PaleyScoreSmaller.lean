/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyScoreExtension

/-! # Bounding the cubic score on extensions by induction on the missing size -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
variable {p : ℕ} [Fact p.Prime]

/-- The normalized count is never larger than the cube when the size is at least two. -/
theorem triples_le_cube {n : ℝ} (hn : 2 ≤ n) : triples n ≤ n^3 := by
  unfold triples
  nlinarith only [hn]

/-- No denominators are needed. The affine majorant for the loss in the
downward recurrence works for all primes at least ten times the target size. -/
theorem score_smaller (hp : p%4=1) {L : ℕ} (hl : 3 ≤ L) (hP : 10*L ≤ p)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ W : Finset (ZMod p), W.card = L → |score W| ≤ ε*triples L)
    (X : Finset (ZMod p)) (hx : X.card ≤ L) :
    |corrected L X| ≤ 2*((p : ℝ)-L-2)*(ε*(L : ℝ)^3) := by
  have hL : (3:ℝ) ≤ L := by exact_mod_cast hl
  have hq : 10*(L:ℝ) ≤ p := by exact_mod_cast hP
  have hd : 0 < (p : ℝ)-L-2 := by linarith
  have hE : 0 ≤ ε*(L : ℝ)^3 := by positivity
  suffices |corrected L X| ≤ ((p : ℝ)-L-2+6*(L-X.card : ℝ))*(ε*(L : ℝ)^3) from
    this.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) X.card]) hE)
  generalize ht : L-X.card = t
  induction t generalizing X with
  | zero =>
    have hX : X.card = L := by omega
    unfold corrected
    rw [hX, sub_self, mul_zero, zero_mul, add_zero, mul_zero, add_zero,
      abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left ((h X hX).trans
      (mul_le_mul_of_nonneg_left (triples_le_cube (by linarith)) he)) hd.le
  | succ t ih =>
    have hn : (X.card : ℝ) ≤ L := by exact_mod_cast hx
    have hpos : 0 < (p : ℝ)-X.card-3 := by linarith
    have hh (x : ZMod p) (hmem : x ∈ univ \ X) :
        |corrected L (insert x X)| ≤
          ((p : ℝ)-L-2+6*((L : ℝ)-(X.card+1 : ℝ)))*(ε*(L : ℝ)^3) := by
      have hc := card_insert_of_notMem (mem_sdiff.mp hmem).2
      have hh' := ih (insert x X) (by omega) (by omega)
      rw [hc,Nat.cast_add,Nat.cast_one] at hh'
      exact hh'
    have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)
    rw [corrected_step hp, abs_mul, abs_of_pos hpos, sum_const,
        nsmul_eq_mul, outside_size] at hb
    apply (mul_le_mul_iff_right₀ hpos).mp
    apply hb.trans
    rw [← mul_assoc _ _ (ε*(L : ℝ)^3), ← mul_assoc _ _ (ε*(L : ℝ)^3)]
    apply mul_le_mul_of_nonneg_right _ hE
    linarith only [hq,hL,Nat.cast_nonneg (α:=ℝ) X.card]

#print axioms score_smaller
end ProximityGap.PaleyInducedCubic
