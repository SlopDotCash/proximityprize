/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Detecting a biased cut using one small set of distinct labels

The input matrix can be the Paley kernel multiplied by the sign of the cut.
The first threshold uses only the generating columns. The second uses all
the selected rows and excludes the generators.
-/

noncomputable section
namespace ProximityGap.PaleyThresholdCompression
open Finset
variable {I J : Type*}

/-- Average on a set of columns. -/
def avg (B : Finset J) (f : J → ℝ) : ℝ := (∑ j ∈ B, f j) / B.card

private theorem avg_mul {B : Finset J} (hb : B.Nonempty) (f : J → ℝ) :
    avg B f * B.card = ∑ j ∈ B, f j := by
  have h : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  exact div_mul_cancel₀ _ h.ne'

private theorem avg_abs_le {B : Finset J} (hb : B.Nonempty)
    {f : J → ℝ} (hf : ∀ j, |f j| ≤ 1) : |avg B f| ≤ 1 := by
  have h : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  apply le_of_mul_le_mul_right _ h
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, avg_mul hb]
  exact (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (fun j (_ : j ∈ B) => hf j)).trans_eq (by simp)

private theorem heavy [DecidableEq I] (A H : Finset I) (f : I → ℝ)
    (a L : ℝ) (ha : 0 ≤ a) (hf : ∀ i ∈ A, f i ≤ L)
    (h : ∀ i ∈ A, a < f i → i ∈ H) :
    (∑ i ∈ A, f i) ≤ A.card * a + (A ∩ H).card * L := by
  calc
    _ ≤ ∑ i ∈ A, (a + if i ∈ H then L else 0) := by
      refine sum_le_sum fun i hi => ?_
      split_ifs with hm
      · exact (hf i hi).trans (le_add_of_nonneg_left ha)
      · rw [add_zero]
        exact le_of_not_gt fun hg => hm (h i hi hg)
    _ = _ := by rw [sum_add_distrib, sum_ite_mem]; simp

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Rows selected by the sample. -/
def rows (K : I → J → ℝ) (δ : ℝ) (T : Finset J) : Finset I :=
  univ.filter fun i => 5 * δ / 8 ≤ avg T (K i)

/-- Columns selected by the row set, excluding all generating columns. -/
def cols (K : I → J → ℝ) (δ : ℝ) (T : Finset J) : Finset J :=
  (univ.filter fun j =>
    δ / 4 * (rows K δ T).card ≤ ∑ i ∈ rows K δ T, K i j) \ T

omit [DecidableEq I] in
/-- Every selected column outside the sample has genuine bias. -/
theorem col_bias (K : I → J → ℝ) (δ : ℝ) (T : Finset J) (j : J)
    (hj : j ∈ cols K δ T) :
    j ∉ T ∧ δ / 4 * (rows K δ T).card ≤ ∑ i ∈ rows K δ T, K i j :=
  ⟨(mem_sdiff.mp hj).2, (mem_filter.mp (mem_sdiff.mp hj).1).2⟩

/-- Any uniformly accurate sample captures a large part of each original side.
The sign of the discrepancy is incorporated into the matrix. -/
theorem capture_of_uniform {K : I → J → ℝ} {δ : ℝ} {A : Finset I} {B T : Finset J}
    (hk : ∀ i j, |K i j| ≤ 1) (hd : 0 < δ) (ha : A.Nonempty) (hb : B.Nonempty)
    (hbias : δ * A.card * B.card ≤ ∑ i ∈ A, ∑ j ∈ B, K i j)
    (hsmall : (T.card : ℝ) ≤ δ / 8 * B.card)
    (hgood : ∀ i, |avg T (K i) - avg B (K i)| ≤ δ / 8) :
    δ / 4 * A.card ≤ ((A ∩ rows K δ T).card : ℝ) ∧
    δ / 8 * B.card ≤ ((B ∩ cols K δ T).card : ℝ) := by
  let X := rows K δ T
  let Y := univ.filter fun j => δ / 4 * X.card ≤ ∑ i ∈ X, K i j
  have hb' : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have hm : δ * A.card ≤ ∑ i ∈ A, avg B (K i) := by
    apply le_of_mul_le_mul_right _ hb'
    rw [sum_mul]
    simpa only [avg_mul hb] using hbias
  have hx : δ / 4 * A.card ≤ ((A ∩ X).card : ℝ) := by
    have h := heavy A X (fun i => avg B (K i)) (3 * δ / 4) 1 (by positivity)
      (fun i _ => (le_abs_self _).trans (avg_abs_le hb (hk i))) (by
        intro i _ hi
        exact mem_filter.mpr ⟨mem_univ _, by linarith only [(abs_le.mp (hgood i)).1, hi]⟩)
    linarith only [hm, h]
  refine ⟨hx, ?_⟩
  have hxp : (0 : ℝ) < X.card := by
    have ha' : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
    have hi : (0 : ℝ) < (A ∩ X).card := lt_of_lt_of_le (by positivity) hx
    exact hi.trans_le (by exact_mod_cast card_le_card (inter_subset_right (s₁ := A) (s₂ := X)))
  have hl : (X.card : ℝ) * (δ / 2 * B.card) ≤ ∑ j ∈ B, ∑ i ∈ X, K i j := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [← avg_mul hb]
    apply mul_le_mul_of_nonneg_right _ hb'.le
    have hi' : 5 * δ / 8 ≤ avg T (K i) := (mem_filter.mp hi).2
    linarith only [hi', (abs_le.mp (hgood i)).2]
  have hu := heavy B Y (fun j => ∑ i ∈ X, K i j) (δ / 4 * X.card) X.card
    (by positivity) (by
      intro j _
      simpa using (sum_le_sum (s := X)
        (fun i _ => (le_abs_self (K i j)).trans (hk i j)))) (by
      intro j _ hj
      exact mem_filter.mpr ⟨mem_univ _, hj.le⟩)
  have hy : δ / 4 * B.card ≤ ((B ∩ Y).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hxp
    linarith only [hl, hu]
  have hsub : B ∩ Y ⊆ (B ∩ cols K δ T) ∪ T := by
    intro j hj
    by_cases hjt : j ∈ T
    · exact mem_union_right _ hjt
    · exact mem_union_left _ (mem_inter.mpr
        ⟨(mem_inter.mp hj).1, mem_sdiff.mpr ⟨(mem_inter.mp hj).2, hjt⟩⟩)
  have hcard : ((B ∩ Y).card : ℝ) ≤ ((B ∩ cols K δ T).card : ℝ) + T.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith only [hy, hsmall, hcard]

open Real

private def potential (z : ℝ) := exp z + exp (-z)

private theorem increment {w l : ℝ} (hl : 2 * l ≤ 1) (hw : |w| ≤ 2 * l) (z : ℝ) :
    potential (w + z) ≤ exp (4 * l^2) * potential z + w * (exp z - exp (-z)) := by
  have hw2 : w^2 ≤ 4 * l^2 := by
    nlinarith only [sq_le_sq.mpr (hw.trans (le_abs_self _))]
  have up : exp w ≤ exp (4 * l^2) + w := by
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hw.trans hl))).2,
      hw2, Real.add_one_le_exp (4 * l^2)]
  have down : exp (-w) ≤ exp (4 * l^2) - w := by
    have h : |-w| ≤ 1 := by rw [abs_neg]; exact hw.trans hl
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2,
      hw2, Real.add_one_le_exp (4 * l^2)]
  unfold potential
  rw [neg_add, exp_add, exp_add]
  linarith only [mul_le_mul_of_nonneg_right up (exp_pos z).le,
    mul_le_mul_of_nonneg_right down (exp_pos (-z)).le]

private theorem drift (z : ℝ) : -z * (exp z - exp (-z)) ≤ 0 := by
  rcases le_total z 0 with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))

omit [Fintype J] in
private theorem one_row {B T : Finset J} (hT : T ⊆ B)
    {l : ℝ} (hl : 2 * l ≤ 1) (w : J → ℝ)
    (hw : ∀ j, |w j| ≤ 2 * l) (hz : ∑ j ∈ B, w j = 0) :
    (∑ j ∈ B \ T, potential (∑ k ∈ insert j T, w k)) ≤
    ∑ _j ∈ B \ T, exp (4*l^2) * potential (∑ k ∈ T, w k) := by
  let z := ∑ k ∈ T, w k
  have hr : ∑ j ∈ B \ T, w j = -z := by
    apply eq_neg_of_add_eq_zero_left
    exact (sum_sdiff hT).trans hz
  calc
    _ ≤ ∑ j ∈ B \ T, (exp (4*l^2) * potential z + w j * (exp z - exp (-z))) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_insert (mem_sdiff.mp hj).2]
      exact increment hl (hw j) z
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_of_nonpos_right
      rw [← sum_mul, hr]
      exact drift z

private def total (w : I → J → ℝ) (T : Finset J) :=
  ∑ i : I, potential (∑ j ∈ T, w i j)

omit [Fintype J] [DecidableEq I] in
private theorem greedy {B : Finset J} {l : ℝ} (hl : 2 * l ≤ 1) (w : I → J → ℝ)
    (hw : ∀ i j, |w i j| ≤ 2 * l) (hz : ∀ i, ∑ j ∈ B, w i j = 0)
    (t : ℕ) (ht : t ≤ B.card) :
    ∃ T ⊆ B, T.card = t ∧
      total w T ≤ exp (t * (4*l^2)) * (2 * Fintype.card I) := by
  induction t with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, ?_⟩
    simp [total, potential, two_mul, mul_two]
  | succ t ih =>
    obtain ⟨T, hT, htT, hpot⟩ := ih (Nat.le_of_succ_le ht)
    have hne : (B \ T).Nonempty := sdiff_nonempty_of_card_lt_card (by rw [htT]; exact ht)
    have hstep : (∑ j ∈ B \ T, total w (insert j T)) ≤
        ∑ _j ∈ B \ T, exp (4*l^2) * total w T := by
      unfold total
      simp_rw [mul_sum]
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_le_sum fun i _ => one_row hT hl (w i) (hw i) (hz i)
    obtain ⟨j, hj, hjle⟩ := exists_le_of_sum_le hne hstep
    refine ⟨insert j T, insert_subset (mem_sdiff.mp hj).1 hT,
      by rw [card_insert_of_notMem (mem_sdiff.mp hj).2, htT], hjle.trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, exp_add,
      mul_comm (exp ((t : ℝ) * (4*l^2))) (exp (4*l^2)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hpot (exp_pos _).le

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem bound_component (w : I → J → ℝ) (T : Finset J) (i : I) :
    exp |∑ j ∈ T, w i j| ≤ total w T := by
  let z := ∑ j ∈ T, w i j
  have hz : exp |z| ≤ potential z := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (exp_pos _).le
  exact hz.trans (single_le_sum
    (f := fun k => potential (∑ j ∈ T, w k j))
    (fun k _ => add_nonneg (exp_pos _).le (exp_pos _).le) (mem_univ i))

omit [Fintype J] [DecidableEq I] in
/-- A uniform approximating sample without replacement. The sample is obtained
by minimizing a two-sided exponential potential one column at a time. -/
theorem exists_uniform {K : I → J → ℝ} {δ : ℝ} {B : Finset J}
    (hk : ∀ i j, |K i j| ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) (hb : B.Nonempty)
    (t : ℕ) (ht : 0 < t) (htb : t ≤ B.card)
    (hcost : 1024 * Real.log (2 * Fintype.card I) ≤ t * δ^2) :
    ∃ T ⊆ B, T.card = t ∧ ∀ i, |avg T (K i) - avg B (K i)| ≤ δ / 8 := by
  let l := δ / 64
  have hl : 0 < l := by unfold l; positivity
  let w := fun i j => l * (K i j - avg B (K i))
  have hw : ∀ i j, |w i j| ≤ 2 * l := by
    intro i j
    unfold w
    rw [abs_mul, abs_of_pos hl, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hl.le
    exact (abs_sub _ _).trans (by linarith only [hk i j, avg_abs_le hb (hk i)])
  have hz : ∀ i, ∑ j ∈ B, w i j = 0 := by
    intro i
    unfold w
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_comm (B.card : ℝ), avg_mul hb, sub_self, mul_zero]
  obtain ⟨T, hT, hcard, hpot⟩ := greedy (l := l) (by unfold l; linarith) w hw hz t htb
  refine ⟨T, hT, hcard, fun i => ?_⟩
  have htn : T.Nonempty := card_pos.mp (by rw [hcard]; exact ht)
  have he : |∑ j ∈ T, w i j| ≤ (t : ℝ) * (4*l^2) + Real.log (2 * Fintype.card I) := by
    apply Real.exp_le_exp.mp
    rw [exp_add]
    exact (bound_component w T i).trans (hpot.trans
      (mul_le_mul_of_nonneg_left (Real.le_exp_log _) (exp_pos _).le))
  have hs : ∑ j ∈ T, w i j = l * (avg T (K i) - avg B (K i)) * t := by
    unfold w
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← avg_mul htn, hcard]
    ring
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [hs, abs_mul, abs_mul, abs_of_pos hl, abs_of_pos ht'] at he
  apply le_of_mul_le_mul_left _ (mul_pos hl ht')
  unfold l at he ⊢
  linarith only [he, hcost]

/-- A biased rectangle forces simultaneous largeness of two deterministic
threshold sets described by one sample of distinct generators. -/
theorem exists_capture {K : I → J → ℝ} {δ : ℝ} {A : Finset I} {B : Finset J}
    (hk : ∀ i j, |K i j| ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hbias : δ * A.card * B.card ≤ ∑ i ∈ A, ∑ j ∈ B, K i j)
    (t : ℕ) (ht : 0 < t) (hsmall : (t : ℝ) ≤ δ / 8 * B.card)
    (hcost : 1024 * Real.log (2 * Fintype.card I) ≤ t * δ^2) :
    ∃ T ⊆ B, T.card = t ∧
      δ / 4 * A.card ≤ ((A ∩ rows K δ T).card : ℝ) ∧
      δ / 8 * B.card ≤ ((B ∩ cols K δ T).card : ℝ) := by
  have htb : (t : ℝ) ≤ B.card :=
    hsmall.trans (mul_le_of_le_one_left (by positivity) (by linarith only [hd']))
  obtain ⟨T, hT, hc, hg⟩ := exists_uniform hk hd hd' hb t ht (by exact_mod_cast htb) hcost
  exact ⟨T, hT, hc, capture_of_uniform hk hd ha hb hbias (by rwa [hc]) hg⟩

end ProximityGap.PaleyThresholdCompression
