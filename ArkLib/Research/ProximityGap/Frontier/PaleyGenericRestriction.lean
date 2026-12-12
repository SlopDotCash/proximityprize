/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricting a biased rectangle while avoiding algebraic collisions

A predicate on the union of the selected sites may forbid up to b next choices at each
step. Greedy selection preserves the signed mean up to twice the forbidden fraction
on each side, even when the original sides overlap.
-/

namespace ProximityGap.PaleyGenericRestriction

open Finset

variable {α : Type*} [DecidableEq α]

/-- Outside a small exceptional set, each next site is fresh and preserves the predicate. -/
def Extendible (Good : Finset α → Prop) (k b : ℕ) : Prop :=
  ∀ S, Good S → S.card < k → ∃ D : Finset α, D.card ≤ b ∧
    ∀ x, x ∉ D → x ∉ S ∧ Good (insert x S)

omit [DecidableEq α] in
private theorem one_site (A D : Finset α) {b : ℕ} (hD : D.card ≤ b) (hb : b < A.card)
    (f : α → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, |f x| ≤ C) :
    ∃ x ∈ A, x ∉ D ∧ (∑ y ∈ A, f y) - 2*C*b ≤ A.card * f x := by
  classical
  have hne : (A \ D).Nonempty := by
    by_contra h
    have hsub : A ⊆ D := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
    have := card_le_card hsub
    omega
  obtain ⟨x, hx, hmax⟩ := exists_max_image (A \ D) f hne
  obtain ⟨hA, hout⟩ := mem_sdiff.mp hx
  refine ⟨x, hA, hout, ?_⟩
  have hsum : ∑ y ∈ A, (f y - f x) ≤ ∑ y ∈ A, if y ∈ D then 2*C else 0 := by
    refine sum_le_sum fun y hy => ?_
    split
    · have h₁ := (abs_le.mp (hf x hA)).1
      have h₂ := (abs_le.mp (hf y hy)).2
      linarith
    · next h => exact sub_nonpos.mpr (hmax y (mem_sdiff.mpr ⟨hy, h⟩))
  have hd : (A.filter fun y => y ∈ D).card ≤ b :=
    (card_le_card (show (A.filter fun y => y ∈ D) ⊆ D from
      fun _ h => (mem_filter.mp h).2)).trans hD
  have hbound := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd)
    (by linarith : 0 ≤ 2*C)
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  linarith

/-- Select one side subject to a pre-existing good set, keeping the sum close to its mean. -/
theorem select_side {Good : Finset α → Prop} {k b : ℕ} (h : Extendible Good k b)
    (A S : Finset α) (hS : Good S) (hb : b < A.card)
    (f : α → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, |f x| ≤ C)
    (m : ℕ) (hm : S.card + m ≤ k) :
    ∃ T ⊆ A, T.card = m ∧ Disjoint T S ∧ Good (T ∪ S) ∧
      (m : ℝ) * ((∑ y ∈ A, f y) - 2*C*b) ≤ A.card * ∑ y ∈ T, f y := by
  induction m with
  | zero => exact ⟨∅, by simp [hS]⟩
  | succ m ih =>
    obtain ⟨T, ht, hc, hd, hg, hv⟩ := ih (by omega)
    have hcard := card_union_le T S
    obtain ⟨D, hD, hnext⟩ := h (T ∪ S) hg (by omega)
    obtain ⟨x, hx, hout, hi⟩ := one_site A D hD hb f hC hf
    obtain ⟨hnew, hgood⟩ := hnext x hout
    obtain ⟨hxt, hxs⟩ := not_or.mp (mt mem_union.mpr hnew)
    refine ⟨insert x T, insert_subset hx ht, by rw [card_insert_of_notMem hxt, hc],
      disjoint_insert_left.mpr ⟨hxs, hd⟩, by rwa [insert_union], ?_⟩
    rw [sum_insert hxt, Nat.cast_succ]
    linarith

/-- Transfer any signed rectangle to a disjoint rectangle whose union is good.
The conclusion is cleared of denominators and is valid for any real bounded kernel. -/
theorem restrict_rectangle {Good : Finset α → Prop} {m b : ℕ}
    (h : Extendible Good (2 * m) b) (h₀ : Good ∅)
    (A B : Finset α) (ha : b < A.card) (hb : b < B.card)
    (K : α → α → ℝ) (hk : ∀ x ∈ A, ∀ y ∈ B, |K x y| ≤ 1) :
    ∃ U ⊆ A, ∃ V ⊆ B, U.card = m ∧ V.card = m ∧ Disjoint U V ∧ Good (U ∪ V) ∧
      (m : ℝ)^2 * ((∑ x ∈ A, ∑ y ∈ B, K x y) - 2*b*(A.card + (B.card : ℝ))) ≤
      A.card * (B.card : ℝ) * ∑ x ∈ U, ∑ y ∈ V, K x y := by
  have hrow (x : α) (hx : x ∈ A) : |∑ y ∈ B, K x y| ≤ (B.card : ℝ) := by
    have hs := (abs_sum_le_sum_abs (K x) B).trans
      (sum_le_sum (g := fun _ => (1 : ℝ)) (fun y hy => hk x hx y hy))
    simpa using hs
  obtain ⟨U, hu, huc, _, hgu, hs⟩ :=
    select_side h A ∅ h₀ ha (fun x => ∑ y ∈ B, K x y) (Nat.cast_nonneg _) hrow m (by simp; omega)
  rw [union_empty] at hgu
  have hcol (y : α) (hy : y ∈ B) : |∑ x ∈ U, K x y| ≤ (m : ℝ) := by
    have ht := (abs_sum_le_sum_abs (fun x => K x y) U).trans
      (sum_le_sum (g := fun _ => (1 : ℝ)) (fun x hx => hk x (hu hx) y hy))
    simpa [huc] using ht
  obtain ⟨V, hv, hvc, hd, hg, ht⟩ :=
    select_side h B U hgu hb (fun y => ∑ x ∈ U, K x y) (Nat.cast_nonneg _) hcol m (by omega)
  refine ⟨U, hu, V, hv, huc, hvc, hd.symm, by rwa [union_comm], ?_⟩
  rw [sum_comm, sum_comm (s := V)] at ht
  have h₁ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)
  have h₂ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) A.card)
  linarith only [h₁, h₂]

#print axioms select_side
#print axioms restrict_rectangle

end ProximityGap.PaleyGenericRestriction
