/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/


import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Repeated differences from shared neighbours

Two applications of the same count suffice for the four-edge extraction.
First each good pair gives many representations over the translation set.
Next each difference in the extracted set has many representations over
the set of popular differences. This avoids choosing paths simultaneously.
-/

namespace ProximityGap.PaleyPopular

open Finset
open scoped Pointwise

variable {K : Type*} [AddCommGroup K] [DecidableEq K]

def pairs (T : Finset K) (d : K) : Finset (K × K) :=
  (T ×ˢ T).filter fun z => z.1 - z.2 = d

noncomputable def rich (T : Finset K) (t : ℝ) : Finset K :=
  (T - T).filter fun d => t ≤ ((pairs T d).card : ℝ)

theorem cost {T P : Finset K} {t : ℝ}
    (h : ∀ d ∈ P, t ≤ ((pairs T d).card : ℝ)) :
    P.card * t ≤ (T.card : ℝ)^2 := by
  have ha : ∑ d ∈ P, (pairs T d).card ≤ T.card * T.card := by
    unfold pairs
    rw [sum_card_fiberwise_eq_card_filter (T ×ˢ T) P (fun x => x.1-x.2)]
    exact (card_filter_le _ _).trans (card_product _ _).le
  calc
    _ = ∑ _d ∈ P, t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ P, ((pairs T d).card : ℝ) := sum_le_sum h
    _ ≤ _ := by rw [← Nat.cast_sum, sq]; exact_mod_cast ha

theorem from_shared {ι : Type*} {T : Finset K} {x y : K} {t : ℝ}
    (ht : 0 < t) (A : Finset ι) (f : ι → K) (hinj : Function.Injective f)
    (ha : t ≤ (A.card : ℝ)) (h : ∀ i ∈ A, x - f i ∈ T ∧ y - f i ∈ T) :
    x - y ∈ rich T t := by
  have hcard : A.card ≤ (pairs T (x-y)).card := by
    refine card_le_card_of_injOn (fun i => (x - f i, y - f i)) ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_product.mpr (h i hi), sub_sub_sub_cancel_right _ _ _⟩
    · intro i _ j _ he
      exact hinj (sub_right_inj.mp (show x - f i = x - f j from congrArg Prod.fst he))
  have hp : t ≤ ((pairs T (x-y)).card : ℝ) := ha.trans (by exact_mod_cast hcard)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (pairs T (x-y)).card by exact_mod_cast ht.trans_le hp)
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have hxy := mem_product.mp hz
  exact mem_filter.mpr ⟨he ▸ sub_mem_sub hxy.1 hxy.2, hp⟩

theorem four_edges {C S T : Finset K} {t : ℝ} (ht : 0 < t) (hs : 0 < S.card)
    (h : ∀ x ∈ C, ∀ y ∈ C, ∃ A : Finset K, S.card ≤ 2 * A.card ∧
      ∀ z ∈ A, x - z ∈ rich T t ∧ y - z ∈ rich T t) :
    (C - C).card * ((S.card : ℝ) / 2) * t^2 ≤ (T.card : ℝ)^4 := by
  have hp : 0 < (S.card : ℝ) / 2 := by positivity
  have hh : (C - C).card * ((S.card : ℝ) / 2) ≤ ((rich T t).card : ℝ)^2 := by
    apply cost
    intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
    obtain ⟨A,ha,hA⟩ := h x hx y hy
    have hb : (S.card : ℝ) / 2 ≤ A.card := by
      have hc : (S.card : ℝ) ≤ 2 * A.card := by exact_mod_cast ha
      linarith
    exact (mem_filter.mp (from_shared hp A id Function.injective_id hb hA)).2
  have hw : (rich T t).card * t ≤ (T.card : ℝ)^2 :=
    cost fun _ hd => (mem_filter.mp hd).2
  calc
    _ ≤ ((rich T t).card : ℝ)^2 * t^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = ((rich T t).card * t)^2 := (mul_pow _ _ _).symm
    _ ≤ ((T.card : ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) hw 2
    _ = _ := by ring

#print axioms from_shared
#print axioms four_edges

end ProximityGap.PaleyPopular
