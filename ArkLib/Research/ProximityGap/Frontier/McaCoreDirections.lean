/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaUniquePair
import Mathlib.Data.Fintype.Prod

/-! # Simultaneous challenges from projective discrepancies on joint cores

Avoid the kernels first, then normalize and avoid the differences.
The resulting two words give a genuine fold on each designated set,
with pairwise distinct finite challenges.
-/

set_option autoImplicit false
namespace ProximityGap.McaCoreDirections
open Finset McaUniquePair

variable {I X V F : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

/-- Fewer than the field size many nonzero forms have a common nonzero
test, without any dimension hypothesis on the space of inputs. -/
theorem avoid (L : I → V →ₗ[F] F) (S : Finset I)
    (nz : ∀ i ∈ S, ∃ u, L i u ≠ 0) (room : S.card < Fintype.card F) :
    ∃ v, ∀ i ∈ S, L i v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx⟩ := nz i (mem_insert_self _ _)
    obtain ⟨y,hy⟩ := ih (fun j hj => nz j (mem_insert_of_mem hj))
      (lt_of_le_of_lt (card_le_card (subset_insert _ _)) room)
    by_contra! bad
    have cover (a : F) : ∃ j : ↥(insert i S : Finset I), L j.val (y + a • x) = 0 := by
      obtain ⟨j,hj,hit⟩ := bad (y + a • x)
      exact ⟨⟨j,hj⟩,hit⟩
    choose f hit using cover
    have inj : Function.Injective f := by
      intro a b eq
      have A := hit a
      have B := hit b
      rw [← eq] at B
      simp only [map_add, map_smul, smul_eq_mul] at A B
      have prod : (a - b) * L (f a).val x = 0 := by linear_combination A - B
      rcases mul_eq_zero.mp prod with h | h
      · exact sub_eq_zero.mp h
      rcases mem_insert.mp (f a).property with h' | h'
      · exact (hx (h' ▸ h)).elim
      rw [h, mul_zero, add_zero] at A
      exact (hy _ h' A).elim
    have h := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe] at h
    omega

variable [Fintype I]

/-- Distinct projective forms give distinct finite challenges on one
common pair. Only the square of the number of requested challenges
needs to fit in the field. -/
theorem project (L : I → V →ₗ[F] F)
    (nz : ∀ i, ∃ u, L i u ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∀ t : F, ∃ u, L i u ≠ t * L j u)
    (room : Fintype.card I * Fintype.card I < Fintype.card F) :
    ∃ u v : V, ∃ t : I → F, Function.Injective t ∧ ∀ i, L i v ≠ 0 ∧
      L i u + t i * L i v = 0 := by
  classical
  have small : (univ : Finset I).card < Fintype.card F := by
    rw [card_univ]
    exact lt_of_le_of_lt (Nat.le_mul_self _) room
  obtain ⟨v,hv⟩ := avoid L univ (fun i _ => nz i) small
  have ne (i : I) := hv i (mem_univ _)
  let D (p : I × I) := L p.1 - (L p.1 v / L p.2 v) • L p.2
  let P := univ.filter fun p : I × I => p.1 ≠ p.2
  have hd (p : I × I) (hp : p ∈ P) : ∃ u, D p u ≠ 0 := by
    obtain ⟨u,h⟩ := distinct _ _ (mem_filter.mp hp).2 (L p.1 v / L p.2 v)
    exact ⟨u, sub_ne_zero.mpr h⟩
  have big : P.card < Fintype.card F := by
    apply lt_of_le_of_lt (card_le_univ _)
    rwa [Fintype.card_prod]
  obtain ⟨u,hu⟩ := avoid D P hd big
  let t (i : I) := -L i u / L i v
  have folds (i : I) : L i u + t i * L i v = 0 := by
    unfold t
    rw [div_mul_cancel₀ _ (ne i), add_neg_cancel]
  refine ⟨u,v,t,?_,fun i => ⟨ne i,folds i⟩⟩
  intro i j eq
  by_contra diff
  apply hu (i,j) (mem_filter.mpr ⟨mem_univ _,diff⟩)
  change L i u - L i v / L j v * L j u = 0
  have f := folds i
  rw [eq] at f
  field_simp [ne j]
  linear_combination L j v * f - L i v * folds j

/-- Each specified set extends a core that already fixes both codewords.
One genuine discrepancy rules out any joint explanation. -/
theorem realize (C : Submodule F (X → F)) (k : ℕ)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset X,
      k ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (T S : I → Finset X) (size : ∀ i, k ≤ (T i).card)
    (sub : ∀ i, T i ⊆ S i)
    (w : V → X → F) (P : I → V → X → F) (code : ∀ i u, P i u ∈ C)
    (core : ∀ i u, ∀ x ∈ T i, w u x = P i u x)
    (L : I → V →ₗ[F] F) (a : I → X → F)
    (fit : ∀ i u, ∀ x ∈ S i, w u x - P i u x = a i x * L i u)
    (extra : ∀ i, ∃ x ∈ S i, a i x ≠ 0)
    (nz : ∀ i, ∃ u, L i u ≠ 0)
    (distinct : ∀ i j, i ≠ j → ∀ t : F, ∃ u, L i u ≠ t * L j u)
    (room : Fintype.card I * Fintype.card I < Fintype.card F) :
    ∃ u v : V, ∃ t : I → F, Function.Injective t ∧
      ∀ i, ¬ Joint C (w u) (w v) (S i) ∧
        ∃ f ∈ C, ∀ x ∈ S i, f x = w u x + t i * w v x := by
  obtain ⟨u,v,t,inj,h⟩ := project L nz distinct room
  refine ⟨u,v,t,inj,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨p,_,q,hq,both⟩
    have eq : q = P i v := by
      apply uniq _ hq _ (code i v) _ (size i)
      exact fun x hx => (both x (sub i hx)).2.symm.trans (core i v x hx)
    obtain ⟨x,hx,ne⟩ := extra i
    have same := (both x hx).2
    rw [eq] at same
    exact mul_ne_zero ne (h i).1 ((fit i v x hx).symm.trans (sub_eq_zero.mpr same))
  · refine ⟨P i u + t i • P i v, C.add_mem (code i u) (C.smul_mem _ (code i v)), ?_⟩
    intro x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -fit i u x hx - t i * fit i v x hx - a i x * (h i).2

end ProximityGap.McaCoreDirections

#print axioms ProximityGap.McaCoreDirections.avoid
#print axioms ProximityGap.McaCoreDirections.project
#print axioms ProximityGap.McaCoreDirections.realize
