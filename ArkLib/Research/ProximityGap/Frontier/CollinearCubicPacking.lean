/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Packing rational cubic sections through four anchors

For received rows `(u(x), x*u(x))`, four fixed anchors determine the
interpolants of both rows. Unless these interpolants are a quadratic and
its product with `X`, their residual pair is nonzero at every other site.
Distinct projective labels then use disjoint residual supports. On sixteen
sites at most three labels can each use four further sites.

This is the formal packing step in the nonconstant-collinear rich-head
bound. Extraction of the four private sites and the smooth-grid census
are written arguments in `sixteen-collinear-quadratics.md`.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.CollinearCubicPacking
open Polynomial Finset
variable {F ι : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- Four common anchors and one more zero residual force the interpolants
into the polynomial (rather than proper rational) branch. -/
theorem fifth_joint_anchor (T : Finset F) (hT : T.card = 4)
    (u : F → F) (a b : F[X]) (ha : a.natDegree ≤ 3) (hb : b.natDegree ≤ 3)
    (fit : ∀ x ∈ T, a.eval x = u x ∧ b.eval x = x * u x)
    (x : F) (hx : x ∉ T) (joint : a.eval x = u x ∧ b.eval x = x * u x) :
    b = X * a := by
  classical
  have deg : (b - X * a).natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · omega
    · have hmul : (X * a).natDegree ≤ (X : F[X]).natDegree + a.natDegree :=
        natDegree_mul_le
      simp only [natDegree_X] at hmul
      omega
  have zero : b - X * a = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (b - X * a) (insert x T)
    · intro y hy
      have h : a.eval y = u y ∧ b.eval y = y * u y := by
        rcases mem_insert.mp hy with rfl | hy
        · exact joint
        · exact fit y hy
      simp [eval_sub, eval_mul, h.1, h.2]
    · rw [card_insert_of_notMem hx, hT]
      omega
  exact sub_eq_zero.mp zero

omit [DecidableEq F] in
/-- Transverse homogeneous labels cannot annihilate one nonzero residual pair. -/
theorem residual_exclusive (r s a b c d : F) (hn : (r, s) ≠ (0, 0))
    (hd : a * d - b * c ≠ 0) (h₁ : a * r + b * s = 0) (h₂ : c * r + d * s = 0) : False := by
  have hr : (a * d - b * c) * r = 0 := by linear_combination d * h₁ - b * h₂
  have hs : (a * d - b * c) * s = 0 := by linear_combination a * h₂ - c * h₁
  apply hn
  exact Prod.ext ((mul_eq_zero.mp hr).resolve_left hd)
    ((mul_eq_zero.mp hs).resolve_left hd)

/-- A projective-label packing bound on the actual field residuals.
The index type need not be the field and can include the infinite label. -/
theorem four_anchor_packing (domain T : Finset F) (hdomain : domain.card = 16)
    (hT : T.card = 4) (sub : T ⊆ domain) (u : F → F)
    (a b : F[X]) (ha : a.natDegree ≤ 3) (hb : b.natDegree ≤ 3)
    (fit : ∀ x ∈ T, a.eval x = u x ∧ b.eval x = x * u x)
    (proper : b ≠ X * a) (labels : Finset ι) (α β : ι → F)
    (distinct : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → α i * β j - β i * α j ≠ 0)
    (S : ι → Finset F) (inside : ∀ i ∈ labels, S i ⊆ domain \ T)
    (size : ∀ i ∈ labels, 4 ≤ (S i).card)
    (fold : ∀ i ∈ labels, ∀ x ∈ S i,
      α i * (u x - a.eval x) + β i * (x * u x - b.eval x) = 0) :
    labels.card ≤ 3 := by
  have disjoint : Set.PairwiseDisjoint (labels : Set ι) S := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have outside := (mem_sdiff.mp (inside i hi hxi)).2
    have nonzero : (u x - a.eval x, x * u x - b.eval x) ≠ (0, 0) := by
      intro eq
      have e₁ := congrArg Prod.fst eq
      have e₂ := congrArg Prod.snd eq
      change u x - a.eval x = 0 at e₁
      change x * u x - b.eval x = 0 at e₂
      rw [sub_eq_zero] at e₁ e₂
      exact proper (fifth_joint_anchor T hT u a b ha hb fit x outside
        ⟨e₁.symm, e₂.symm⟩)
    exact residual_exclusive _ _ _ _ _ _ nonzero (distinct i hi j hj hij)
      (fold i hi x hxi) (fold j hj x hxj)
  have union_subset : labels.biUnion S ⊆ domain \ T := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨i, hi, hx⟩
    exact inside i hi hx
  have cap := card_le_card union_subset
  rw [card_biUnion disjoint, card_sdiff_of_subset sub, hdomain, hT] at cap
  have floor := sum_le_sum size
  simp only [sum_const, smul_eq_mul] at floor
  omega

#print axioms fifth_joint_anchor
#print axioms residual_exclusive
#print axioms four_anchor_packing
end ProximityGap.CollinearCubicPacking
