/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic

/-!
# A common support for a low-dimensional family of sparse syndromes

Take a basis among the syndromes. Sparsity lets us recover every input
from a linear combination of the inputs of that basis. In the fibre
application, the map sends a finitely supported family of vector
coefficients to the corresponding combination of Lagrange numerators.
-/

set_option autoImplicit false
namespace ProximityGap.ListCommonMisses
open Finset

/-- A dimension and a local uniqueness radius give a single support
for a whole family. The number of vectors in the family is unrestricted. -/
theorem common_support {ι K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : (ι →₀ V) →ₗ[K] W) (S : Set (ι →₀ V))
    [Module.Finite K (Submodule.span K (L '' S))]
    (d r h : ℕ) (small : ∀ x ∈ S, x.support.card ≤ d)
    (rank : Module.finrank K (Submodule.span K (L '' S)) ≤ r)
    (radius : (r + 1) * d ≤ h)
    (unique : ∀ x y : ι →₀ V, x.support.card + y.support.card ≤ h →
      L x = L y → x = y) :
    ∃ R : Finset ι, R.card ≤ r*d ∧ ∀ x ∈ S, x.support ⊆ R := by
  classical
  obtain ⟨T, sub, card, spans, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (L '' S)
  have pre : ∀ y ∈ T, ∃ x ∈ S, L x = y := fun _ hy => sub hy
  choose! g hg he using pre
  let R := T.biUnion fun y => (g y).support
  have cap : R.card ≤ r*d := by
    calc
      R.card ≤ ∑ y ∈ T, (g y).support.card := card_biUnion_le
      _ ≤ ∑ _y ∈ T, d := sum_le_sum fun y hy => small _ (hg y hy)
      _ = T.card * d := by simp
      _ ≤ r*d := Nat.mul_le_mul_right d (card.le.trans rank)
  refine ⟨R, cap, ?_⟩
  let U := Finsupp.supported V K (R : Set ι)
  have incl : Submodule.span K (L '' S) ≤ U.map L := by
    rw [← spans]
    refine Submodule.span_le.mpr ?_
    intro y hy
    refine ⟨g y, ?_, he y hy⟩
    change ((g y).support : Set ι) ⊆ (R : Set ι)
    intro i hi
    exact mem_biUnion.mpr ⟨y, hy, hi⟩
  intro x hx
  obtain ⟨y, hy, eq⟩ := incl (Submodule.subset_span (show L x ∈ L '' S from ⟨x, hx, rfl⟩))
  have inside : y.support ⊆ R := fun _ hi => hy hi
  have size := (card_le_card inside).trans cap
  have close : y.support.card + x.support.card ≤ h := by
    rw [Nat.add_mul, one_mul] at radius
    exact (Nat.add_le_add size (small x hx)).trans radius
  exact unique _ _ close eq ▸ inside

/-- Weighted counting through 31-element cores. The first hypothesis
is Cauchy on core populations. The second allows a budget of 73 for
the same projected class and three gain pairs per other neighbour. -/
theorem projection_bound (s b : ℝ) (hb : 0 < b) (hs : 0 ≤ s)
    (square : (5984 * s) ^ 2 ≤ (53.757 * b) * ((73 * 5984 + 188145 / 3) * s)) :
    s < 0.74995*b := by
  by_cases z : s = 0
  · rw [z]
    positivity
  have pos : 0 < s := lt_of_le_of_ne hs (Ne.symm z)
  apply lt_of_mul_lt_mul_right _ pos.le
  nlinarith [mul_pos hb pos]

/-- An over-budget family cannot pay the three projected-class charges
using agreement sets of at most 214 labels. -/
theorem giant_required (b s below large : ℝ) (hb : 0 < b)
    (budget : b ≤ s + below + large)
    (core : s < 0.74995 * b) (other : below < 0.11907 * b) :
    0.13097*b < large := by
  linarith

#print axioms common_support
#print axioms projection_bound
#print axioms giant_required
end ProximityGap.ListCommonMisses
