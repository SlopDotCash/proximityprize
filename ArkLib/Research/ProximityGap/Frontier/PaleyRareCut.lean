/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! # Lower tails from a biased subrectangle

For any finite matrix a weighted cut already witnessed on U × V
survives on larger uniformly relabelled rectangles with probability
at least p^(-|U|-|V|). Here p is the size of the label space. We
count permutations, so the result needs no independence approximation.
-/

set_option autoImplicit false
namespace ProximityGap.RareCut
open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Bound the index of the pointwise stabilizer by counting all
possible restrictions. It suffices that the event contain the stabilizer. -/
theorem count_fixing (U V : Finset X) (good : Finset (Equiv.Perm X))
    (ok : ∀ p : Equiv.Perm X, (∀ i ∈ U, p i = i) → (∀ j ∈ V, p j = j) → p ∈ good) :
    Fintype.card (Equiv.Perm X) ≤ Fintype.card X ^ (U.card + V.card) * good.card := by
  classical
  let R := (↥U → X) × (↥V → X)
  let key (p : Equiv.Perm X) : R := (fun i => p i, fun j => p j)
  let part (r : R) := univ.filter fun p => key p = r
  have bound (r : R) (_ : r ∈ (univ : Finset R)) : (part r).card ≤ good.card := by
    by_cases h : (part r).Nonempty
    · obtain ⟨q, hq⟩ := h
      have eq := (mem_filter.mp hq).2
      let f := fun p : Equiv.Perm X => p.trans q.symm
      have inj : Function.Injective f := by
        intro p p' e
        ext x
        exact q.symm.injective (congrArg (fun z : Equiv.Perm X => z x) e)
      have sub : (part r).image f ⊆ good := by
        intro g hg
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hg
        have same : key p = key q := (mem_filter.mp hp).2.trans eq.symm
        apply ok
        · intro i hi
          have e : p i = q i := congrFun (congrArg Prod.fst same) ⟨i, hi⟩
          exact q.symm_apply_eq.mpr e
        · intro j hj
          have e : p j = q j := congrFun (congrArg Prod.snd same) ⟨j, hj⟩
          exact q.symm_apply_eq.mpr e
      rw [← card_image_of_injective (part r) inj]
      exact card_le_card sub
    · simp [not_nonempty_iff_eq_empty.mp h]
  have sub : univ ⊆ univ.biUnion part := by
    intro p _
    exact mem_biUnion.mpr ⟨key p, mem_univ _, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have bound' := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum bound)
  simpa [R, Fintype.card_fun, pow_add] using bound'

/-- The event for a random simultaneous relabelling. The weights on
the larger rectangle may be zero outside the original witness. -/
noncomputable def cuts (P : X → X → ℝ) (A B : Finset X) (d : ℝ) :
    Finset (Equiv.Perm X) := by
  classical
  exact univ.filter fun p : Equiv.Perm X =>
    ∃ a b : X → ℝ, (∀ i, |a i| ≤ 1) ∧ (∀ j, |b j| ≤ 1) ∧
      d ≤ |∑ i ∈ A, ∑ j ∈ B, a i * b j * P (p i) (p j)|

/-- A finite lower bound for the undiluted total cut after padding.
The event uses the raw sum rather than the mean on the smaller core. -/
theorem padded_cut (P : X → X → ℝ) {A B U V : Finset X}
    (hu : U ⊆ A) (hv : V ⊆ B) (a b : X → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    {d : ℝ} (bias : d ≤ |∑ i ∈ U, ∑ j ∈ V, a i * b j * P i j|) :
    Fintype.card (Equiv.Perm X) ≤
      Fintype.card X ^ (U.card + V.card) * (cuts P A B d).card := by
  apply count_fixing
  intro p row col
  classical
  let u i := if i ∈ U then a i else 0
  let v j := if j ∈ V then b j else 0
  let f i j := u i * v j * P (p i) (p j)
  have total : (∑ i ∈ A, ∑ j ∈ B, f i j) = ∑ i ∈ U, ∑ j ∈ V, a i * b j * P i j := by
    rw [← sum_subset hu (f := fun i => ∑ j ∈ B, f i j) (by
      intro i _ hi
      simp [f, u, hi])]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← sum_subset hv (f := f i) (by
      intro j _ hj
      simp [f, v, hj])]
    refine sum_congr rfl (fun j hj => ?_)
    simp [f, u, v, hi, hj, row i hi, col j hj]
  refine mem_filter.mpr ⟨mem_univ _, u, v, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ U
    · simpa [u, hi] using ha i
    · simp [u, hi]
  · intro j
    by_cases hj : j ∈ V
    · simpa [v, hj] using hb j
    · simp [v, hj]
  · exact total.symm ▸ bias

#print axioms count_fixing
#print axioms padded_cut
end ProximityGap.RareCut
