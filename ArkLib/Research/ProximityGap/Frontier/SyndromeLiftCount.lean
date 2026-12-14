/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SyndromeDepth
import Mathlib.Data.Set.Card

/-! # Counting distinct lifts on a syndrome space -/

namespace ProximityGap.SyndromeDepth

open Module

variable {K V A I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A]

/-- Count each restricted function once, even if several labels give it. -/
noncomputable def liftCount (U : I → Submodule K V) (E : I → V →ₗ[K] A)
    (X : Submodule K V) : ℕ :=
  Set.ncard {f : X → A | ∃ i, X ≤ U i ∧ (fun x : X => E i x.val) = f}

/-- The distinct restrictions on a fixed space can be represented by labels
that differ pairwise at some point of that space. -/
theorem le_liftCount_iff [Finite I] (U : I → Submodule K V) (E : I → V →ₗ[K] A)
    (X : Submodule K V) (L : ℕ) :
    L ≤ liftCount U E X ↔ ∃ t : Fin L → I, (∀ i, X ≤ U (t i)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ X, E (t i) x ≠ E (t j) x := by
  classical
  let f := fun (i : I) (x : X) => E i x.val
  let S : Set (X → A) := {g | ∃ i, X ≤ U i ∧ f i = g}
  have hfin : S.Finite := (Set.finite_range f).subset fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩
  let _ := hfin.fintype
  have hcard : L ≤ liftCount U E X ↔ Nonempty (Fin L ↪ S) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Set.fintypeCard_eq_ncard]
    rfl
  rw [hcard]
  constructor
  · rintro ⟨l⟩
    choose t ht heq using fun i => (l i).property
    refine ⟨t, ht, fun i j hij => ?_⟩
    by_contra! h
    apply hij
    apply l.injective
    apply Subtype.ext
    rw [← heq i, ← heq j]
    exact funext fun x => h x.val x.property
  · rintro ⟨t, ht, hne⟩
    refine ⟨⟨fun i => ⟨f (t i), t i, ht i, rfl⟩, fun {i j} h => ?_⟩⟩
    by_contra hij
    obtain ⟨x, hx, hdiff⟩ := hne i j hij
    exact hdiff (congrFun (congrArg Subtype.val h) ⟨x, hx⟩)

/-- A witness is equivalently a bounded list of cuts yielding enough distinct lifts. -/
theorem witness_iff_count [Finite I] (U : I → Submodule K V) (E : I → V →ₗ[K] A)
    (L e : ℕ) :
    Witness U E L e ↔
    ∃ (s : List I) (X : Submodule K V), cut U ⊤ s = X ∧ X ≠ ⊥ ∧
      s.length + finrank K X + finrank K V ≤ 2 * e + 2 ∧ L ≤ liftCount U E X := by
  simp only [Witness, le_liftCount_iff]

#print axioms le_liftCount_iff
#print axioms witness_iff_count

end ProximityGap.SyndromeDepth
