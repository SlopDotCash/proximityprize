/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! # Differential separation on symbolic message projections

For an ordered family, the multiplicity preserved after differentiating
at the misses of a given label is bounded below by a directed difference
of agreement sets. Nearby masks can be treated together on one affine
line. A triangular jet evaluation then gives a dimension bound.
-/

set_option autoImplicit false
namespace ProximityGap.McaProjectedJets
open Finset

variable {X : Type*} [DecidableEq X]

/-- An initial monomial of least weighted order must still have a
substantial degree in the projection variables. -/
theorem leading {a b m L D : ℕ} (pos : 0 < L) (mult : m ≤ a + b)
    (weight : L * b + a ≤ D) :
    m ≤ a + D / L := by
  have : b ≤ D / L := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [mul_comm]
    omega)
  omega

/-- A product of operators loses no more than the number of misses,
assuming the one-step filtration law. -/
theorem operate {V : Type*} (order : V → ℕ) (op : X → V → V)
    (good : Finset X) (step : ∀ x v, order v ≤ order (op x v) + if x ∈ good then 0 else 1)
    (s : List X) (uniq : s.Nodup) (v : V) :
    order v ≤ order (s.foldl (fun z x => op x z) v) + (s.toFinset \ good).card := by
  induction s generalizing v with
  | nil => simp
  | cons x s ih =>
    have h := step x v
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp uniq
    have h' := ih hs (op x v)
    rw [List.foldl_cons, List.toFinset_cons]
    by_cases hg : x ∈ good
    · have he : insert x s.toFinset \ good = s.toFinset \ good := by
        ext y
        by_cases hy : y = x <;> simp [hy, hg]
      rw [he]
      simp [hg] at h
      omega
    · have he : insert x s.toFinset \ good = insert x (s.toFinset \ good) := by
        ext y
        by_cases hy : y = x <;> simp [hy, hg]
      rw [he, card_insert_of_notMem (by simp [hx])]
      simp [hg] at h
      omega

/-- Sort by initial order plus the number of hits. This turns a
bound involving the misses of the earlier label into a lower bound
involving its hits. -/
theorem directed (g s t : Finset X) (hs : s ⊆ g) (ht : t ⊆ g)
    (a b c extra : ℕ) (sorted : a + s.card ≤ b + t.card)
    (budget : a = extra + (g \ s).card)
    (survive : b ≤ c + extra + ((g \ s) \ t).card) :
    (s \ t).card ≤ c := by
  have e : (g \ s) \ t = g \ (s ∪ t) := by ext; simp; tauto
  rw [e] at survive
  have h₁ := card_sdiff_add_card_eq_card hs
  have h₂ := card_sdiff_add_card_eq_card (union_subset hs ht)
  have h₃ := card_sdiff_add_card s t
  omega

/-- A pair of close masks and the center share enough sites to
interpolate both received rows. -/
theorem common (s t u : Finset X) (k h : ℕ) (size : k + 2 * h ≤ s.card)
    (left : (s \ t).card ≤ h) (right : (s \ u).card ≤ h) :
    k ≤ (s ∩ t ∩ u).card := by
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter (s ∩ t) u
  have h₃ : ((s ∩ t) \ u).card ≤ (s \ u).card :=
    card_le_card (by intro x hx; simp at hx ⊢; tauto)
  omega

/-- If the rows for a label give all local jets there and vanish at
the later labels then the ambient space pays for all the jets. -/
theorem packing {I J K E : Type*} [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
    [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rows : I × J → E) (ev : I → J → E →ₗ[K] K)
    (diag : ∀ i a b, ev i a (rows (i, b)) = if a = b then 1 else 0)
    (later : ∀ i j, i < j → ∀ a b, ev j a (rows (i, b)) = 0) :
    Fintype.card I * Fintype.card J ≤ Module.finrank K E := by
  classical
  have hi : LinearIndependent K rows := by
    refine Fintype.linearIndependent_iff.mpr fun c rel p => ?_
    by_contra hp
    let s := univ.filter (fun i : I × J => c i ≠ 0)
    obtain ⟨⟨i, a⟩, mem, hmax⟩ :=
      exists_max_image s Prod.fst ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    have he := congrArg (ev i a) rel
    rw [map_zero, map_sum, sum_eq_single_of_mem (i, a) (mem_univ _)] at he
    · apply (mem_filter.mp mem).2
      simpa [map_smul, diag] using he
    · rintro ⟨j, b⟩ _ hne
      by_cases hz : c (j, b) = 0
      · simp [hz]
      have hj : j ≤ i := hmax (j, b) (mem_filter.mpr ⟨mem_univ _, hz⟩)
      rcases hj.eq_or_lt with rfl | hj
      · have hn : a ≠ b := by intro h; exact hne (by rw [h])
        simp [map_smul, diag, hn]
      · simp [map_smul, later _ _ hj]
  simpa using hi.fintype_card_le_finrank

end ProximityGap.McaProjectedJets

#print axioms ProximityGap.McaProjectedJets.leading
#print axioms ProximityGap.McaProjectedJets.operate
#print axioms ProximityGap.McaProjectedJets.directed
#print axioms ProximityGap.McaProjectedJets.common
#print axioms ProximityGap.McaProjectedJets.packing
