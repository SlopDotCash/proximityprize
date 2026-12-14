/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleySquareProductMoment

/-! # Uniform cuts for square-product moments

A cut on each projection is fixed before choosing the complementary
coordinates. Count the exceptional intersection once, then charge the
regular points separately for each projection and each complementary tuple.
The geometric bounds for the cuts are hypotheses.
-/

set_option autoImplicit false

namespace ProximityGap.PaleyTwistGrid
open Finset PaleySquareProductMoment
open scoped Classical

variable {J I : Type*} [Fintype J] [Fintype I] {r : ℕ}

/-- The maps `take` and `rest` can be any complementary projections. The bound
`small` is for the intersection of the pulled-back exceptional sets, even
without a square constraint. `regular` must be uniform over all nonzero twists. -/
theorem squares (d : J → ℤ)
    (take rest : I → (Fin (2*r) → J) → (Fin r → J))
    (joint : ∀ i x y, take i x = take i y → rest i x = rest i y → x = y)
    (split : ∀ i x, arg d x = arg d (rest i x) * arg d (take i x))
    (Z : I → (Fin r → J) → Prop) (C E : ℕ)
    (regular : ∀ i (z : ℤ), z ≠ 0 →
      (univ.filter fun y : Fin r → J => ¬ Z i y ∧
        z * arg d y ≠ 0 ∧ IsSquare (z * arg d y)).card ≤ C)
    (small : (univ.filter fun x : Fin (2*r) → J =>
      ∀ i, Z i (take i x)).card ≤ E * Fintype.card J ^ r) :
    (univ.filter fun x : Fin (2*r) → J =>
      arg d x ≠ 0 ∧ IsSquare (arg d x)).card ≤
      (E + Fintype.card I * C) * Fintype.card J ^ r := by
  let good := univ.filter fun x : Fin (2*r) → J =>
    arg d x ≠ 0 ∧ IsSquare (arg d x)
  let bad := univ.filter fun x : Fin (2*r) → J => ∀ i, Z i (take i x)
  let part := fun i => good.filter fun x => ¬ Z i (take i x)
  have cover : good ⊆ bad ∪ univ.biUnion part := by
    intro x hx
    by_cases h : ∀ i, Z i (take i x)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩)
  have one (i : I) (v : Fin r → J) :
      ((part i).filter fun x => rest i x = v).card ≤ C := by
    by_cases hv : arg d v = 0
    · have empty : ((part i).filter fun x => rest i x = v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hh, he⟩ := mem_filter.mp hx
        have hn := (mem_filter.mp (mem_filter.mp hh).1).2.1
        exact hn (by rw [split i x, he, hv, zero_mul])
      simp [empty]
    refine le_trans (card_le_card_of_injOn (take i) ?_ ?_) (regular i _ hv)
    · intro x hx
      obtain ⟨hh, he⟩ := mem_filter.mp hx
      obtain ⟨hg, hz⟩ := mem_filter.mp hh
      have ha := (mem_filter.mp hg).2
      rw [split i x, he] at ha
      exact mem_filter.mpr ⟨mem_univ _, hz, ha⟩
    · intro x hx y hy h
      exact joint i x y h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have per (i : I) : (part i).card ≤ Fintype.card J ^ r * C := by
    have h : (part i : Set (Fin (2*r) → J)).MapsTo (rest i)
        (univ : Finset (Fin r → J)) := fun _ _ => mem_univ _
    rw [card_eq_sum_card_fiberwise h]
    refine le_trans (sum_le_sum fun v _ => one i v) ?_
    simp
  refine le_trans (card_le_card cover) (le_trans (card_union_le ..) ?_)
  refine le_trans (Nat.add_le_add small
    (le_trans card_biUnion_le (sum_le_sum fun i _ => per i))) ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact le_of_eq (by ring)

#print axioms squares

end ProximityGap.PaleyTwistGrid
