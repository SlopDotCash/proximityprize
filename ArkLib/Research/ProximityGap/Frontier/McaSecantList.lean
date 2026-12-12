/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.InterleavedListMCACollapse
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Count all secants in the doubled-radius list

Unless one affine family contains every selected witness, the incidence
map from witness weights to sums along secants is injective. In the
single-family case a fixed witness leaves at most `n - t` free sites.
-/
set_option autoImplicit false

namespace ProximityGap.McaSecantList
open Finset InterleavedMCACollapse Round17CAPair

/-- Incidence form of the finite linear space inequality. Empty lines
and lines incident with only one point need not be removed. -/
theorem incidence {X Y : Type*} [Fintype X] [Fintype Y] (R : X → Y → Prop)
    (hp : ∀ i j, i ≠ j → ∃! y, R i y ∧ R j y)
    (hm : ∀ i, ∃ y z, R i y ∧ R i z ∧ y ≠ z) :
    Fintype.card X ≤ Fintype.card Y := by
  classical
  let D (i : X) := (univ.filter (R i)).card
  have hd (i : X) : 0 < (D i : ℚ) - 1 := by
    obtain ⟨y, z, hy, hz, hne⟩ := hm i
    have h : 1 < D i := Finset.one_lt_card.mpr
      ⟨y, by simp [hy], z, by simp [hz], hne⟩
    exact sub_pos.mpr (by exact_mod_cast h)
  let L : (X → ℚ) →ₗ[ℚ] (Y → ℚ) :=
    { toFun := fun f y => ∑ i : X, if R i y then f i else 0
      map_add' := by
        intro f g
        funext y
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split <;> simp
      map_smul' := by
        intro c f
        funext y
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
        exact sum_congr rfl fun i _ => by split <;> simp }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have row (i : X) : (∑ j, f j) + ((D i : ℚ) - 1) * f i = 0 := by
      symm
      calc
        (0 : ℚ) = ∑ y, if R i y then L f y else 0 := by simp [hf]
        _ = ∑ j : X, ∑ y : Y, if R i y ∧ R j y then f j else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro y _
          by_cases hi : R i y <;> simp [hi,L]
        _ = ∑ j : X, (f j + if j = i then ((D i : ℚ) - 1) * f i else 0) := by
          apply sum_congr rfl
          intro j _
          by_cases h : j = i
          · subst j
            simp only [and_self, if_true, ← sum_filter, sum_const, nsmul_eq_mul, D]
            ring
          · obtain ⟨y, hy, hu⟩ := hp i j (Ne.symm h)
            rw [sum_eq_single y, if_pos hy, if_neg h, add_zero]
            · exact fun z _ hne => if_neg fun hz => hne (hu z hz)
            · simp
        _ = _ := by rw [sum_add_distrib]; simp
    have hsum : ∑ i, f i = 0 := by
      rcases lt_trichotomy (∑ i, f i) 0 with h | h | h
      · have hn : 0 ≤ ∑ i, f i := by
          apply sum_nonneg
          intro i _
          by_contra! hneg
          linarith [row i, mul_neg_of_pos_of_neg (hd i) hneg]
        exact (not_lt.mpr hn h).elim
      · exact h
      · have hn : ∑ i, f i ≤ 0 := by
          apply sum_nonpos
          intro i _
          by_contra! hpos
          linarith [row i, mul_pos (hd i) hpos]
        exact (not_lt.mpr hn h).elim
    funext i
    have ht := row i
    rw [hsum,zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hd i).ne'
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

#print axioms incidence

end ProximityGap.McaSecantList
