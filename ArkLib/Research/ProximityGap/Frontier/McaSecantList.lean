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
            simp only [and_self, ite_true, ← sum_filter, sum_const, nsmul_eq_mul, D]
            ring
          · obtain ⟨y, hy, hu⟩ := hp i j (Ne.symm h)
            rw [sum_eq_single y, ite_eq_left hy, ite_eq_right h, add_zero]
            · exact fun z _ hne => ite_eq_right fun hz => hne (hu z hz)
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

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [DecidableEq F] [Fintype F]

/-- At agreement floor `t`, either the affine-family bound applies or
the joint list at agreement `2*t-n` has at least one member per bad scalar. -/
theorem bad_le_max (C : Finset (ι → F)) (hC : PairClosed C) (u w : ι → F) (t : ℕ) :
    (mcaBadSet C u w t).card ≤ max (Fintype.card ι - t + 1)
      (interleavedList C u w (2*t - Fintype.card ι)).card := by
  classical
  let B := mcaBadSet C u w t
  let L := interleavedList C u w (2*t - Fintype.card ι)
  change B.card ≤ max (Fintype.card ι - t + 1) L.card
  by_cases few : B.card ≤ 1
  · exact le_max_of_le_left (by omega)
  have hit : ∀ i : B, ∃ S : Finset ι, ∃ c ∈ C, t ≤ S.card ∧
      (∀ x ∈ S, u x + i.val * w x = c x) ∧
      ¬ ∃ a ∈ C, ∃ b ∈ C, ∀ x ∈ S, a x = u x ∧ b x = w x := by
    intro i
    obtain ⟨S, ht, ⟨c, hc, ha⟩, hn⟩ := (mem_filter.mp i.property).2
    exact ⟨S,c,hc,ht,ha,hn⟩
  choose S c hc ht ha hn using hit
  let R (i : B) (p : L) := ∀ x, p.val.1 x + i.val * p.val.2 x = c i x
  have pair : ∀ i j : B, i ≠ j → ∃! p : L, R i p ∧ R j p := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    let p := extractedPair (c i) (c j) i.val j.val
    have hp : p ∈ L := by
      have hsub := card_le_card (pair_of_two_bad hne (ha i) (ha j))
      have hint := inter_card_ge (ht i) (ht j)
      have hmem := hC (c i) (hc i) (c j) (hc j) i.val j.val hne
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem.2,hmem.1⟩, Nat.sub_le_iff_le_add.mpr
        (hint.trans (Nat.add_le_add_right hsub _))⟩
    have hfirst : R i ⟨p,hp⟩ := extracted_line_eq _ _ _ _
    have hd : i.val - j.val ≠ 0 := sub_ne_zero.mpr hne
    have hsecond : R j ⟨p,hp⟩ := by
      intro x
      change p.1 x + j.val * p.2 x = c j x
      simp only [p,extractedPair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      ring
    refine ⟨⟨p,hp⟩, ⟨hfirst,hsecond⟩, ?_⟩
    rintro q ⟨hqi,hqj⟩
    have eq (x : ι) : q.val.2 x = p.2 x := by
      apply mul_left_cancel₀ hd
      have hi : p.1 x + i.val * p.2 x = c i x := hfirst x
      have hj : p.1 x + j.val * p.2 x = c j x := hsecond x
      linear_combination hqi x - hqj x - hi + hj
    apply Subtype.ext
    exact Prod.ext (funext fun x => by
      change q.val.1 x = p.1 x
      have hi : p.1 x + i.val * p.2 x = c i x := hfirst x
      linear_combination hqi x - hi - i.val * eq x) (funext eq)
  by_cases all : ∃ p : L, ∀ i : B, R i p
  · obtain ⟨p, hp⟩ := all
    obtain ⟨i₀, hi₀⟩ := card_pos.mp (show 0 < B.card by omega)
    let b : B := ⟨i₀,hi₀⟩
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp p.property).1
    have outside : ∀ i : B, ∃ x ∈ S i, ¬ (p.val.1 x = u x ∧ p.val.2 x = w x) := by
      intro i
      by_contra! h
      exact hn i ⟨_,h₁,_,h₂,h⟩
    choose x hx hbad using outside
    have pin (i j : B) (h : x i ∈ S j) : i = j := by
      apply Subtype.ext
      exact scalar_pin ((ha i _ (hx i)).trans (hp i _).symm)
        ((ha j _ h).trans (hp j _).symm) (hbad i)
    have le := card_le_card_of_injOn (s := (univ : Finset B).erase b)
      (t := univ \ S b) (f := x)
      (fun i hi => mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_erase.mp hi).1 (pin i b h)⟩)
      (fun i _ j _ he => pin i j (by rw [he]; exact hx j))
    rw [card_erase_of_mem (mem_univ b), card_sdiff, inter_univ, card_univ, card_univ,
      Fintype.card_coe] at le
    have := ht b
    exact le_max_of_le_left (by omega)
  · apply le_max_of_le_right
    have many : ∀ i : B, ∃ p q : L, R i p ∧ R i q ∧ p ≠ q := by
      intro i
      obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp
        (show 1 < (univ : Finset B).card by rw [card_univ, Fintype.card_coe]; omega)
      obtain ⟨p, hp⟩ : ∃ p : L, R i p := by
        by_cases h : i = a
        · subst a
          obtain ⟨p, h₁, _⟩ := pair i b hab
          exact ⟨p,h₁.1⟩
        · obtain ⟨p, h₁, _⟩ := pair i a h
          exact ⟨p,h₁.1⟩
      obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ j, R j p from fun h => all ⟨p,h⟩)
      have hne : i ≠ j := by rintro rfl; exact hj hp
      obtain ⟨q, hq, _⟩ := pair i j hne
      exact ⟨p,q,hp,hq.1,fun h => hj (h.symm ▸ hq.2)⟩
    simpa only [Fintype.card_coe] using incidence R pair many

#print axioms bad_le_max

end ProximityGap.McaSecantList
