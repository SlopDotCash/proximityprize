/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TwoAnchorListWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fourth-root palettes

The local split product and disjointness hold independently of the census.
The scalar list theorem takes the quotient family as an explicit input.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.FourthRootPalettes
open Finset Polynomial

/-- Paired splits at z and i/z multiply the value at -i by minus one. -/
theorem paired_split {F : Type*} [Field F] (z i : F) (hi : i^2 = -1)
    (hn : i ≠ 0) (hz : z ≠ 0) (h1 : z + i ≠ 0) (h2 : 1 + z ≠ 0) :
    (1+z)/(z*(z+i)) * ((1+i/z)/((i/z)*(i/z+i))) = -1 := by
  have ht : i/z+i ≠ 0 := by
    have h : i/z+i = i*(1+z)/z := by field_simp
    rw [h]
    exact div_ne_zero (mul_ne_zero hn h2) hz
  field_simp
  ring_nf
  simp only [hi]
  ring

/-- Invariance under the two fourth-root reflections forces antipodal
invariance. The second palette omits exactly this possible overlap. -/
theorem two_reflections {α : Type*} (p q : α → α) (S : Finset α)
    (hp : ∀ x ∈ S, p x ∈ S) (hq : ∀ x ∈ S, q x ∈ S)
    (asym : ∃ x ∈ S, q (p x) ∉ S) : False := by
  obtain ⟨x,hx,hn⟩ := asym
  exact hn (hq _ (hp _ hx))

/-- In one tie at the coarse cutoff, take k labels capturing at least
the proportional share of the remaining population. -/
theorem partial_tie {α : Type*} (S : Finset α) (w : α → ℕ)
    (k : ℕ) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ k * (∑ x ∈ S, w x) ≤ S.card * ∑ x ∈ T, w x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hk.eq_or_lt with he|hlt
    · exact ⟨S, Subset.rfl, he.symm, by rw [he]⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image S w (card_pos.mp (by omega))
    have hcard : (S.erase x).card + 1 = S.card := card_erase_add_one hx
    obtain ⟨T,hT,hkT,hb⟩ := ih (S.erase x) (erase_ssubset hx) (by omega)
    have hs : T ⊆ S := hT.trans (erase_subset x S)
    have hsmall : k * w x ≤ ∑ i ∈ T, w i := by
      simpa only [sum_const, hkT, smul_eq_mul] using
        (sum_le_sum (s := T) (f := fun _ => w x) (g := w) (fun i h => hmin i (hs h)))
    refine ⟨T,hs,hkT,?_⟩
    rw [← sum_erase_add _ w hx, ← hcard, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hb hsmall

/-- Four serving fibres leave enough room for the common vanisher.
The degree and error count refer to actual scalar words. -/
theorem four_fibre_list {F I J : Type} [Field F] [Fintype I] [Fintype J]
    [Nonempty J] [DecidableEq I] [DecidableEq J] (hi : Fintype.card I = 256)
    (hj : Fintype.card J = 2^22) (D : I × J ↪ F) (a : I → F)
    (hpowers : ∀ x, D x ^ Fintype.card J = a x.1)
    (R : Finset I) (hR : R.card = 4) (K : I → Finset F) (empty : ∀ i ∉ R, K i = ∅)
    (family : Finset (Finset I)) (q : Finset I → F[X]) (y : I → F)
    (hq : ∀ S ∈ family, (q S).natDegree < 32)
    (shape : ∀ S ∈ family, S.card = 36 ∧ Disjoint S R)
    (ordinary : ∀ S ∈ family, ∀ i ∉ R, ((q S).eval (a i) = y i ↔ i ∈ S))
    (serves : ∀ S ∈ family, ∃ i ∈ R, (q S).eval (a i) ∈ K i)
    (cap : ∀ i, (K i).card ≤ 110376) (total : (∑ i ∈ R, (K i).card) ≤ 331128) :
    (family.card : ℕ∞) ≤ Code.Lambda
      (ReedSolomon.code D (2^27) : Set (I × J → F))
      ((918552539 : ℝ) / 2^30) := by
  have caps (i : I) : (K i).card * 38 ≤ Fintype.card J := by
    rw [hj]
    have := cap i
    omega
  have rest : (∑ i ∈ R, (K i).card*38)+(Fintype.card J-1) ≤ R.card*Fintype.card J := by
    rw [← sum_mul, hR, hj]
    omega
  have h := TwoAnchorListWitness.list_lower_many D a hpowers R K empty family q y
    32 36 38 hq shape ordinary serves caps rest
  rw [Fintype.card_prod, hi, hj] at h
  norm_num at h ⊢
  exact h

/-- Arithmetic of the independent production replay, including both
orientations of the fourth-root palette. -/
theorem named_arithmetic :
    (71812 + 38564 : ℕ) = 110376 ∧ 110376 * 38 ≤ (2^22 : ℕ) ∧
    832660206 + 228981476 + 8792352 + 4467008 = (1074901042 : ℕ) ∧
    1074901042 = (2^30 + 1159218 : ℕ) ∧
    36*2^22 + (2^22-1) + 38 + 918552539 = (2^30 : ℕ) := by norm_num

#print axioms named_arithmetic
#print axioms paired_split
#print axioms two_reflections
#print axioms partial_tie
#print axioms four_fibre_list
end ProximityGap.FourthRootPalettes
