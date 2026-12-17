/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListPairSupport
import Mathlib.Data.Finset.Powerset

/-! # Pairs with common hits concentrated in a few fibres

A family of small sets pays for at most one unordered pair per set.
Taking the sets to be unions of three eighths gives 56 pairs across
all the residue classes of the same grid. The coordinate witnessing
a polynomial difference may depend on the pair.
-/

set_option autoImplicit false
namespace ProximityGap.ListSidon
open Finset

variable {I W F : Type*} [Fintype I] [Fintype W] [Field F] [DecidableEq F]
    {D : I ↪ F} {v : I → W → F} {t : ℕ}

/-- Charge ordered pairs against a family of sets covering their common
hits. The set of pairs need not be closed under reversing the order. -/
theorem half_rate_pair_cover (size : Fintype.card I = 2^30) (hits : 721420288 ≤ t)
    (P : Finset ((I → W → F) × (I → W → F)))
    (inside : ∀ e ∈ P, e.1 ∈ evalList D (2^29) v t ∧ e.2 ∈ evalList D (2^29) v t)
    (sets : Finset (Finset I)) (small : ∀ S ∈ sets, S.card ≤ 3 * 2^27)
    (cover : ∀ e ∈ P, ∃ S ∈ sets, Covered v S e.1 e.2) :
    P.card ≤ sets.card * 2 := by
  classical
  let B := fun S : Finset I => P.filter fun e => Covered v S e.1 e.2
  have cap (S) (hS : S ∈ sets) : (B S).card ≤ 2 := by
    by_cases h : (B S).Nonempty
    · obtain ⟨e, he⟩ := h
      obtain ⟨ep, ce⟩ := mem_filter.mp he
      have sub : B S ⊆ {e, e.swap} := by
        intro f hf
        obtain ⟨fp, cf⟩ := mem_filter.mp hf
        have a := inside f fp
        have b := inside e ep
        rcases half_rate_unique_pair size hits (small S hS) a.1 a.2 b.1 b.2 cf ce with x | x
        · exact mem_insert.mpr (.inl (Prod.ext x.1 x.2))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext x.1 x.2)))
      exact (card_le_card sub).trans card_le_two
    · simp [not_nonempty_iff_eq_empty.mp h]
  have sub : P ⊆ sets.biUnion B := by
    intro e he
    obtain ⟨S, hs, c⟩ := cover e he
    exact mem_biUnion.mpr ⟨S, hs, mem_filter.mpr ⟨he, c⟩⟩
  exact ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum cap).trans_eq (by simp))

open Polynomial

/-- A nonconstant power map has at most m preimages of any value. -/
theorem fibre_card (D : I ↪ F) {m : ℕ} (hm : 0 < m) (y : F) :
    (univ.filter fun i => D i ^ m = y).card ≤ m := by
  rw [← card_map (f := D)]
  refine le_trans (card_le_degree_of_subset_roots (p := X^m - C y) ?_) (natDegree_X_pow_sub_C _).le
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
  exact (mem_roots (X_pow_sub_C_ne_zero hm y)).mpr (by
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact (mem_filter.mp hi).2)

/-- A degree-three equation on the quotient in just one coordinate,
after dividing out a nonvanishing factor. More generally, only the
vanishing on the common hits is required. -/
def cubicOnHits (D : I ↪ F) (v f g : I → W → F) : Prop :=
  ∃ Q : F[X], Q ≠ 0 ∧ Q.natDegree ≤ 3 ∧
    ∀ i, f i = v i → g i = v i → Q.eval (D i ^ (2^27 : ℕ)) = 0

/-- At most three quotient labels are used by the common hits. -/
def fewLabels (D : I ↪ F) (v f g : I → W → F) : Prop :=
  ∃ S : Finset F, S.card ≤ 3 ∧
    ∀ i, f i = v i → g i = v i → D i ^ (2^27 : ℕ) ∈ S

omit [Fintype I] [Fintype W] in
theorem cubicOnHits.few {f g : I → W → F} (h : cubicOnHits D v f g) :
    fewLabels D v f g := by
  obtain ⟨Q, nz, deg, roots⟩ := h
  refine ⟨Q.roots.toFinset, (card_le_degree_of_subset_roots (p := Q) ?_).trans deg, ?_⟩
  · exact fun y hy => Multiset.mem_toFinset.mp hy
  · intro i hi hj
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (roots i hi hj))

omit [Fintype I] [Fintype W] [DecidableEq F] in
/-- A single coordinate of a difference can certify the support,
even if other coordinates use many polynomial degrees. -/
theorem cubic_of_difference {f g : I → W → F} (w : W) (r : ℕ)
    (Q : F[X]) (nz : Q ≠ 0) (deg : Q.natDegree ≤ 3)
    (nonzero : ∀ i, D i ≠ 0)
    (eq : ∀ i, f i w - g i w = D i ^ r * Q.eval (D i ^ (2^27 : ℕ))) :
    cubicOnHits D v f g := by
  refine ⟨Q, nz, deg, ?_⟩
  intro i hi hj
  have h := eq i
  rw [hi, hj, sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (nonzero i))

/-- There are at most 112 ordered pairs using three or fewer common-hit labels
on a length 2^30 multiplicative coset, counting every coordinate and
residue together. -/
theorem half_rate_projected_pairs (size : Fintype.card I = 2^30) (hits : 721420288 ≤ t)
    (grid : ∃ c : F, ∀ i, D i ^ (2^30 : ℕ) = c)
    (P : Finset ((I → W → F) × (I → W → F)))
    (inside : ∀ e ∈ P, e.1 ∈ evalList D (2^29) v t ∧ e.2 ∈ evalList D (2^29) v t)
    (support : ∀ e ∈ P, fewLabels D v e.1 e.2) : P.card ≤ 112 := by
  classical
  obtain ⟨c, hc⟩ := grid
  let q : I → F := fun i => D i ^ (2^27 : ℕ)
  let Y := univ.image q
  let fibre := fun y : F => univ.filter fun i => q i = y
  have count (S : Finset F) : (S.biUnion fibre).card ≤ S.card * 2^27 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2^27) (fun y _ => ?_)).trans_eq ?_)
    · exact fibre_card D (m := 2^27) (by decide) y
    · simp
  have nY : Y.card = 8 := by
    have big : univ ⊆ Y.biUnion fibre := by
      intro i _
      exact mem_biUnion.mpr ⟨q i, mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have h := (card_le_card big).trans (count Y)
    rw [card_univ, size] at h
    apply le_antisymm _ (by omega)
    refine le_trans (card_le_degree_of_subset_roots (p := X^8 - C c) ?_) (natDegree_X_pow_sub_C _).le
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 8) c)).mpr (by
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      change (D i ^ (2^27 : ℕ))^8 = c
      rw [← pow_mul]
      exact hc i)
  let sets := (Y.powersetCard 3).image (fun S => S.biUnion fibre)
  have small : ∀ Z ∈ sets, Z.card ≤ 3 * 2^27 := by
    intro Z hZ
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hZ
    have h := count S
    rw [(mem_powersetCard.mp hs).2] at h
    exact h
  have cover : ∀ e ∈ P, ∃ Z ∈ sets, Covered v Z e.1 e.2 := by
    intro e he
    obtain ⟨T, lim, labels⟩ := support e he
    let A := Y.filter fun y => y ∈ T
    have ac : A.card ≤ 3 :=
      (card_le_card (show A ⊆ T from fun _ h => (mem_filter.mp h).2)).trans lim
    obtain ⟨S, sub, sy, card⟩ := exists_subsuperset_card_eq (filter_subset _ Y) ac (by omega)
    refine ⟨S.biUnion fibre, mem_image_of_mem _ (mem_powersetCard.mpr ⟨sy, card⟩), ?_⟩
    intro i hi hj
    have mem : q i ∈ A := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), labels i hi hj⟩
    exact mem_biUnion.mpr ⟨q i, sub mem, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have sc : sets.card ≤ 56 := by
    apply card_image_le.trans
    rw [card_powersetCard, nY]
    decide
  exact (half_rate_pair_cover size hits P inside sets small cover).trans (by omega)

#print axioms cubic_of_difference
#print axioms cubicOnHits.few
#print axioms half_rate_pair_cover
#print axioms half_rate_projected_pairs
end ProximityGap.ListSidon
