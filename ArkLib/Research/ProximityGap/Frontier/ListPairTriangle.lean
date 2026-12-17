/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListPairProjection

/-! # Three high-agreement words cannot have all three pairs on few fibres

Any triple has a joint hit above two thirds agreement. Remove its
fibre from each of the three pair supports. At most two fibres
per pair then remain, which is insufficient for the total score.
-/

set_option autoImplicit false
namespace ProximityGap.ListSidon
open Finset

variable {I W F : Type*} [Fintype I] [Fintype W] [Field F] [DecidableEq F]
    {D : I ↪ F} {v f g h : I → W → F}

private def rest (D : I ↪ F) (v f g : I → W → F) (y : F) : Finset I :=
  univ.filter fun i => D i ^ (2^27 : ℕ) ≠ y ∧ f i = v i ∧ g i = v i

private theorem rest_le (fg : fewLabels D v f g) (i : I)
    (hi : f i = v i) (hj : g i = v i) :
    (rest D v f g (D i ^ (2^27 : ℕ))).card ≤ 2 * 2^27 := by
  classical
  let q := fun x => D x ^ (2^27 : ℕ)
  let B := fun z => univ.filter fun x => q x = z
  obtain ⟨S, sc, sub⟩ := fg
  have size : (S.erase (q i)).card ≤ 2 := by
    rw [card_erase_of_mem (sub i hi hj)]
    omega
  have cov : rest D v f g (q i) ⊆ (S.erase (q i)).biUnion B := by
    intro j h
    obtain ⟨_, ne, a, b⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨q j, mem_erase.mpr ⟨ne, sub j a b⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have bound (z) (_ : z ∈ S.erase (q i)) : (B z).card ≤ 2^27 :=
    fibre_card D (m := 2^27) (by decide) z
  refine ((card_le_card cov).trans card_biUnion_le).trans ((sum_le_sum bound).trans ?_)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  omega

omit [Field F] in
private theorem triple_hit {t : ℕ} (high : 2 * Fintype.card I < 3*t)
    (sf : t ≤ agreements f v) (sg : t ≤ agreements g v) (sh : t ≤ agreements h v) :
    ∃ i, f i = v i ∧ g i = v i ∧ h i = v i := by
  by_contra none
  have loc (i : I) (_ : i ∈ (univ : Finset I)) :
      (if f i = v i then 1 else 0) + (if g i = v i then 1 else 0) +
      (if h i = v i then 1 else 0) ≤ (2 : ℕ) := by
    have no : ¬(f i = v i ∧ g i = v i ∧ h i = v i) := fun e => none ⟨i,e⟩
    grind
  have count := sum_le_sum loc
  rw [agreements_eq] at sf sg sh
  simp only [card_filter] at sf sg sh
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at count
  omega

/-- The graph joining words whose common hits use at most three
quotient labels is triangle free. No cyclic-grid hypothesis is needed. -/
theorem no_triangle {t : ℕ} (size : Fintype.card I = 2^30)
    (high : 2 * Fintype.card I < 3*t)
    (sf : t ≤ agreements f v) (sg : t ≤ agreements g v) (sh : t ≤ agreements h v)
    (fg : fewLabels D v f g) (fh : fewLabels D v f h) (gh : fewLabels D v g h) : False := by
  obtain ⟨i, a, b, c⟩ := triple_hit high sf sg sh
  let y := D i ^ (2^27 : ℕ)
  have p := rest_le fg i a b
  have q := rest_le fh i a c
  have r := rest_le gh i b c
  have m := fibre_card D (m := 2^27) (by decide) y
  have loc (j : I) (_ : j ∈ (univ : Finset I)) :
      (if f j = v j then 1 else 0) + (if g j = v j then 1 else 0) +
      (if h j = v j then 1 else 0) ≤ (1 : ℕ) +
      2 * (if D j ^ (2^27 : ℕ) = y then 1 else 0) +
      (if D j ^ (2^27 : ℕ) ≠ y ∧ f j = v j ∧ g j = v j then 1 else 0) +
      (if D j ^ (2^27 : ℕ) ≠ y ∧ f j = v j ∧ h j = v j then 1 else 0) +
      (if D j ^ (2^27 : ℕ) ≠ y ∧ g j = v j ∧ h j = v j then 1 else 0) := by
    grind
  have count := sum_le_sum loc
  rw [agreements_eq] at sf sg sh
  simp only [rest, card_filter] at sf sg sh p q r m
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    Nat.cast_id, mul_one, y] at count
  unfold y at m
  omega

/-- If each pair has such a coordinate, the entire family has size
at most two. Both the coordinate and the exponent may vary by pair. -/
theorem two_per_family (size : Fintype.card I = 2^30) (nonzero : ∀ i, D i ≠ 0)
    (L : Finset (I → W → F)) {t : ℕ} (high : 2 * Fintype.card I < 3*t)
    (score : ∀ a ∈ L, t ≤ agreements a v)
    (sparse : ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      ∃ (w : W) (r : ℕ) (Q : Polynomial F), Q ≠ 0 ∧ Q.natDegree ≤ 3 ∧
        ∀ i, a i w - b i w = D i ^ r * Q.eval (D i ^ (2^27 : ℕ))) :
    L.card ≤ 2 := by
  classical
  have labels {a b} (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) : fewLabels D v a b := by
    obtain ⟨w, r, Q, nz, deg, eq⟩ := sparse a ha b hb ne
    exact (cubic_of_difference w r Q nz deg nonzero eq).few
  by_contra! large
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < L.card by omega)
  have h1 := card_erase_of_mem ha
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (L.erase a).card by omega)
  have h2 := card_erase_of_mem hb
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((L.erase a).erase b).card by omega)
  obtain ⟨ba, bL⟩ := mem_erase.mp hb
  obtain ⟨cb, hca⟩ := mem_erase.mp hc
  obtain ⟨ca, cL⟩ := mem_erase.mp hca
  exact no_triangle size high (score c cL) (score b bL) (score a ha)
    (labels cL bL cb) (labels cL ha ca) (labels bL ha ba)

#print axioms two_per_family
#print axioms no_triangle
end ProximityGap.ListSidon
