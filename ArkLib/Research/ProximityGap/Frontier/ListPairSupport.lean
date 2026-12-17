/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListSidon

/-! # Two pairs in a high-agreement list need a large union of common hits

Count the sites missed by both members of a cross pair. For two
disjoint pairs, every site outside their common hits is missed by
one word from each pair. For adjacent pairs, either the shared word
misses or both other words miss. These statements use whole symbols
and therefore also apply to interleaved words.
-/

set_option autoImplicit false

namespace ProximityGap.ListSidon
open Finset

variable {X G : Type*} [Fintype X] [DecidableEq G]

/-- The sites where f misses the received word u. -/
def misses (u f : X → G) : Finset X := univ.filter fun x => f x ≠ u x

/-- All common hits of f and g are in Z. The words may still agree
outside Z when both miss the received word. -/
def Covered (u : X → G) (Z : Finset X) (f g : X → G) : Prop :=
  ∀ i, f i = u i → g i = u i → i ∈ Z

omit [Fintype X] [DecidableEq G] in
theorem Covered.symm {u f g : X → G} {Z : Finset X} (h : Covered u Z f g) :
    Covered u Z g f := fun i x y => h i y x

theorem misses_card (u a : X → G) :
    (misses u a).card + agreements a u = Fintype.card X := by
  rw [agreements_eq, Nat.add_comm]
  simpa only [misses, ne_eq, card_univ] using
    card_filter_add_card_filter_not (s := (univ : Finset X)) (p := fun x => a x = u x)

/-- The overlap of error sets is bounded by the pairwise agreement
budget, even if the scores of the two words differ. -/
theorem overlap [DecidableEq X] {u a b : X → G} {t K : ℕ}
    (sa : t ≤ agreements a u) (sb : t ≤ agreements b u) (ab : agreements a b ≤ K) :
    (misses u a ∩ misses u b).card + 2*t ≤ Fintype.card X + K := by
  have cov : univ ⊆ (misses u a ∪ misses u b) ∪ (univ.filter fun i => a i = b i) := by
    intro x _
    simp only [mem_union, mem_filter, mem_univ, true_and, misses]
    grind
  have h := (card_le_card cov).trans (card_union_le _ _)
  rw [card_univ, ← agreements_eq] at h
  have := card_union_add_card_inter (misses u a) (misses u b)
  have ma := misses_card u a
  have mb := misses_card u b
  omega

variable {L : Set (X → G)} {u a b c d : X → G} {Z : Finset X} {t K : ℕ}

theorem Covered.adjacent (ab : Covered u Z a b) (ac : Covered u Z a c)
    (sa : t ≤ agreements a u) (sb : t ≤ agreements b u) (sc : t ≤ agreements c u)
    (bc : agreements b c ≤ K) :
    3*t ≤ Fintype.card X + K + Z.card := by
  classical
  have cov : univ ⊆ Z ∪ (misses u a ∪ (misses u b ∩ misses u c)) := by
    intro i _
    simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and, misses]
    specialize ab i
    specialize ac i
    grind
  have h := (card_le_card cov).trans (card_union_le _ _)
  rw [card_univ] at h
  have z := card_union_le (misses u a) (misses u b ∩ misses u c)
  have e := overlap sb sc bc
  have m := misses_card u a
  omega

/-- For two disjoint pairs only the four cross agreements enter. -/
theorem Covered.cross (ab : Covered u Z a b) (cd : Covered u Z c d)
    (sa : t ≤ agreements a u) (sb : t ≤ agreements b u)
    (sc : t ≤ agreements c u) (sd : t ≤ agreements d u)
    (ac : agreements a c ≤ K) (ad : agreements a d ≤ K)
    (bc : agreements b c ≤ K) (bd : agreements b d ≤ K) :
    8*t ≤ 3*Fintype.card X + 4*K + Z.card := by
  classical
  let A := misses u a ∩ misses u c
  let B := misses u a ∩ misses u d
  let C := misses u b ∩ misses u c
  let E := misses u b ∩ misses u d
  have cov : univ ⊆ Z ∪ ((A ∪ B) ∪ (C ∪ E)) := by
    intro i _
    simp only [A, B, C, E, misses, mem_union, mem_inter, mem_filter, mem_univ, true_and]
    specialize ab i
    specialize cd i
    grind
  have h := (card_le_card cov).trans (card_union_le _ _)
  rw [card_univ] at h
  have e := card_union_le (A ∪ B) (C ∪ E)
  have f := card_union_le A B
  have g := card_union_le C E
  have h₁ := overlap sa sc ac
  have h₂ := overlap sa sd ad
  have h₃ := overlap sb sc bc
  have h₄ := overlap sb sd bd
  simp only [A, B, C, E] at f g
  simp only [A, B, C, E] at e h
  omega

/-- A fixed set can cover the common hits of at most one unordered pair. -/
theorem unique_covered_pair
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ K)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (three : Fintype.card X + K + Z.card < 3*t)
    (four : 3*Fintype.card X + 4*K + Z.card < 8*t)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (ab : Covered u Z a b) (cd : Covered u Z c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have adj {f g h : X → G} (hf : f ∈ L) (hg : g ∈ L) (hh : h ∈ L)
      (fg : Covered u Z f g) (fh : Covered u Z f h) : g = h := by
    by_contra ne
    exact three.not_ge (fg.adjacent fh (score f hf) (score g hg) (score h hh) (dist g hg h hh ne))
  by_cases ac : a = c
  · subst c
    exact .inl ⟨rfl, adj ha hb hd ab cd⟩
  by_cases ad : a = d
  · subst d
    exact .inr ⟨rfl, adj ha hb hc ab cd.symm⟩
  have bc : b ≠ c := by
    rintro rfl
    exact ad (adj hb ha hd ab.symm cd)
  have bd : b ≠ d := by
    rintro rfl
    exact ac (adj hb ha hc ab.symm cd.symm)
  exact (four.not_ge (ab.cross cd (score a ha) (score b hb) (score c hc) (score d hd)
    (dist a ha c hc ac) (dist a ha d hd ad) (dist b hb c hc bc) (dist b hb d hd bd))).elim

variable {F W : Type*} [Field F] [DecidableEq F] [Fintype W]

/-- At half rate, 721,420,288 hits suffice. The grid may be any injection
and a hit means simultaneous agreement in every column. -/
theorem half_rate_unique_pair {D : X ↪ F} {v : X → W → F}
    (size : Fintype.card X = 2^30) (hits : 721420288 ≤ t) (small : Z.card ≤ 3 * 2^27)
    {f g h i : X → W → F}
    (hf : f ∈ evalList D (2^29) v t) (hg : g ∈ evalList D (2^29) v t)
    (hh : h ∈ evalList D (2^29) v t) (hi : i ∈ evalList D (2^29) v t)
    (fg : Covered v Z f g) (hi' : Covered v Z h i) :
    (f = h ∧ g = i) ∨ (f = i ∧ g = h) := by
  have sep : ∀ f ∈ evalList D (2^29) v t, ∀ g ∈ evalList D (2^29) v t,
      f ≠ g → agreements f g ≤ 2^29-1 := by
    intro x hx y hy xy
    have := evalList_dist hx hy xy
    omega
  exact unique_covered_pair sep (fun _ h => h.1) (by omega) (by omega) hf hg hh hi fg hi'

#print axioms unique_covered_pair
#print axioms half_rate_unique_pair
end ProximityGap.ListSidon
