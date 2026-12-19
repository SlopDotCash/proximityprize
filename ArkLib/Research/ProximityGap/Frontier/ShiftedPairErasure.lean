/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A gap after the fourth punctured word

Four distinct polynomials near the same word force a larger distance to all
other polynomials. The word may therefore be erased or changed on a
bounded set without changing which four polynomials can occur in a quartet.
-/

namespace ProximityGap.ShiftedPairErasure

open Polynomial Finset

variable {F I : Type*} [Field F] [DecidableEq F] [DecidableEq I]

/-- Error coordinates in an arbitrary finite set. -/
def errors (S : Finset I) (x y : I → F) (f : F[X]) : Finset I :=
  S.filter fun a ↦ f.eval (x a) ≠ y a

/-- Agreement coordinates in an arbitrary finite set. -/
def hits (S : Finset I) (x y : I → F) (f : F[X]) : Finset I :=
  S.filter fun a ↦ f.eval (x a) = y a

private theorem shared {d : ℕ} (S : Finset I) (x y : I → F) (hx : Function.Injective x)
    {f g : F[X]} (hne : f ≠ g) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (hits S x y f ∩ hits S x y g).card ≤ d := by
  by_contra! hs
  let T := hits S x y f ∩ hits S x y g
  apply hne
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : T ↦ x i.val)
    (hx.comp Subtype.val_injective)
  · intro i
    obtain ⟨u,v⟩ := mem_inter.mp i.property
    exact (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
  · rw [Fintype.card_coe]
    exact max_lt (hf.trans_lt hs) (hg.trans_lt hs)

private theorem few {h : ℕ} (S : Finset I) (x y : I → F) (hx : Function.Injective x)
    (hs : S.card + 1 = 4*h) {f g : F[X]} (hne : f ≠ g)
    (hf : f.natDegree + 2 ≤ 2*h) (hg : g.natDegree + 2 ≤ 2*h)
    (ef : (errors S x y f).card ≤ h+1) (eg : (errors S x y g).card ≤ h+1) :
    (errors S x y f ∩ errors S x y g).card ≤ 1 := by
  have hshared := shared (d := 2*h-2) S x y hx hne (by omega) (by omega)
  have eq : hits S x y f ∩ hits S x y g = S \ (errors S x y f ∪ errors S x y g) := by
    ext i
    by_cases hi : i ∈ S <;> simp [hits, errors, hi]
  have sub : errors S x y f ∪ errors S x y g ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [eq, card_sdiff_of_subset sub] at hshared
  have := card_union_add_card_inter (errors S x y f) (errors S x y g)
  omega

private theorem four_counts {A B C D M : Finset I}
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : C ⊆ M) (hd : D ⊆ M)
    (ab : (A ∩ B).card ≤ 1) (ac : (A ∩ C).card ≤ 1) (ad : (A ∩ D).card ≤ 1)
    (bc : (B ∩ C).card ≤ 1) (bd : (B ∩ D).card ≤ 1) (cd : (C ∩ D).card ≤ 1) :
    A.card + B.card + C.card + D.card ≤ M.card + 6 := by
  have u := card_le_card (union_subset (union_subset (union_subset ha hb) hc) hd)
  have a := card_union_add_card_inter A B
  have b := card_union_add_card_inter (A ∪ B) C
  have c := card_union_add_card_inter (A ∪ B ∪ C) D
  have union_inter_distrib (U V W : Finset I) : (U ∪ V) ∩ W = U ∩ W ∪ V ∩ W := by
    ext i
    simp [or_and_right]
  rw [union_inter_distrib] at b
  rw [union_inter_distrib, union_inter_distrib] at c
  have b' := card_union_le (A ∩ C) (B ∩ C)
  have c' := card_union_le (A ∩ D ∪ B ∩ D) (C ∩ D)
  have c'' := card_union_le (A ∩ D) (B ∩ D)
  omega

/-- The gap extends to rational functions with denominator degree d.
Even simultaneous zeros of numerator and denominator count as hits. -/
theorem rationalGap {h d : ℕ} (S : Finset I) (x y : I → F) (hx : Function.Injective x)
    (hs : S.card + 1 = 4*h) (P : Fin 4 → F[X]) (hi : Function.Injective P)
    (hp : ∀ i, (P i).natDegree + 2 ≤ 2*h)
    (he : ∀ i, (errors S x y (P i)).card ≤ h+1)
    (f b : F[X]) (hf : f.natDegree + 2 ≤ 2*h+d) (hb : b.natDegree ≤ d)
    (hne : ∀ i, f ≠ b * P i) :
    3 * (hits S x (fun a ↦ b.eval (x a) * y a) f).card + 2 ≤ 8*h+4*d := by
  let M := hits S x (fun a ↦ b.eval (x a) * y a) f
  let E := fun i ↦ M ∩ errors S x y (P i)
  have low (i : Fin 4) : M.card + 2 ≤ (E i).card + 2*h+d := by
    have hu : E i ∪ (M ∩ hits S x y (P i)) = M := by
      ext j
      by_cases hj : j ∈ M
      · have hs' : j ∈ S := (mem_filter.mp hj).1
        by_cases h' : (P i).eval (x j) = y j <;> simp [E, hj, errors, hits, hs', h']
      · simp [E, hj]
    have hh : (M ∩ hits S x y (P i)).card ≤ 2*h+d-2 := by
      have sub : M ∩ hits S x y (P i) ⊆ M ∩ hits S x (fun a ↦ b.eval (x a) * y a) (b * P i) := by
        intro a ha
        obtain ⟨ha₁,ha₂⟩ := mem_inter.mp ha
        obtain ⟨ha₃,ha₄⟩ := mem_filter.mp ha₂
        exact mem_inter.mpr ⟨ha₁, mem_filter.mpr ⟨ha₃, by rw [eval_mul, ha₄]⟩⟩
      apply (card_le_card sub).trans
      apply shared S x _ hx (hne i) (by omega)
      have := hp i
      have := natDegree_mul_le (p := b) (q := P i)
      omega
    have hu' := card_union_le (E i) (M ∩ hits S x y (P i))
    rw [hu] at hu'
    omega
  have overlap (i j : Fin 4) (ij : i ≠ j) : (E i ∩ E j).card ≤ 1 := by
    apply le_trans _ (few S x y hx hs (hi.ne ij) (hp i) (hp j) (he i) (he j))
    exact card_le_card (inter_subset_inter inter_subset_right inter_subset_right)
  have sub (i : Fin 4) : E i ⊆ M := inter_subset_left
  have upper := four_counts (sub 0) (sub 1) (sub 2) (sub 3)
    (overlap 0 1 (by decide)) (overlap 0 2 (by decide)) (overlap 0 3 (by decide))
    (overlap 1 2 (by decide)) (overlap 1 3 (by decide)) (overlap 2 3 (by decide))
  have h₀ := low 0
  have h₁ := low 1
  have h₂ := low 2
  have h₃ := low 3
  change 3 * M.card + 2 ≤ 8*h+4*d
  omega

/-- A fifth polynomial can agree with the center on at most
`floor ((8*h-2)/3)` coordinates. -/
theorem gap {h : ℕ} (S : Finset I) (x y : I → F) (hx : Function.Injective x)
    (hs : S.card + 1 = 4*h) (P : Fin 4 → F[X]) (hi : Function.Injective P)
    (hp : ∀ i, (P i).natDegree + 2 ≤ 2*h)
    (he : ∀ i, (errors S x y (P i)).card ≤ h+1)
    (f : F[X]) (hf : f.natDegree + 2 ≤ 2*h) (hne : ∀ i, f ≠ P i) :
    3 * (hits S x y f).card + 2 ≤ 8*h := by
  simpa using rationalGap (d := 0) S x y hx hs P hi hp he f 1
    (by simpa using hf) (by simp) (by simpa using hne)

/-- A second word on a possibly different puncture agrees on the retained
coordinates. Every close polynomial for that word belongs to the original quartet. -/
theorem recover {h : ℕ} (S T R : Finset I) (x y z : I → F) (hx : Function.Injective x)
    (hs : S.card + 1 = 4*h) (ht : T.card + 1 = 4*h) (hr : R ⊆ S)
    (hts : 3 * (T \ R).card + 4 < h)
    (hyz : ∀ a ∈ R, y a = z a)
    (P : Fin 4 → F[X]) (hi : Function.Injective P)
    (hp : ∀ i, (P i).natDegree + 2 ≤ 2*h)
    (he : ∀ i, (errors S x y (P i)).card ≤ h+1)
    (f : F[X]) (hf : f.natDegree + 2 ≤ 2*h) (hclose : (errors T x z f).card ≤ h+1) :
    ∃ i, f = P i := by
  by_contra! hne
  have hgap := gap S x y hx hs P hi hp he f hf hne
  have sub : T ⊆ (T \ R) ∪ errors T x z f ∪ hits S x y f := by
    intro a ha
    by_cases h : a ∈ R
    · by_cases heval : f.eval (x a) = z a
      · exact mem_union_right _ (mem_filter.mpr ⟨hr h, heval.trans (hyz a h).symm⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha, heval⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ha, h⟩))
  have s₁ := card_le_card sub
  have s₂ := card_union_le ((T \ R) ∪ errors T x z f) (hits S x y f)
  have s₃ := card_union_le (T \ R) (errors T x z f)
  omega

/-- The erasure bound at the first named half-rate successor. -/
theorem firstPrime (S T R : Finset I) (x y z : I → F) (hx : Function.Injective x)
    (hs : S.card = 1073741823) (ht : T.card = 1073741823) (hr : R ⊆ S)
    (hts : (T \ R).card ≤ 89478483) (hyz : ∀ a ∈ R, y a = z a)
    (P : Fin 4 → F[X]) (hi : Function.Injective P)
    (hp : ∀ i, (P i).natDegree ≤ 536870910)
    (he : ∀ i, (errors S x y (P i)).card ≤ 268435457)
    (f : F[X]) (hf : f.natDegree ≤ 536870910) (hclose : (errors T x z f).card ≤ 268435457) :
    ∃ i, f = P i :=
  recover (h := 268435456) S T R x y z hx (by omega) (by omega) hr (by omega)
    hyz P hi (by intro i; have := hp i; omega) he f (by omega) hclose

#print axioms rationalGap
#print axioms gap
#print axioms recover
#print axioms firstPrime
end ProximityGap.ShiftedPairErasure
