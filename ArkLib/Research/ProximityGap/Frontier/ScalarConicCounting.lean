/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicSparse

/-! # Projective tag counting for ordinary scalar MCA -/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open Classical in
def active (u v : Syn F) : Finset (Option F) := Finset.univ.filter (fun i => u.1 i ≠ 0 ∨ v.1 i ≠ 0)

lemma mem_active (u v : Syn F) (i : Option F) :
    i ∈ active u v ↔ u.1 i ≠ 0 ∨ v.1 i ≠ 0 := by
  classical
  simp [active]

lemma tag_comb (u v : Syn F) (s i : Option F) :
    (combSyn u v s).1 i = pairing s (u.1 i) (v.1 i) := by
  cases s <;> simp [combSyn,generator,pairing]

/-- Any nonzero tag needs a used column in that block. -/
lemma tag_mem_image (E : Finset (Coord F)) (e : Coord F → F)
    (he : ∀ c ∉ E, e c = 0) (i : Option F) (hi : (checkMap e).1 i ≠ 0) :
    i ∈ E.image Prod.fst := by
  by_contra hn
  apply hi
  rw [checkMap_tag_sum E e he]
  apply Finset.sum_eq_zero
  intro c hc
  have hn' : c.1 ≠ i := fun h => hn (Finset.mem_image.mpr ⟨c,hc,h⟩)
  simp [hn']

open Classical in
lemma nonzero_tag_count_le_three (u v : Syn F) (s : Option F) (hs : Bad u v s) :
    ((active u v).filter (fun i => (combSyn u v s).1 i ≠ 0)).card ≤ 3 := by
  obtain ⟨E,hE,hh,_⟩ := hs
  obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
  have hsub : (active u v).filter (fun i => (combSyn u v s).1 i ≠ 0) ⊆ E.image Prod.fst := by
    intro i hi
    exact tag_mem_image E e he i (by simpa [hsy] using (Finset.mem_filter.mp hi).2)
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hE)

open Classical in
lemma tag_zero_count_le_one (u v : Syn F) (i : Option F) (hi : i ∈ active u v) :
    (Finset.univ.filter (fun s : Option F => (combSyn u v s).1 i = 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  exact pairing_unique ((mem_active u v i).mp hi)
    (by simpa [tag_comb] using (Finset.mem_filter.mp hs).2)
    (by simpa [tag_comb] using (Finset.mem_filter.mp ht).2)

open Classical in
def exceptional (u v : Syn F) : Finset (Option F) :=
  Finset.univ.filter (fun s => ∃ i ∈ active u v, (combSyn u v s).1 i = 0)

open Classical in
theorem exceptional_count_le (u v : Syn F) : (exceptional u v).card ≤ (active u v).card := by
  have hh := Finset.card_mul_le_card_mul (s := exceptional u v) (t := active u v)
    (m := 1) (n := 1) (fun s i => (combSyn u v s).1 i = 0) ?_ ?_
  · simpa using hh
  · intro s hs
    obtain ⟨i,hi,hz⟩ := (Finset.mem_filter.mp hs).2
    apply Finset.one_le_card.mpr
    exact ⟨i,by simp [Finset.bipartiteAbove,hi,hz]⟩
  · intro i hi
    apply (Finset.card_le_card (show (exceptional u v).bipartiteBelow
      (fun s i => (combSyn u v s).1 i = 0) i ⊆
        Finset.univ.filter (fun s : Option F => (combSyn u v s).1 i = 0) from ?_)).trans
      (tag_zero_count_le_one u v i hi)
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2⟩

open Classical in
/-- Exact tag-zero double count, valid for every number of active tags. -/
theorem active_tag_double_count (u v : Syn F) :
    (Finset.univ.filter (Bad u v)).card * ((active u v).card-3) ≤ (active u v).card := by
  have hh := Finset.card_mul_le_card_mul
    (s := Finset.univ.filter (Bad u v)) (t := active u v)
    (m := (active u v).card-3) (n := 1) (fun s i => (combSyn u v s).1 i = 0) ?_ ?_
  · simpa using hh
  · intro s hs
    have hc := nonzero_tag_count_le_three u v s (Finset.mem_filter.mp hs).2
    have heq := Finset.card_filter_add_card_filter_not
      (s := active u v) (p := fun i => (combSyn u v s).1 i = 0)
    change (active u v).card-3 ≤ ((active u v).filter (fun i => (combSyn u v s).1 i = 0)).card
    simp only [ne_eq] at hc
    omega
  · intro i hi
    apply (Finset.card_le_card (show (Finset.univ.filter (Bad u v)).bipartiteBelow
      (fun s i => (combSyn u v s).1 i = 0) i ⊆
        Finset.univ.filter (fun s : Option F => (combSyn u v s).1 i = 0) from ?_)).trans
      (tag_zero_count_le_one u v i hi)
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2⟩

open Classical in
/-- The >=4-active-tag sector is unconditionally bounded by four bad seeds. -/
theorem many_tags_count_le_four (u v : Syn F) (h : 4 ≤ (active u v).card) :
    (Finset.univ.filter (Bad u v)).card ≤ 4 := by
  have hh := active_tag_double_count u v
  have hm : 1 ≤ (active u v).card-3 := by omega
  have he : (active u v).card = ((active u v).card-3)+3 := by omega
  by_contra hc
  have hc5 : 5 ≤ (Finset.univ.filter (Bad u v)).card := by omega
  have hmul := Nat.mul_le_mul_right ((active u v).card-3) hc5
  nlinarith

#print axioms exceptional_count_le
#print axioms active_tag_double_count
#print axioms many_tags_count_le_four
end ScalarConic
