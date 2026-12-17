/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicCounting

/-! # Two and three active tags: the uniform 27-support bound

This checks the original sufficient support count. The stronger 20 and 21
bounds in the written q>=23 theorem are separate refinements.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma single_zero_tag_other (E : Finset (Coord F)) (e : Coord F → F)
    (he : ∀ c ∉ E, e c = 0) (c : Coord F) (hc : c ∈ E)
    (hz : (checkMap e).1 c.1 = 0) (hn : e c ≠ 0) :
    ∃ d ∈ E, d ≠ c ∧ d.1 = c.1 := by
  by_contra! hall
  have hs := checkMap_tag_sum E e he c.1
  have hsum : (∑ d ∈ E, if d.1 = c.1 then e d else 0) = e c := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro d hd hdc; simp [hall d hd hdc]
    · exact fun h => False.elim (h hc)
  rw [hz,hsum] at hs
  exact hn hs.symm

lemma active_nonzero (u v : Syn F) (s : Option F) (hs : s ∉ exceptional u v)
    (i : Option F) (hi : i ∈ active u v) : (combSyn u v s).1 i ≠ 0 := by
  classical
  intro hz
  exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,hz⟩)

lemma inactive_zero (u v : Syn F) (s i : Option F) (hi : i ∉ active u v) :
    (combSyn u v s).1 i = 0 := by
  have hz : u.1 i = 0 ∧ v.1 i = 0 := by simpa [mem_active,not_or] using hi
  cases s <;> simp [tag_comb,pairing,hz.1,hz.2]

/-- Outside tag zeros, minimal supports with >=2 active tags use exactly
those active blocks. Inactive cancellation would require a fourth column. -/
theorem nonexceptional_blocks (u v : Syn F) (s : Option F)
    (hs : s ∉ exceptional u v) (hm : 2 ≤ (active u v).card)
    (T : Finset (Coord F)) (hT : T.card ≤ 3) (e : Coord F → F)
    (he : ∀ c ∉ T, e c = 0) (hn : ∀ c ∈ T, e c ≠ 0)
    (hsy : checkMap e = combSyn u v s) : T.image Prod.fst = active u v := by
  classical
  have hA : active u v ⊆ T.image Prod.fst := by
    intro i hi
    apply tag_mem_image T e he i
    rw [hsy]
    exact active_nonzero u v s hs i hi
  apply Finset.Subset.antisymm ?_ hA
  intro i hi
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hi
  by_contra hci
  obtain ⟨d,hd,hdc,htag⟩ := single_zero_tag_other T e he c hc
    (by rw [hsy]; exact inactive_zero u v s c.1 hci) (hn c hc)
  have hlt : (T.image Prod.fst).card < T.card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro heq
    have hinj := Finset.card_image_iff.mp heq
    exact hdc (hinj hd hc htag)
  have hsub : insert c.1 (active u v) ⊆ T.image Prod.fst := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
    · exact hA hi
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hci] at hcard
  omega

/-- Finite layouts, independent of the field size. -/
def patterns (m : ℕ) : Finset (Finset (Fin m × Fin 3)) :=
  Finset.univ.powerset.filter (fun E => E.card ≤ 3 ∧ E.image Prod.fst = Finset.univ)

set_option maxRecDepth 100000 in
lemma patterns_two : (patterns 2).card = 27 := by decide

set_option maxRecDepth 100000 in
lemma patterns_three : (patterns 3).card = 27 := by decide

/-- Relabeling active blocks gives exactly a finite support pattern. -/
lemma support_pattern {m : ℕ} (A : Finset (Option F)) (hm : A.card = m)
    (T : Finset (Coord F)) (hT : T.card ≤ 3) (hTA : T.image Prod.fst = A) :
    let f : Fin m → Option F := fun j => ((Finset.equivFinOfCardEq hm).symm j).val
    ∃ P ∈ patterns m, P.image (fun c => (f c.1,c.2)) = T := by
  classical
  intro f
  let P : Finset (Fin m × Fin 3) := Finset.univ.filter (fun c => (f c.1,c.2) ∈ T)
  have hinj : Function.Injective (fun c : Fin m × Fin 3 => (f c.1,c.2)) := by
    intro c d he
    apply Prod.ext
    · apply (Finset.equivFinOfCardEq hm).symm.injective
      exact Subtype.ext (congrArg Prod.fst he)
    · exact congrArg (fun z : Option F × Fin 3 => z.2) he
  have hPT : P.image (fun c => (f c.1,c.2)) = T := by
    ext c
    constructor
    · intro hc
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hd).2
    · intro hc
      have hA : c.1 ∈ A := by rw [← hTA]; exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
      let j := (Finset.equivFinOfCardEq hm) ⟨c.1,hA⟩
      have hj : f j = c.1 := by simp [f,j]
      refine Finset.mem_image.mpr ⟨(j,c.2),?_,?_⟩
      · simp [P,hj,hc]
      · exact Prod.ext hj rfl
  refine ⟨P,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_,?_⟩,hPT⟩
  · rw [← Finset.card_image_of_injective P hinj,hPT]
    exact hT
  · apply Finset.eq_univ_of_forall
    intro j
    have hj : f j ∈ A := ((Finset.equivFinOfCardEq hm).symm j).property
    rw [← hTA] at hj
    obtain ⟨c,hc,hcj⟩ := Finset.mem_image.mp hj
    refine Finset.mem_image.mpr ⟨(j,c.2),?_,rfl⟩
    have heq : (f j,c.2) = c := Prod.ext hcj.symm rfl
    simp [P,heq,hc]

open Classical in
/-- A finite family of nonjoint subspaces covers at most its cardinality,
plus the separately counted exceptional seeds. -/
theorem bad_count_of_cover {J : Type} [DecidableEq J]
    (u v : Syn F) (T : Finset J) (K : J → Submodule F (Syn F))
    (hcover : ∀ s, Bad u v s → s ∉ exceptional u v →
      ∃ j ∈ T, combSyn u v s ∈ K j ∧ (u ∉ K j ∨ v ∉ K j)) :
    (Finset.univ.filter (Bad u v)).card ≤ (active u v).card + T.card := by
  let B := Finset.univ.filter (fun s => Bad u v s ∧ s ∉ exceptional u v)
  have hb : B.card ≤ T.card := by
    have hh := Finset.card_mul_le_card_mul (s := B) (t := T) (m := 1) (n := 1)
      (fun s j => combSyn u v s ∈ K j ∧ (u ∉ K j ∨ v ∉ K j)) ?_ ?_
    · simpa using hh
    · intro s hs
      obtain ⟨j,hj,hmem,hn⟩ := hcover s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
      apply Finset.one_le_card.mpr
      exact ⟨j,Finset.mem_filter.mpr ⟨hj,hmem,hn⟩⟩
    · intro j _
      apply Finset.card_le_one.mpr
      intro s hs t ht
      have hss := (Finset.mem_filter.mp hs).2
      have htt := (Finset.mem_filter.mp ht).2
      exact nonjoint_unique (K j) u v hss.2 hss.1 htt.1
  have hsub : Finset.univ.filter (Bad u v) ⊆ exceptional u v ∪ B := by
    intro s hs
    by_cases he : s ∈ exceptional u v
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2,he⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (exceptional_count_le u v) hb))

open Classical in
theorem few_tags_count_le (u v : Syn F) {m : ℕ} (hm : (active u v).card = m)
    (hm2 : 2 ≤ m) :
    (Finset.univ.filter (Bad u v)).card ≤ m + (patterns m).card := by
  let f : Fin m → Option F := fun j => ((Finset.equivFinOfCardEq hm).symm j).val
  let K := fun P : Finset (Fin m × Fin 3) => erasedSpace (P.image (fun c => (f c.1,c.2)))
  suffices hh : (Finset.univ.filter (Bad u v)).card ≤ (active u v).card + (patterns m).card by
    simpa only [hm] using hh
  apply bad_count_of_cover u v (patterns m) K
  intro s hs hexc
  obtain ⟨E,hE,hh,hn⟩ := hs
  obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
  obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
  have hT := hTc.trans hE
  have hTA := nonexceptional_blocks u v s hexc (by omega) T hT e heT hnT hsy
  obtain ⟨P,hP,hPT⟩ := support_pattern (active u v) hm T hT hTA
  refine ⟨P,hP,?_,?_⟩
  · dsimp only [K]
    rw [hPT]
    exact (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
  · dsimp only [K]
    rw [hPT]
    exact shrink_nonjoint hTE u v hn

open Classical in
theorem two_tags_count_le_29 (u v : Syn F) (hm : (active u v).card = 2) :
    (Finset.univ.filter (Bad u v)).card ≤ 29 := by
  simpa [patterns_two] using few_tags_count_le u v hm (by decide)

open Classical in
theorem three_tags_count_le_30 (u v : Syn F) (hm : (active u v).card = 3) :
    (Finset.univ.filter (Bad u v)).card ≤ 30 := by
  simpa [patterns_three] using few_tags_count_le u v hm (by decide)

#print axioms patterns_two
#print axioms patterns_three
#print axioms two_tags_count_le_29
#print axioms three_tags_count_le_30
end ScalarConic
