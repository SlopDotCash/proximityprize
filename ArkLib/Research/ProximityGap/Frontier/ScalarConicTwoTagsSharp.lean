/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicThreeTagsSharp

/-! # Twenty bad seeds suffice for the two-tag sector

A nonjoint two-column support extends nonjointly to a three-column support.
The two possible extensions in one block have the original span as their
intersection: the three block columns plus one foreign column are independent.
Thus only the eighteen maximal patterns, and two tag zeros, are needed.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The check map is injective on a full block and one column of another block. -/
lemma four_column_kernel (h2 : (2 : F) ≠ 0) (i j : Option F) (hij : i ≠ j)
    (k : Fin 3) (e : Coord F → F)
    (he : ∀ c ∉ insert (j,k) (fullBlock i), e c = 0) (hz : checkMap e = 0) : e = 0 := by
  have hnot : (j,k) ∉ fullBlock i := by simp [mem_fullBlock,hij.symm]
  have hs : checkMap e = e (j,k) • column (j,k) + ∑ l : Fin 3, e (i,l) • column (i,l) := by
    rw [checkMap_eq_sum _ e he,Finset.sum_insert hnot]
    simp [fullBlock,Finset.sum_product]
  have hj := congrArg (fun z : Syn F => z.1 j) (hs.symm.trans hz)
  have hej : e (j,k) = 0 := by
    simpa [column,Fin.sum_univ_three,Pi.single_eq_of_ne hij.symm,smul_eq_mul] using hj
  have hsum : (∑ l : Fin 3, e (i,l) • column (i,l)) = 0 := by
    simpa [hej] using hs.symm.trans hz
  have hei := Fintype.linearIndependent_iff.mp (block_columns_independent h2 i) (fun l => e (i,l)) hsum
  funext c
  by_cases hc : c = (j,k)
  · simpa [hc] using hej
  · by_cases hi : c.1 = i
    · have heq : c = (i,c.2) := Prod.ext hi rfl
      exact (congrArg e heq).trans (hei c.2)
    · exact he c (by simp [hc,mem_fullBlock,hi])

/-- On a coordinate set with injective check map, erased spans preserve intersections. -/
lemma erased_inter_of_kernel (T E D : Finset (Coord F))
    (hinj : ∀ e : Coord F → F, (∀ c ∉ T, e c = 0) → checkMap e = 0 → e = 0)
    (hE : E ⊆ T) (hD : D ⊆ T) :
    erasedSpace E ⊓ erasedSpace D ≤ erasedSpace (E ∩ D) := by
  intro z hz
  obtain ⟨e,he,hze⟩ := (mem_erasedSpace _ _).mp hz.1
  obtain ⟨d,hd,hzd⟩ := (mem_erasedSpace _ _).mp hz.2
  have hed : e-d = 0 := hinj (e-d) (by
    intro c hc
    simp [he c (fun h => hc (hE h)),hd c (fun h => hc (hD h))]) (by simp [map_sub,hze,hzd])
  have heq : e = d := sub_eq_zero.mp hed
  apply (mem_erasedSpace _ _).mpr
  refine ⟨e,?_,hze⟩
  intro c hc
  by_cases hce : c ∈ E
  · have hcd : c ∉ D := fun hh => hc (Finset.mem_inter.mpr ⟨hce,hh⟩)
    rw [heq]
    exact hd c hcd
  · exact he c hce

lemma fin_three_other_two (a : Fin 3) :
    ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  fin_cases a <;> decide

/-- A two-column nonjoint support using two different blocks has a nonjoint
three-column extension on those same blocks. -/
lemma extend_two_nonjoint (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (E : Finset (Coord F)) (hc : E.card = 2) (ht : (E.image Prod.fst).card = 2)
    (hn : u ∉ erasedSpace E ∨ v ∉ erasedSpace E) :
    ∃ D : Finset (Coord F), E ⊆ D ∧ D.card = 3 ∧ D.image Prod.fst = E.image Prod.fst ∧
      (u ∉ erasedSpace D ∨ v ∉ erasedSpace D) := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hc
  have hij : x.1 ≠ y.1 := by
    intro he
    simp [he] at ht
  obtain ⟨b,c,hba,hca,hbc⟩ := fin_three_other_two x.2
  let E : Finset (Coord F) := {x,y}
  let D := insert (x.1,b) E
  let D' := insert (x.1,c) E
  let T := insert y (fullBlock x.1)
  have hbE : (x.1,b) ∉ E := by
    simp only [E,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun h => hba (congrArg Prod.snd h),by intro h; have he := congrArg (fun z : Coord F => z.1) h; exact hij he⟩
  have hcE : (x.1,c) ∉ E := by
    simp only [E,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun h => hca (congrArg Prod.snd h),by intro h; have he := congrArg (fun z : Coord F => z.1) h; exact hij he⟩
  have hbcd : (x.1,b) ≠ (x.1,c) := fun h => hbc (congrArg Prod.snd h)
  have hET : E ⊆ T := by
    intro z hz
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_insert_of_mem (by simp [mem_fullBlock])
    · exact Finset.mem_insert_self _ _
  have hDT : D ⊆ T := Finset.insert_subset (Finset.mem_insert_of_mem (by simp [mem_fullBlock])) hET
  have hD'T : D' ⊆ T := Finset.insert_subset (Finset.mem_insert_of_mem (by simp [mem_fullBlock])) hET
  have hinter : D ∩ D' = E := by
    ext z
    simp only [D,D',Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨ha | ha,hb | hb⟩
      · exact False.elim (hbcd (ha.symm.trans hb))
      · exact hb
      · exact ha
      · exact ha
    · exact fun hz => ⟨Or.inr hz,Or.inr hz⟩
  have hinj := four_column_kernel h2 x.1 y.1 hij y.2
  have hmeet : erasedSpace D ⊓ erasedSpace D' ≤ erasedSpace E := by
    rw [← hinter]
    exact erased_inter_of_kernel T D D' hinj hDT hD'T
  have hchoice : (u ∉ erasedSpace D ∨ v ∉ erasedSpace D) ∨
      (u ∉ erasedSpace D' ∨ v ∉ erasedSpace D') := by
    by_contra hh
    push_neg at hh
    exact hn.elim (fun h => h (hmeet ⟨hh.1.1,hh.2.1⟩))
      (fun h => h (hmeet ⟨hh.1.2,hh.2.2⟩))
  have hcardE : E.card = 2 := by simp [E,hxy]
  rcases hchoice with hh | hh
  · refine ⟨D,Finset.subset_insert _ _,?_,?_,hh⟩
    · rw [Finset.card_insert_of_notMem hbE,hcardE]
    · simp [D,E]
  · refine ⟨D',Finset.subset_insert _ _,?_,?_,hh⟩
    · rw [Finset.card_insert_of_notMem hcE,hcardE]
    · simp [D',E]

def maximalTwoPatterns : Finset (Finset (Fin 2 × Fin 3)) :=
  (patterns 2).filter (fun P => P.card = 3)

set_option maxRecDepth 100000 in
lemma maximalTwoPatterns_card : maximalTwoPatterns.card = 18 := by decide

set_option maxHeartbeats 800000 in
open Classical in
theorem two_tags_count_le_20 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (hm : (active u v).card = 2) :
    (Finset.univ.filter (Bad u v)).card ≤ 20 := by
  let f : Fin 2 → Option F := fun j => ((Finset.equivFinOfCardEq hm).symm j).val
  have hf : Function.Injective (fun c : Fin 2 × Fin 3 => (f c.1,c.2)) := by
    intro c d he
    apply Prod.ext
    · apply (Finset.equivFinOfCardEq hm).symm.injective
      exact Subtype.ext (congrArg Prod.fst he)
    · exact congrArg (fun z : Coord F => z.2) he
  let K := fun P : Finset (Fin 2 × Fin 3) => erasedSpace (P.image (fun c => (f c.1,c.2)))
  have hb := bad_count_of_cover u v maximalTwoPatterns K ?_
  · rw [maximalTwoPatterns_card,hm] at hb
    exact hb
  · intro s hs hexc
    obtain ⟨E,hE,hh,hn⟩ := hs
    obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
    obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
    have hT := hTc.trans hE
    have hTA := nonexceptional_blocks u v s hexc (by omega) T hT e heT hnT hsy
    have htc : (T.image Prod.fst).card = 2 := by rw [hTA,hm]
    have hlow : 2 ≤ T.card := by have hh := Finset.card_image_le (f := Prod.fst) (s := T); omega
    have hnT' := shrink_nonjoint hTE u v hn
    have hmemT : combSyn u v s ∈ erasedSpace T := (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
    obtain ⟨D,hTD,hDc,hDA,hnD⟩ : ∃ D : Finset (Coord F), T ⊆ D ∧ D.card = 3 ∧
        D.image Prod.fst = active u v ∧ (u ∉ erasedSpace D ∨ v ∉ erasedSpace D) := by
      by_cases hc : T.card = 3
      · exact ⟨T,Finset.Subset.refl _,hc,hTA,hnT'⟩
      · obtain ⟨D,hTD,hDc,hDA,hnD⟩ := extend_two_nonjoint h2 u v T (by omega) htc hnT'
        exact ⟨D,hTD,hDc,hDA.trans hTA,hnD⟩
    obtain ⟨P,hP,hPD⟩ := support_pattern (active u v) hm D hDc.le hDA
    have hPc : P.card = 3 := by
      rw [← Finset.card_image_of_injective P hf,hPD,hDc]
    have hPcand : P ∈ maximalTwoPatterns := Finset.mem_filter.mpr ⟨hP,hPc⟩
    refine ⟨P,hPcand,?_,?_⟩
    · dsimp only [K]
      rw [hPD]
      exact erasedSpace_mono hTD hmemT
    · dsimp only [K]
      rw [hPD]
      exact hnD

#print axioms four_column_kernel
#print axioms extend_two_nonjoint
#print axioms two_tags_count_le_20
end ScalarConic
