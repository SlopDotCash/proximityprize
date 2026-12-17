/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicPairs
import ArkLib.Research.ProximityGap.Frontier.ScalarConicEvent

/-! # Minimal scalar errors with zero tags occupy just one block -/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma checkMap_eq_sum (E : Finset (Coord F)) (e : Coord F → F)
    (he : ∀ c ∉ E, e c = 0) : checkMap e = ∑ c ∈ E, e c • column c := by
  change (∑ c, e c • column c) = _
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => by rw [he c hc,zero_smul])

lemma checkMap_tag_sum (E : Finset (Coord F)) (e : Coord F → F)
    (he : ∀ c ∉ E, e c = 0) (i : Option F) :
    (checkMap e).1 i = ∑ c ∈ E, if c.1 = i then e c else 0 := by
  rw [checkMap_eq_sum E e he]
  simp only [Prod.fst_sum,Finset.sum_apply,column,Prod.smul_mk,Pi.smul_apply,
    Pi.single_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.1 = i
  · simp [h]
  · simp [h,Ne.symm h]

lemma zero_tag_other (E : Finset (Coord F)) (e : Coord F → F)
    (he : ∀ c ∉ E, e c = 0) (hz : (checkMap e).1 = 0)
    (c : Coord F) (hc : c ∈ E) (hn : e c ≠ 0) :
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

/-- A nonzero, minimal <=3-column zero-tag error has a single block. -/
theorem zero_tag_one_block (E : Finset (Coord F)) (hE : E.card ≤ 3)
    (e : Coord F → F) (he : ∀ c ∉ E, e c = 0)
    (hn : ∀ c ∈ E, e c ≠ 0) (hz : (checkMap e).1 = 0)
    (c : Coord F) (hc : c ∈ E) : ∀ d ∈ E, d.1 = c.1 := by
  intro d hd
  by_contra hdc
  obtain ⟨c',hc',hcc',htagc⟩ := zero_tag_other E e he hz c hc (hn c hc)
  obtain ⟨d',hd',hdd',htagd⟩ := zero_tag_other E e he hz d hd (hn d hd)
  have hcd : c ≠ d := fun h => hdc (congrArg Prod.fst h.symm)
  have hcd' : c ≠ d' := fun h => hdc (htagd.symm.trans (congrArg Prod.fst h.symm))
  have hc'd : c' ≠ d := fun h => hdc ((congrArg Prod.fst h).symm.trans htagc)
  have hc'd' : c' ≠ d' := fun h => hdc (htagd.symm.trans ((congrArg Prod.fst h).symm.trans htagc))
  have hfour : ({c,c',d,d'} : Finset (Coord F)).card = 4 := by
    simp [hcc'.symm,hdd'.symm,hcd,hcd',hc'd,hc'd']
  have hsub : ({c,c',d,d'} : Finset (Coord F)) ⊆ E := by
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hh := Finset.card_le_card hsub
  omega

/-- The actual nonzero coefficients define a smaller support with the same
syndrome; any previous nonjointness remains valid on this support. -/
theorem prune_support (E : Finset (Coord F)) (e : Coord F → F)
    (he : ∀ c ∉ E, e c = 0) :
    ∃ T : Finset (Coord F), T ⊆ E ∧ T.card ≤ E.card ∧
      (∀ c ∉ T, e c = 0) ∧ (∀ c ∈ T, e c ≠ 0) := by
  refine ⟨E.filter (fun c => e c ≠ 0),Finset.filter_subset _ _,Finset.card_filter_le _ _,?_,?_⟩
  · intro c hc
    by_cases h : c ∈ E
    · simpa [Finset.mem_filter,h] using hc
    · exact he c h
  · intro c hc; exact (Finset.mem_filter.mp hc).2

def fullBlock (i : Option F) : Finset (Coord F) := {i} ×ˢ Finset.univ

lemma mem_fullBlock (i : Option F) (c : Coord F) : c ∈ fullBlock i ↔ c.1 = i := by
  rcases c with ⟨j,k⟩
  simp [fullBlock,eq_comm]

lemma fullBlock_card (i : Option F) : (fullBlock i).card = 3 := by simp [fullBlock]

lemma mem_fullBlock_iff (h2 : (2 : F) ≠ 0) (i : Option F) (z : Quad F) :
    (0,z) ∈ erasedSpace (fullBlock i) ↔ ev i z = 0 := by
  have heq : (fullBlock i)ᶜ = support i := by
    ext c; simp [mem_fullBlock,mem_support]
  rw [← checkMap_lift h2 z,← agrees_iff,heq]
  simpa [checkMap_lift h2] using
    agrees_support_iff h2 (lift z) (by simp [checkMap_lift h2]) i

/-- A three-column subset of one block is the entire block. -/
lemma full_of_three (E : Finset (Coord F)) (i : Option F)
    (h : ∀ c ∈ E, c.1 = i) (hc : E.card = 3) : E = fullBlock i := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc; exact (mem_fullBlock i c).mpr (h c hc)
  · rw [fullBlock_card,hc]

/-- Every two-element subset of one block is one of the three edges. -/
lemma pair_of_two (E : Finset (Coord F)) (i : Option F)
    (h : ∀ c ∈ E, c.1 = i) (hc : E.card = 2) : ∃ k : Fin 3, E = pairSupport i k := by
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp hc
  have hct : c.1 = i := h c (by simp)
  have hdt : d.1 = i := h d (by simp)
  rcases c with ⟨ci,ck⟩
  rcases d with ⟨di,dk⟩
  simp only [Prod.fst] at hct hdt
  subst ci; subst di
  fin_cases ck <;> fin_cases dk <;> simp only [ne_eq,Prod.mk.injEq,true_and] at hcd
  all_goals first
    | exact False.elim (hcd trivial)
    | solve | refine ⟨0,?_⟩; ext c; simp [pairSupport,leftVertex,rightVertex] <;> tauto
    | solve | refine ⟨1,?_⟩; ext c; simp [pairSupport,leftVertex,rightVertex] <;> tauto
    | solve | refine ⟨2,?_⟩; ext c; simp [pairSupport,leftVertex,rightVertex] <;> tauto

#print axioms zero_tag_one_block
#print axioms prune_support
#print axioms pair_of_two
end ScalarConic
