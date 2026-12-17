/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicSparse

/-! # Complete scalar upper bound for every zero-tag syndrome pair

This includes all scalar erased sets of size at most three; it is not a
restriction to erasing whole blocks or to the particular lower witness.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma combSyn_zero_tag (A B : Quad F) (s : Option F) :
    (combSyn (0,A) (0,B) s).1 = 0 := by simp [combSyn]

lemma ev_combSyn_zero_tag (A B : Quad F) (s i : Option F) :
    ev i (combSyn (0,A) (0,B) s).2 = pairing s (ev i A) (ev i B) := by
  cases s <;> simp [combSyn,generator,pairing,ev_add,ev_smul]

lemma no_incidence_joint (A B : Quad F) (s : Option F)
    (hn : ¬ IncidenceBad A B s) (i : Option F)
    (hh : ev i (combSyn (0,A) (0,B) s).2 = 0) : ev i A = 0 ∧ ev i B = 0 := by
  rw [ev_combSyn_zero_tag] at hh
  by_contra h
  simp only [not_and_or] at h
  exact hn ⟨i,hh,h⟩

/-- Full scalar sparse-syndrome badness equals factor-plane incidence when the
input tags vanish. This is valid over all finite characteristics except 2,3. -/
theorem zero_bad_iff_incidence (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A B : Quad F) (s : Option F) : Bad (0,A) (0,B) s ↔ IncidenceBad A B s := by
  constructor
  · rintro ⟨E,hE,hh,hn⟩
    by_contra hno
    obtain ⟨e,he,hsy⟩ := (mem_erasedSpace E _).mp hh
    obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
    have hT : T.card ≤ 3 := hTc.trans hE
    have hm : combSyn (0,A) (0,B) s ∈ erasedSpace T :=
      (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
    have hnj := shrink_nonjoint hTE (0,A) (0,B) hn
    have hz : (checkMap e).1 = 0 := by rw [hsy,combSyn_zero_tag]
    by_cases hne : T.Nonempty
    · obtain ⟨c,hc⟩ := hne
      have hone := zero_tag_one_block T hT e heT hnT hz c hc
      obtain ⟨d,hd,hdc,_⟩ := zero_tag_other T e heT hz c hc (hnT c hc)
      have htwo : 2 ≤ T.card := by
        have hsub : ({c,d} : Finset (Coord F)) ⊆ T := by simp [Finset.insert_subset_iff,hc,hd]
        have hcard := Finset.card_le_card hsub
        simpa [hdc.symm] using hcard
      have hcases : T.card = 2 ∨ T.card = 3 := by omega
      rcases hcases with hcard | hcard
      · obtain ⟨k,hk⟩ := pair_of_two T c.1 hone hcard
        rw [hk] at hm hnj
        have heq : combSyn (0,A) (0,B) s = (0,(combSyn (0,A) (0,B) s).2) :=
          Prod.ext (combSyn_zero_tag A B s) rfl
        rw [heq,zero_mem_pair_iff h2 h3] at hm
        have hi := no_incidence_joint A B s hno c.1 hm.1
        have hj := no_incidence_joint A B s hno (otherFactor c.1 k) hm.2
        apply hnj.elim
        · intro h; exact h ((zero_mem_pair_iff h2 h3 c.1 k A).mpr ⟨hi.1,hj.1⟩)
        · intro h; exact h ((zero_mem_pair_iff h2 h3 c.1 k B).mpr ⟨hi.2,hj.2⟩)
      · have hk := full_of_three T c.1 hone hcard
        rw [hk] at hm hnj
        have heq : combSyn (0,A) (0,B) s = (0,(combSyn (0,A) (0,B) s).2) :=
          Prod.ext (combSyn_zero_tag A B s) rfl
        rw [heq,mem_fullBlock_iff h2] at hm
        have hi := no_incidence_joint A B s hno c.1 hm
        apply hnj.elim
        · intro h; exact h ((mem_fullBlock_iff h2 c.1 A).mpr hi.1)
        · intro h; exact h ((mem_fullBlock_iff h2 c.1 B).mpr hi.2)
    · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have he0 : e = 0 := by ext c; exact heT c (by simp [hTempty])
      have hs0 : combSyn (0,A) (0,B) s = 0 := by rw [← hsy,he0,map_zero]
      have hall (i : Option F) : ev i A = 0 ∧ ev i B = 0 :=
        no_incidence_joint A B s hno i (by rw [hs0]; cases i <;> simp [ev])
      have hA : A = 0 := ev_separates A (fun i => (hall i).1)
      have hB : B = 0 := ev_separates B (fun i => (hall i).2)
      subst A; subst B
      exact hn.elim (fun h => h (Submodule.zero_mem _)) (fun h => h (Submodule.zero_mem _))
  · rintro ⟨i,hh,hn⟩
    refine ⟨fullBlock i,by rw [fullBlock_card],?_,?_⟩
    · have heq : combSyn (0,A) (0,B) s = (0,(combSyn (0,A) (0,B) s).2) :=
        Prod.ext (combSyn_zero_tag A B s) rfl
      rw [heq,mem_fullBlock_iff h2,ev_combSyn_zero_tag]
      exact hh
    · simpa only [mem_fullBlock_iff h2] using hn

open Classical in
/-- All scalar input words with zero syndrome tags satisfy the sharp q bound. -/
theorem zero_tag_count_le (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (u : Fin 2 → Coord F → F) (htag : ∀ j, (checkMap (u j)).1 = 0) :
    (Finset.univ.filter (genMCAEvent (generator (F := F))
      (code (F := F) : Set (Coord F → F)) (radius F) u)).card ≤ Fintype.card F := by
  have he (j : Fin 2) : checkMap (u j) = (0,(checkMap (u j)).2) := Prod.ext (htag j) rfl
  simp only [event_iff_bad]
  rw [he 0,he 1]
  simp only [zero_bad_iff_incidence h2 h3]
  exact incidence_count_le h2 _ _

lemma base_event_iff (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (s : Option F) :
    genMCAEvent (generator (F := F)) (code (F := F) : Set (Coord F → F))
      (radius F) baseStack s ↔ s ≠ some 0 := by
  rw [event_iff_bad]
  simp only [baseStack,Matrix.cons_val_zero,Matrix.cons_val_one,checkMap_lift h2]
  rw [zero_bad_iff_incidence h2 h3]
  have h := ConicGenerator.base_event_iff (F := F) s
  rw [ConicGenerator.event_iff_incidence] at h
  simpa only [ConicGenerator.baseStack,Matrix.cons_val_zero,Matrix.cons_val_one,
    ConicGenerator.syndrome_lift] using h

open Classical in
lemma base_count_eq (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (Finset.univ.filter (genMCAEvent (generator (F := F)) (code (F := F) : Set (Coord F → F))
      (radius F) baseStack)).card = Fintype.card F := by
  simp only [base_event_iff h2 h3]
  rw [Finset.filter_ne']
  simp

/-- The scalar lower bound concerns the worst case over ALL scalar inputs. -/
theorem eps_base_ge (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (Fintype.card F : ℝ≥0∞)/(Fintype.card F+1) ≤
      epsMCAGen (generator (F := F)) (code (F := F) : Set (Coord F → F)) (radius F) := by
  classical
  have h := le_iSup (fun u : Fin 2 → Coord F → F =>
      Pr_{let s ← $ᵖ (Option F)}[genMCAEvent (generator (F := F))
        (code (F := F) : Set (Coord F → F)) (radius F) u s]) baseStack
  rw [Pr_uniform_eq_natCast_div,base_count_eq h2 h3,Fintype.card_option,
    Nat.cast_add,Nat.cast_one] at h
  exact h

#print axioms zero_bad_iff_incidence
#print axioms zero_tag_count_le
#print axioms base_count_eq
#print axioms eps_base_ge
end ScalarConic
