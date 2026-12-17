/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicOneTagComplete

/-! # At most 23 bad seeds with one active tag

Outside the full block space all local supports are covered by that space.
Inside it the full support is joint, and all nine same-block mixed labels
can be discarded. This uses label counts, including repeated side directions.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def properLocalLabels : Finset (OneCover F) :=
  ((Finset.univ : Finset (Finset (Fin 3))).erase Finset.univ).image Sum.inl

lemma properLocalLabels_card : (properLocalLabels (F := F)).card = 7 := by
  rw [properLocalLabels,Finset.card_image_of_injective _ Sum.inl_injective]
  simp

lemma properLocalLabels_subset (h : Fin 3 → Quad F) :
    properLocalLabels ⊆ oneCandidates h := by
  classical
  intro c hc
  obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hc
  simp [oneCandidates]

lemma localSupport_full (i : Option F) : localSupport i Finset.univ = fullBlock i := by
  ext ⟨j,k⟩
  simp [localSupport,mem_fullBlock,eq_comm]

lemma localSupport_subset_full (i : Option F) (P : Finset (Fin 3)) :
    localSupport i P ⊆ fullBlock i := by
  intro c hc
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  simp [mem_fullBlock]

open Classical in
/-- When the input pair is not joint on the full active block, collapse all
local explanations to the same single candidate. -/
theorem one_tag_outside_count_le_23 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (i : Option F) (hi : active u v = {i})
    (hnj : u ∉ erasedSpace (fullBlock i) ∨ v ∉ erasedSpace (fullBlock i)) :
    (Finset.univ.filter (Bad u v)).card ≤ 23 := by
  have hm : (active u v).card = 1 := by simp [hi]
  have hex (l : Fin 3) := exists_normal (residual i l u) (residual i l v)
  choose h hn hu hv using hex
  let C := oneCandidates h \ properLocalLabels
  have hc : C.card ≤ 22 := by
    have hh := Finset.card_sdiff_add_card_eq_card (properLocalLabels_subset h)
    have hb := oneCandidates_card h hn h2
    rw [properLocalLabels_card] at hh
    dsimp [C]
    omega
  have hb := bad_count_of_cover u v C (oneSpace i) ?_
  · omega
  · intro s hs hexc
    obtain ⟨E,hE,hh,hne⟩ := hs
    obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
    obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
    have hmT : combSyn u v s ∈ erasedSpace T := (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
    have hnT' := shrink_nonjoint hTE u v hne
    rcases one_tag_layout u v s i hi hexc T (hTc.trans hE) e heT hnT hsy with
      ⟨P,hP⟩ | ⟨l,j,k,hji,hP⟩
    · refine ⟨Sum.inl Finset.univ,?_,?_,?_⟩
      · simp [C,oneCandidates,properLocalLabels]
      · change combSyn u v s ∈ erasedSpace (localSupport i Finset.univ)
        rw [localSupport_full]
        apply erasedSpace_mono (localSupport_subset_full i P)
        simpa only [← hP] using hmT
      · simpa only [oneSpace,localSupport_full] using hnj
    · have hjA : j ∉ active u v := by simp [hi,hji]
      have hz : (checkMap e).1 j = 0 := by rw [hsy]; exact inactive_zero u v s j hjA
      have hres := mixed_residual i l j k hji e (by simpa only [← hP] using heT) hz
      have hdot : dot (h l) (residual i l (checkMap e)) = 0 := by
        rw [hsy,residual_comb,dot_add,dot_smul,dot_smul,hu,hv]
        simp
      rw [hres,dot_smul,dot_smul] at hdot
      have heR : e (j,rightVertex k) ≠ 0 := hnT _ (by simp [hP,mixedSupport,pairSupport])
      have hd : dot (h l) (side k j) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left heR)).resolve_left (edgeScale_ne h2 k)
      refine ⟨Sum.inr (l,k,j),?_,?_,?_⟩
      · simp [C,oneCandidates,properLocalLabels,hd]
      · simpa only [oneSpace,← hP] using hmT
      · simpa only [oneSpace,← hP] using hnT'

def blockNormal (i : Option F) : Quad F :=
  match i with
  | none => (1,0,0)
  | some t => (t^2,-t,1)

lemma blockNormal_ne (i : Option F) : blockNormal i ≠ 0 := by
  cases i <;> simp [blockNormal]

lemma dot_blockNormal (i : Option F) (z : Quad F) : dot (blockNormal i) z = ev i z := by
  cases i <;> simp [blockNormal,dot,ev] <;> ring

lemma fullBlock_mem_ev (i : Option F) (z : Syn F) (hz : z ∈ erasedSpace (fullBlock i)) :
    ev i z.2 = 0 := by
  obtain ⟨e,he,rfl⟩ := (mem_erasedSpace _ _).mp hz
  apply ev_checkMap_supported
  intro c hc
  exact he c (by simpa only [mem_fullBlock] using (mem_support i c).mp hc)

lemma block_residual_dot (i : Option F) (l : Fin 3) (z : Syn F)
    (hz : z ∈ erasedSpace (fullBlock i)) : dot (blockNormal i) (residual i l z) = 0 := by
  rw [dot_blockNormal,residual]
  have he : ev i (z.2 - z.1 i • vertex i l) = ev i z.2 - z.1 i * ev i (vertex i l) := by
    cases i <;> simp [ev,smul_eq_mul] <;> ring
  rw [he,fullBlock_mem_ev i z hz,ev_vertex]
  simp

noncomputable def jointLocalLabels (i : Option F) : Finset (OneCover F) :=
  insert (Sum.inl Finset.univ)
    ((Finset.univ : Finset (Fin 3 × Fin 3)).image (fun p => Sum.inr (p.1,p.2,i)))

lemma jointLocalLabels_card (i : Option F) : (jointLocalLabels i).card = 10 := by
  have hinj : Function.Injective (fun p : Fin 3 × Fin 3 => (Sum.inr (p.1,p.2,i) : OneCover F)) := by
    intro p q h
    cases p; cases q
    simpa using h
  simp [jointLocalLabels,Finset.card_image_of_injective _ hinj]

lemma jointLocalLabels_subset (i : Option F) :
    jointLocalLabels i ⊆ oneCandidates (fun _ => blockNormal i) := by
  classical
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · simp [oneCandidates]
  · obtain ⟨⟨l,k⟩,_,rfl⟩ := Finset.mem_image.mp hc
    simp [oneCandidates,dot_blockNormal,(ev_side i k).1]

open Classical in
/-- Within the full block space, discard the joint full support and the
nine same-block mixed labels. Even retaining the empty local support gives 20. -/
theorem one_tag_inside_count_le_20 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (i : Option F) (hi : active u v = {i})
    (hu : u ∈ erasedSpace (fullBlock i)) (hv : v ∈ erasedSpace (fullBlock i)) :
    (Finset.univ.filter (Bad u v)).card ≤ 20 := by
  have hm : (active u v).card = 1 := by simp [hi]
  let h : Fin 3 → Quad F := fun _ => blockNormal i
  let C := oneCandidates h \ jointLocalLabels i
  have hc : C.card ≤ 19 := by
    have hh := Finset.card_sdiff_add_card_eq_card (jointLocalLabels_subset i)
    have hb := oneCandidates_card h (fun _ => blockNormal_ne i) h2
    rw [jointLocalLabels_card] at hh
    change (oneCandidates h \ jointLocalLabels i).card + 10 = (oneCandidates h).card at hh
    dsimp [C]
    omega
  have hb := bad_count_of_cover u v C (oneSpace i) ?_
  · omega
  · intro s hs hexc
    obtain ⟨E,hE,hh,hne⟩ := hs
    obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
    obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
    have hmT : combSyn u v s ∈ erasedSpace T := (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
    have hnT' := shrink_nonjoint hTE u v hne
    rcases one_tag_layout u v s i hi hexc T (hTc.trans hE) e heT hnT hsy with
      ⟨P,hP⟩ | ⟨l,j,k,hji,hP⟩
    · have hPu : P ≠ Finset.univ := by
        intro hp
        rw [hP,hp,localSupport_full] at hnT'
        exact hnT'.elim (fun hh => hh hu) (fun hh => hh hv)
      refine ⟨Sum.inl P,?_,?_,?_⟩
      · simp [C,oneCandidates,jointLocalLabels,hPu]
      · simpa only [oneSpace,← hP] using hmT
      · simpa only [oneSpace,← hP] using hnT'
    · have hjA : j ∉ active u v := by simp [hi,hji]
      have hz : (checkMap e).1 j = 0 := by rw [hsy]; exact inactive_zero u v s j hjA
      have hres := mixed_residual i l j k hji e (by simpa only [← hP] using heT) hz
      have hdot : dot (blockNormal i) (residual i l (checkMap e)) = 0 := by
        rw [hsy,residual_comb,dot_add,dot_smul,dot_smul,
          block_residual_dot i l u hu,block_residual_dot i l v hv]
        simp
      rw [hres,dot_smul,dot_smul] at hdot
      have heR : e (j,rightVertex k) ≠ 0 := hnT _ (by simp [hP,mixedSupport,pairSupport])
      have hd : dot (blockNormal i) (side k j) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left heR)).resolve_left (edgeScale_ne h2 k)
      refine ⟨Sum.inr (l,k,j),?_,?_,?_⟩
      · simp [C,h,oneCandidates,jointLocalLabels,hd,hji.symm]
      · simpa only [oneSpace,← hP] using hmT
      · simpa only [oneSpace,← hP] using hnT'

open Classical in
theorem one_tag_count_le_23 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (hm : (active u v).card = 1) :
    (Finset.univ.filter (Bad u v)).card ≤ 23 := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hm
  by_cases hh : u ∈ erasedSpace (fullBlock i) ∧ v ∈ erasedSpace (fullBlock i)
  · exact (one_tag_inside_count_le_20 h2 u v i hi hh.1 hh.2).trans (by decide)
  · exact one_tag_outside_count_le_23 h2 u v i hi (by simpa only [not_and_or] using hh)

#print axioms one_tag_outside_count_le_23
#print axioms one_tag_inside_count_le_20
#print axioms one_tag_count_le_23
end ScalarConic
