/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicFewTags

/-! # The one-active-tag sector of the ordinary scalar code

An eight-support block cover and three seven-side covers suffice. Including
the one exceptional seed gives 30, so the kernel proof works from q>=31.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma dot_add (h a b : Quad F) : dot h (a+b) = dot h a + dot h b := by
  simp [dot]; ring
lemma dot_smul (h a : Quad F) (t : F) : dot h (t • a) = t * dot h a := by
  simp [dot,smul_eq_mul]; ring
lemma dot_sub (h a b : Quad F) : dot h (a-b) = dot h a - dot h b := by
  simp [dot]; ring

/-- A nonzero normal annihilating any two quadratics. No rank hypothesis. -/
lemma exists_normal (A B : Quad F) : ∃ h : Quad F, h ≠ 0 ∧ dot h A = 0 ∧ dot h B = 0 := by
  let L : Quad F →ₗ[F] (F × F) :=
    { toFun := fun h => (dot h A,dot h B)
      map_add' := by intro a b; ext <;> simp [dot] <;> ring
      map_smul' := by intro a b; ext <;> simp [dot,smul_eq_mul] <;> ring }
  have hd : Module.finrank F (F × F) < Module.finrank F (Quad F) := by
    simp [Quad,Module.finrank_prod]
  have hn : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd
  obtain ⟨h,hh,hn⟩ := L.ker.ne_bot_iff.mp hn
  exact ⟨h,hn,(Prod.mk.inj (show (dot h A,dot h B) = (0,0) from hh)).1,
    (Prod.mk.inj (show (dot h A,dot h B) = (0,0) from hh)).2⟩

def residual (i : Option F) (k : Fin 3) (z : Syn F) : Quad F := z.2-z.1 i • vertex i k

lemma residual_comb (i : Option F) (k : Fin 3) (u v : Syn F) (s : Option F) :
    residual i k (combSyn u v s) = generator s 0 • residual i k u + generator s 1 • residual i k v := by
  simp only [residual,combSyn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply]
  module

def localSupport (i : Option F) (P : Finset (Fin 3)) : Finset (Coord F) :=
  P.image (fun k => (i,k))
def mixedSupport (i : Option F) (l : Fin 3) (j : Option F) (k : Fin 3) : Finset (Coord F) :=
  insert (i,l) (pairSupport j k)

lemma same_block_local (T : Finset (Coord F)) (i : Option F) (h : ∀ c ∈ T, c.1 = i) :
    localSupport i (T.image Prod.snd) = T := by
  ext c
  simp only [localSupport,Finset.mem_image]
  constructor
  · rintro ⟨k,⟨d,hd,hdk⟩,rfl⟩
    have he : (i,k) = d := Prod.ext (h d hd).symm hdk.symm
    rwa [he]
  · intro hc
    exact ⟨c.2,⟨c,hc,rfl⟩,Prod.ext (h c hc).symm rfl⟩

/-- Every minimal nonexceptional one-tag representation has one of the
local or singleton-plus-pair layouts. -/
lemma one_tag_layout (u v : Syn F) (s i : Option F) (hA : active u v = {i})
    (hs : s ∉ exceptional u v) (T : Finset (Coord F)) (hT : T.card ≤ 3)
    (e : Coord F → F) (he : ∀ c ∉ T, e c = 0) (hn : ∀ c ∈ T, e c ≠ 0)
    (hsy : checkMap e = combSyn u v s) :
    (∃ P : Finset (Fin 3), T = localSupport i P) ∨
      ∃ l j k, j ≠ i ∧ T = mixedSupport i l j k := by
  classical
  by_cases hall : ∀ c ∈ T, c.1 = i
  · exact Or.inl ⟨T.image Prod.snd,(same_block_local T i hall).symm⟩
  · right
    push_neg at hall
    obtain ⟨c,hc,hci⟩ := hall
    have hciA : c.1 ∉ active u v := by simp [hA,hci]
    obtain ⟨d,hd,hdc,hdtag⟩ := single_zero_tag_other T e he c hc
      (by rw [hsy]; exact inactive_zero u v s c.1 hciA) (hn c hc)
    have hiA : i ∈ active u v := by simp [hA]
    have hi : i ∈ T.image Prod.fst := tag_mem_image T e he i
      (by rw [hsy]; exact active_nonzero u v s hs i hiA)
    obtain ⟨a,ha,hai⟩ := Finset.mem_image.mp hi
    have hac : a ≠ c := fun h => hci ((congrArg Prod.fst h).symm.trans hai)
    have had : a ≠ d := fun h => hci (hdtag.symm.trans ((congrArg Prod.fst h).symm.trans hai))
    have hsub : ({a,c,d} : Finset (Coord F)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({a,c,d} : Finset (Coord F)).card = 3 := by simp [hac,had,hdc.symm]
    have hTeq : T = {a,c,d} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨k,hk⟩ := pair_of_two ({c,d} : Finset (Coord F)) c.1
      (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; rfl; exact hdtag)
      (by simp [hdc.symm])
    refine ⟨a.2,c.1,k,hci,?_⟩
    have heqa : a = (i,a.2) := Prod.ext hai rfl
    rw [hTeq,heqa]
    change insert (i,a.2) {c,d} = insert (i,a.2) (pairSupport c.1 k)
    rw [hk]

/-- The quadratic residual of a mixed minimal layout is its other-block side. -/
lemma mixed_residual (i : Option F) (l : Fin 3) (j : Option F) (k : Fin 3)
    (hji : j ≠ i) (e : Coord F → F)
    (he : ∀ c ∉ mixedSupport i l j k, e c = 0) (hz : (checkMap e).1 j = 0) :
    residual i l (checkMap e) = e (j,rightVertex k) • (edgeScale (F := F) k • side k j) := by
  have hlr : leftVertex k ≠ rightVertex k := by fin_cases k <;> decide
  have haL : (i,l) ≠ (j,leftVertex k) := fun h => hji (congrArg Prod.fst h).symm
  have haR : (i,l) ≠ (j,rightVertex k) := fun h => hji (congrArg Prod.fst h).symm
  have hLR : (j,leftVertex k) ≠ (j,rightVertex k) := by simpa using hlr
  have hew : e = Pi.single (i,l) (e (i,l)) +
      Pi.single (j,leftVertex k) (e (j,leftVertex k)) +
      Pi.single (j,rightVertex k) (e (j,rightVertex k)) := by
    funext c
    by_cases ha : c = (i,l)
    · subst c; simp [Pi.single_eq_of_ne haL,Pi.single_eq_of_ne haR]
    · by_cases hL : c = (j,leftVertex k)
      · subst c; simp [Pi.single_eq_of_ne haL.symm,Pi.single_eq_of_ne hLR]
      · by_cases hR : c = (j,rightVertex k)
        · subst c; simp [Pi.single_eq_of_ne haR.symm,Pi.single_eq_of_ne hLR.symm]
        · simp [Pi.single_eq_of_ne ha,Pi.single_eq_of_ne hL,Pi.single_eq_of_ne hR,
            he c (by simp [mixedSupport,pairSupport,ha,hL,hR])]
  have hs : checkMap e = e (i,l) • column (i,l) +
      e (j,leftVertex k) • column (j,leftVertex k) +
      e (j,rightVertex k) • column (j,rightVertex k) := by
    conv_lhs => rw [hew]
    rw [map_add,map_add,checkMap_single,checkMap_single,checkMap_single]
  have hsum : e (j,leftVertex k)+e (j,rightVertex k)=0 := by
    rw [hs] at hz
    simpa [column,Pi.single_eq_of_ne hji,smul_eq_mul] using hz
  rw [← edge_identity,hs]
  have hL : e (j,leftVertex k) = -e (j,rightVertex k) := by linear_combination hsum
  simp only [residual,column,Prod.smul_mk,Prod.mk_add_mk,Pi.add_apply,Pi.smul_apply]
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne hji.symm,smul_eq_mul,mul_one,mul_zero,add_zero]
  rw [hL]
  module

abbrev OneCover (F : Type) := Finset (Fin 3) ⊕ (Fin 3 × (Fin 3 × Option F))
open Classical in
noncomputable def oneCandidates (h : Fin 3 → Quad F) : Finset (OneCover F) :=
  Finset.univ.filter (fun c => match c with
    | Sum.inl _ => True
    | Sum.inr (l,k,j) => dot (h l) (side k j) = 0)

def oneSpace (i : Option F) (c : OneCover F) : Submodule F (Syn F) :=
  match c with
  | Sum.inl P => erasedSpace (localSupport i P)
  | Sum.inr (l,k,j) => erasedSpace (mixedSupport i l j k)

lemma oneCandidates_card (h : Fin 3 → Quad F) (hn : ∀ l, h l ≠ 0) (h2 : (2 : F) ≠ 0) :
    (oneCandidates h).card ≤ 29 := by
  classical
  have heq : (oneCandidates h).card = 8 +
      ∑ l : Fin 3, ∑ k : Fin 3,
        (Finset.univ.filter (fun j : Option F => dot (h l) (side k j) = 0)).card := by
    simp only [oneCandidates,Finset.card_eq_sum_ones,Finset.sum_filter,
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_option]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    · split_ifs <;> rfl
    · apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> rfl
  rw [heq]
  have hh := Finset.sum_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin 3))) =>
    side_label_count_le_seven (h l) (hn l) h2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  omega

open Classical in
/-- All one-active-tag inputs have at most 30 bad seeds, uniformly in q. -/
theorem one_tag_count_le_30 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (hm : (active u v).card = 1) :
    (Finset.univ.filter (Bad u v)).card ≤ 30 := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hm
  have hex (l : Fin 3) := exists_normal (residual i l u) (residual i l v)
  choose h hn hu hv using hex
  have hb := bad_count_of_cover u v (oneCandidates h) (oneSpace i) ?_
  · have hc := oneCandidates_card h hn h2
    omega
  · intro s hs hexc
    obtain ⟨E,hE,hh,hnj⟩ := hs
    obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
    obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
    have hmT : combSyn u v s ∈ erasedSpace T := (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
    have hnT' := shrink_nonjoint hTE u v hnj
    rcases one_tag_layout u v s i hi hexc T (hTc.trans hE) e heT hnT hsy with
      ⟨P,hP⟩ | ⟨l,j,k,hji,hP⟩
    · refine ⟨Sum.inl P,by simp [oneCandidates],?_,?_⟩
      · simpa only [oneSpace,← hP] using hmT
      · simpa only [oneSpace,← hP] using hnT'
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
      refine ⟨Sum.inr (l,k,j),by simp [oneCandidates,hd],?_,?_⟩
      · simpa only [oneSpace,← hP] using hmT
      · simpa only [oneSpace,← hP] using hnT'

#print axioms exists_normal
#print axioms oneCandidates_card
#print axioms one_tag_count_le_30
end ScalarConic
