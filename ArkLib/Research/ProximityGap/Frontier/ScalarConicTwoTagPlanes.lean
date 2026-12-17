/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicTwoTagsSharp
import ArkLib.Research.ProximityGap.Frontier.ScalarConicOneTagSharp

/-! # A stronger sixteen-seed bound for the two-tag sector

For each doubled block, one singleton choice in the other block gives a
nonjoint full-block-plus-column space. Its three pair supports collapse to
one candidate. This reduces eighteen supports to fourteen, plus two tag zeros.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def extendedBlock (i j : Option F) (k : Fin 3) : Finset (Coord F) :=
  insert (j,k) (fullBlock i)

lemma extended_mem_ev (i j : Option F) (hij : i ≠ j) (k : Fin 3)
    (z : Syn F) (hz : z ∈ erasedSpace (extendedBlock i j k)) :
    ev i z.2 = z.1 j * ev i (vertex j k) := by
  obtain ⟨e,he,rfl⟩ := (mem_erasedSpace _ _).mp hz
  have hnot : (j,k) ∉ fullBlock i := by simp [mem_fullBlock,hij.symm]
  have hs : checkMap e = e (j,k) • column (j,k) + ∑ l : Fin 3, e (i,l) • column (i,l) := by
    rw [checkMap_eq_sum _ e he,extendedBlock,Finset.sum_insert hnot]
    simp [fullBlock]
  have ht : (checkMap e).1 j = e (j,k) := by
    rw [hs]
    simp [column,Fin.sum_univ_three,Pi.single_eq_of_ne hij.symm,smul_eq_mul]
  rw [ht]
  change evMap i (checkMap e) = _
  rw [hs,map_add,map_smul,map_sum]
  simp [evMap,ev_smul,ev_vertex,column]

lemma other_block_vertex_nonzero (h2 : (2 : F) ≠ 0) (i j : Option F) (hij : i ≠ j) :
    ∃ k : Fin 3, ev i (vertex j k) ≠ 0 := by
  by_contra hh
  push_neg at hh
  have hA := hh 1
  have hB := hh 2
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some b => simpa [ev,vertex] using hA
  | some a =>
    cases j with
    | none =>
      simp [ev,vertex] at hA hB
      exact h2 (by simpa [hA] using hB)
    | some b =>
      have hba : b-a ≠ 0 := sub_ne_zero.mpr (fun he => hij (congrArg some he.symm))
      have hA' : (b-a)*(b+1-a) = 0 := by
        simp [ev,vertex] at hA
        linear_combination hA
      have hB' : 2*(b-a)*(b+2-a) = 0 := by
        simp [ev,vertex] at hB
        linear_combination hB
      have h1 := (mul_eq_zero.mp hA').resolve_left hba
      have h2' := (mul_eq_zero.mp hB').resolve_left (mul_ne_zero h2 hba)
      exact one_ne_zero (show (1 : F) = 0 by linear_combination h2'-h1)

/-- Not all three extended spaces can contain a syndrome with nonzero foreign tag. -/
lemma extended_all_tag_zero (h2 : (2 : F) ≠ 0) (i j : Option F) (hij : i ≠ j)
    (z : Syn F) (hz : ∀ k, z ∈ erasedSpace (extendedBlock i j k)) : z.1 j = 0 := by
  by_contra ht
  have h0 := extended_mem_ev i j hij 0 z (hz 0)
  have hv0 : vertex j (0 : Fin 3) = 0 := by cases j <;> rfl
  have hev0 : ev i z.2 = 0 := by
    rw [hv0] at h0
    cases i <;> simpa [ev] using h0
  obtain ⟨k,hk⟩ := other_block_vertex_nonzero h2 i j hij
  have hh := extended_mem_ev i j hij k z (hz k)
  rw [hev0] at hh
  exact hk ((mul_eq_zero.mp hh.symm).resolve_left ht)

lemma exists_extended_nonjoint (h2 : (2 : F) ≠ 0) (i j : Option F) (hij : i ≠ j)
    (u v : Syn F) (hj : j ∈ active u v) :
    ∃ k, u ∉ erasedSpace (extendedBlock i j k) ∨ v ∉ erasedSpace (extendedBlock i j k) := by
  by_contra hh
  push_neg at hh
  have hu := extended_all_tag_zero h2 i j hij u (fun k => (hh k).1)
  have hv := extended_all_tag_zero h2 i j hij v (fun k => (hh k).2)
  exact ((mem_active u v j).mp hj).elim (fun h => h hu) (fun h => h hv)

def otherTwo (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0

lemma otherTwo_ne (d : Fin 2) : d ≠ otherTwo d := by fin_cases d <;> decide

def doubledSupport (f : Fin 2 → Option F) (d : Fin 2) (b k : Fin 3) : Finset (Coord F) :=
  insert (f (otherTwo d),b) (pairSupport (f d) k)

lemma doubled_subset_extended (f : Fin 2 → Option F) (d : Fin 2) (b k : Fin 3) :
    doubledSupport f d b k ⊆ extendedBlock (f d) (f (otherTwo d)) b := by
  apply Finset.insert_subset_insert
  intro c hc
  simp only [pairSupport,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> simp [mem_fullBlock]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma maximal_two_shape : ∀ P ∈ maximalTwoPatterns,
    ∃ d : Fin 2, ∃ b k : Fin 3,
      P = {(otherTwo d,b),(d,leftVertex k),(d,rightVertex k)} := by decide

abbrev PlaneLabel := Fin 2 × Option (Fin 3 × Fin 3)

def planeCandidates (b : Fin 2 → Fin 3) : Finset PlaneLabel :=
  Finset.univ.filter (fun p => p.2.map Prod.fst ≠ some (b p.1))

lemma planeCandidates_card (b : Fin 2 → Fin 3) : (planeCandidates b).card = 14 := by
  have hh : ∀ b : Fin 2 → Fin 3, (planeCandidates b).card = 14 := by decide
  exact hh b

def planeSpace (f : Fin 2 → Option F) (b : Fin 2 → Fin 3) (p : PlaneLabel) : Submodule F (Syn F) :=
  match p.2 with
  | none => erasedSpace (extendedBlock (f p.1) (f (otherTwo p.1)) (b p.1))
  | some (l,k) => erasedSpace (doubledSupport f p.1 l k)

open Classical in
theorem two_tags_count_le_16 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (hm : (active u v).card = 2) :
    (Finset.univ.filter (Bad u v)).card ≤ 16 := by
  let f : Fin 2 → Option F := fun j => ((Finset.equivFinOfCardEq hm).symm j).val
  have hf : Function.Injective f := by
    intro c d he
    apply (Finset.equivFinOfCardEq hm).symm.injective
    exact Subtype.ext he
  have hfinj : Function.Injective (fun c : Fin 2 × Fin 3 => (f c.1,c.2)) := by
    intro c d he
    apply Prod.ext
    · apply hf
      exact congrArg (fun z : Coord F => z.1) he
    · exact congrArg (fun z : Coord F => z.2) he
  have hex (d : Fin 2) := exists_extended_nonjoint h2 (f d) (f (otherTwo d))
    (hf.ne (otherTwo_ne d)) u v (((Finset.equivFinOfCardEq hm).symm (otherTwo d)).property)
  choose b hb using hex
  have hcount := bad_count_of_cover u v (planeCandidates b) (planeSpace f b) ?_
  · rw [hm,planeCandidates_card] at hcount
    exact hcount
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
    have hPc : P.card = 3 := by rw [← Finset.card_image_of_injective P hfinj,hPD,hDc]
    have hPcand : P ∈ maximalTwoPatterns := Finset.mem_filter.mpr ⟨hP,hPc⟩
    obtain ⟨d,l,k,hshape⟩ := maximal_two_shape P hPcand
    have hDeq : D = doubledSupport f d l k := by
      rw [← hPD,hshape]
      simp [doubledSupport,pairSupport,f]
    have hDmem : combSyn u v s ∈ erasedSpace (doubledSupport f d l k) := by
      rw [← hDeq]
      exact erasedSpace_mono hTD hmemT
    by_cases hl : l = b d
    · refine ⟨(d,none),by simp [planeCandidates],?_,hb d⟩
      change combSyn u v s ∈ erasedSpace (extendedBlock (f d) (f (otherTwo d)) (b d))
      rw [← hl]
      exact erasedSpace_mono (doubled_subset_extended f d l k) hDmem
    · refine ⟨(d,some (l,k)),by simp [planeCandidates,hl],hDmem,?_⟩
      simpa only [planeSpace,← hDeq] using hnD

#print axioms exists_extended_nonjoint
#print axioms two_tags_count_le_16
end ScalarConic
