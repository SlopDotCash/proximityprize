/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicFewTags

/-! # A rank-two slice gives at most 21 bad seeds with three active tags

Fix the singleton columns in two blocks. Subtract their forced tag multiples.
Every remaining explanation puts a nonzero multiple of the third block's
column in a fixed span of two vectors. The three columns of a block are
independent, so at most two choices remain. Nine slices give 18 supports,
plus the at most three exceptional tag zeros. No tag-rank case split is needed.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- All three scalar columns of a block are independent. -/
lemma block_columns_independent (h2 : (2 : F) ≠ 0) (i : Option F) :
    LinearIndependent F (fun k : Fin 3 => column (i,k)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have ht := congrArg (fun z : Syn F => z.1 i) ha
  have hx := congrArg (fun z : Syn F => z.2.1) ha
  have hy := congrArg (fun z : Syn F => z.2.2.1) ha
  have hz := congrArg (fun z : Syn F => z.2.2.2) ha
  simp only [Fin.sum_univ_three] at ht hx hy hz
  cases i with
  | none =>
    simp [column,vertex,smul_eq_mul] at ht hx hy hz
    have h2a : a 2 = 0 := hz.resolve_right h2
    have h1a : a 1 = 0 := by simpa [h2a] using hy
    have h0a : a 0 = 0 := by simpa [h2a,h1a] using ht
    fin_cases j <;> assumption
  | some t =>
    simp [column,vertex,smul_eq_mul] at ht hx hy hz
    have h2a : a 2 = 0 := by
      apply (mul_eq_zero.mp (show a 2 * 2 = 0 by linear_combination hy-(2*t+1)*hx)).resolve_right h2
    have h1a : a 1 = 0 := by simpa [h2a] using hx
    have h0a : a 0 = 0 := by simpa [h2a,h1a] using ht
    fin_cases j <;> assumption

open Classical in
/-- A two-dimensional span contains at most two columns from one block. -/
lemma block_in_pair_span_count (h2 : (2 : F) ≠ 0) (i : Option F) (u v : Syn F) :
    (Finset.univ.filter (fun k : Fin 3 => column (i,k) ∈ Submodule.span F {u,v})).card ≤ 2 := by
  let K := Submodule.span F ({u,v} : Set (Syn F))
  have hdim : Module.finrank F K ≤ 2 := by
    have hh := finrank_span_le_card (R := F) ({u,v} : Set (Syn F))
    exact hh.trans (by simp only [Set.toFinset_insert,Set.toFinset_singleton]; exact (Finset.card_insert_le _ _).trans (by simp))
  by_contra hn
  change ¬ (Finset.univ.filter (fun k : Fin 3 => column (i,k) ∈ K)).card ≤ 2 at hn
  have he : Finset.univ.filter (fun k : Fin 3 => column (i,k) ∈ K) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  have hm (k : Fin 3) : column (i,k) ∈ K := by
    have hh : k ∈ Finset.univ.filter (fun k : Fin 3 => column (i,k) ∈ K) := by rw [he]; simp
    exact (Finset.mem_filter.mp hh).2
  let w : Fin 3 → K := fun k => ⟨column (i,k),hm k⟩
  have hw : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    apply (Fintype.linearIndependent_iff.mp (block_columns_independent h2 i)) a ?_ j
    have hh := congrArg (fun z : K => (z : Syn F)) ha
    simpa [w] using hh
  have hh := hw.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hh
  omega

def removeColumns (c d : Coord F) : Syn F →ₗ[F] Syn F where
  toFun z := z - z.1 c.1 • column c - z.1 d.1 • column d
  map_add' := by intro u v; simp only [Prod.fst_add,Pi.add_apply,add_smul]; module
  map_smul' := by intro a u; simp only [Prod.smul_fst,Pi.smul_apply,RingHom.id_apply]; module

def tripleSupport (f : Fin 3 → Option F) (a b c : Fin 3) : Finset (Coord F) :=
  {(f 0,a),(f 1,b),(f 2,c)}

lemma triple_remove (f : Fin 3 → Option F) (hf : Function.Injective f)
    (a b c : Fin 3) (e : Coord F → F)
    (he : ∀ d ∉ tripleSupport f a b c, e d = 0) :
    removeColumns (f 1,b) (f 2,c) (checkMap e) = e (f 0,a) • column (f 0,a) := by
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have hew : e = Pi.single (f 0,a) (e (f 0,a)) +
      Pi.single (f 1,b) (e (f 1,b)) + Pi.single (f 2,c) (e (f 2,c)) := by
    funext d
    by_cases h0 : d = (f 0,a)
    · subst d; simp [Pi.single_apply,h01,h02]
    · by_cases h1 : d = (f 1,b)
      · subst d; simp [Pi.single_apply,h01.symm,h12]
      · by_cases h2 : d = (f 2,c)
        · subst d; simp [Pi.single_apply,h02.symm,h12.symm]
        · simp [Pi.single_apply,h0,h1,h2,he d (by simp [tripleSupport,h0,h1,h2])]
  have hcheck : checkMap e = e (f 0,a) • column (f 0,a) +
      e (f 1,b) • column (f 1,b) + e (f 2,c) • column (f 2,c) := by
    conv_lhs => rw [hew]
    simp only [map_add,checkMap_single]
  rw [hcheck]
  simp only [removeColumns,LinearMap.coe_mk,AddHom.coe_mk,column,Prod.fst_add,
    Prod.smul_fst,Pi.add_apply,Pi.smul_apply]
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne h01.symm,Pi.single_eq_of_ne h02.symm,
    Pi.single_eq_of_ne h12.symm,Pi.single_eq_of_ne h12,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero]
  module

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma three_pattern_shape : ∀ P ∈ patterns 3,
    ∃ a b c : Fin 3, P = {(0,a),(1,b),(2,c)} := by decide

abbrev TripleLabel := (Fin 3 × Fin 3) × Fin 3

open Classical in
noncomputable def tripleCandidates (f : Fin 3 → Option F) (u v : Syn F) : Finset TripleLabel :=
  Finset.univ.filter (fun p => column (f 0,p.2) ∈ Submodule.span F
    {removeColumns (f 1,p.1.1) (f 2,p.1.2) u,removeColumns (f 1,p.1.1) (f 2,p.1.2) v})

open Classical in
lemma tripleCandidates_card (h2 : (2 : F) ≠ 0) (f : Fin 3 → Option F) (u v : Syn F) :
    (tripleCandidates f u v).card ≤ 18 := by
  have heq : (tripleCandidates f u v).card =
      ∑ p : Fin 3 × Fin 3, (Finset.univ.filter (fun k : Fin 3 =>
        column (f 0,k) ∈ Submodule.span F
          {removeColumns (f 1,p.1) (f 2,p.2) u,removeColumns (f 1,p.1) (f 2,p.2) v})).card := by
    simp only [tripleCandidates,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  rw [heq]
  have hh := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin 3 × Fin 3))) =>
    block_in_pair_span_count h2 (f 0)
      (removeColumns (f 1,p.1) (f 2,p.2) u) (removeColumns (f 1,p.1) (f 2,p.2) v))
  simpa using hh

open Classical in
/-- Three active tags have at most 21 bad seeds, including dependent tag maps. -/
theorem three_tags_count_le_21 (h2 : (2 : F) ≠ 0) (u v : Syn F)
    (hm : (active u v).card = 3) :
    (Finset.univ.filter (Bad u v)).card ≤ 21 := by
  let f : Fin 3 → Option F := fun j => ((Finset.equivFinOfCardEq hm).symm j).val
  have hf : Function.Injective f := by
    intro j k h
    apply (Finset.equivFinOfCardEq hm).symm.injective
    exact Subtype.ext h
  let K : TripleLabel → Submodule F (Syn F) := fun p => erasedSpace (tripleSupport f p.2 p.1.1 p.1.2)
  have hb := bad_count_of_cover u v (tripleCandidates f u v) K ?_
  · have hc := tripleCandidates_card h2 f u v
    omega
  · intro s hs hexc
    obtain ⟨E,hE,hh,hn⟩ := hs
    obtain ⟨e,he,hsy⟩ := (mem_erasedSpace _ _).mp hh
    obtain ⟨T,hTE,hTc,heT,hnT⟩ := prune_support E e he
    have hT := hTc.trans hE
    have hTA := nonexceptional_blocks u v s hexc (by omega) T hT e heT hnT hsy
    obtain ⟨P,hP,hPT⟩ := support_pattern (active u v) hm T hT hTA
    obtain ⟨a,b,c,rfl⟩ := three_pattern_shape P hP
    have hTeq : T = tripleSupport f a b c := by
      rw [← hPT]
      simp [tripleSupport,f]
    have her : e (f 0,a) ≠ 0 := hnT _ (by simp [hTeq,tripleSupport])
    let L := removeColumns (f 1,b) (f 2,c)
    have hcomb : L (combSyn u v s) ∈ Submodule.span F {L u,L v} := by
      rw [combSyn,map_add,map_smul,map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hr := triple_remove f hf a b c e (by simpa only [← hTeq] using heT)
    rw [← hsy,hr] at hcomb
    have hcol := (Submodule.smul_mem_iff _ her).mp hcomb
    refine ⟨((b,c),a),?_,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcol⟩
    · change combSyn u v s ∈ erasedSpace (tripleSupport f a b c)
      rw [← hTeq]
      exact (mem_erasedSpace _ _).mpr ⟨e,heT,hsy⟩
    · change u ∉ erasedSpace (tripleSupport f a b c) ∨ v ∉ erasedSpace (tripleSupport f a b c)
      rw [← hTeq]
      exact shrink_nonjoint hTE u v hn

#print axioms block_columns_independent
#print axioms block_in_pair_span_count
#print axioms three_tags_count_le_21
end ScalarConic
