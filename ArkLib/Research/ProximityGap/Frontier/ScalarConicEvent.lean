/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicLower

/-! # Full scalar operational syndrome event

Every erased subset of size zero through three is retained. No assumption about
zero tags, rank of the syndrome pair, or minimality of the support is made.
-/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def combSyn (u v : Syn F) (s : Option F) : Syn F :=
  generator s 0 • u + generator s 1 • v

def Bad (u v : Syn F) (s : Option F) : Prop :=
  ∃ E : Finset (Coord F), E.card ≤ 3 ∧ combSyn u v s ∈ erasedSpace E ∧
    (u ∉ erasedSpace E ∨ v ∉ erasedSpace E)

lemma radius_support_iff (S : Finset (Coord F)) :
    (S.card : ℝ≥0) ≥ (1-radius F) * Fintype.card (Coord F) ↔ Sᶜ.card ≤ 3 := by
  have hr : (1-radius F) * (Fintype.card (Coord F) : ℝ≥0) = 3 * Fintype.card F := by
    simp only [Coord,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [← mul_assoc,radius_size,mul_comm]
    norm_num
  rw [hr]
  have hcard : S.card + Sᶜ.card = 3*(Fintype.card F+1) := by
    have h := Finset.card_add_card_compl S
    simpa [Coord,Fintype.card_prod,Fintype.card_option,mul_comm] using h
  constructor
  · intro h
    have hh : 3 * Fintype.card F ≤ S.card := by exact_mod_cast h
    omega
  · intro h
    have hh : 3 * Fintype.card F ≤ S.card := by omega
    exact_mod_cast hh

lemma joint_iff (u : Fin 2 → Coord F → F) (E : Finset (Coord F)) :
    ProximityGapP.pairJointAgreesOnP (code (F := F) : Set (Coord F → F)) Eᶜ u ↔
      checkMap (u 0) ∈ erasedSpace E ∧ checkMap (u 1) ∈ erasedSpace E := by
  constructor
  · rintro ⟨w,hw,hag⟩
    exact ⟨(agrees_iff (u 0) E).mp ⟨w 0,hw 0,fun c hc => hag c hc 0⟩,
      (agrees_iff (u 1) E).mp ⟨w 1,hw 1,fun c hc => hag c hc 1⟩⟩
  · intro h
    have hex : ∀ j : Fin 2, ∃ w ∈ code (F := F), ∀ c ∈ Eᶜ, w c = u j c := by
      intro j; apply (agrees_iff _ E).mpr
      fin_cases j
      · exact h.1
      · exact h.2
    choose w hw hag using hex
    exact ⟨w,hw,fun c hc j => hag j c hc⟩

/-- Full equivalence, not merely a sufficient lower witness. -/
theorem event_iff_bad (u : Fin 2 → Coord F → F) (s : Option F) :
    genMCAEvent (generator (F := F)) (code (F := F) : Set (Coord F → F))
      (radius F) u s ↔ Bad (checkMap (u 0)) (checkMap (u 1)) s := by
  constructor
  · rintro ⟨S,hS,hag,hn⟩
    refine ⟨Sᶜ,(radius_support_iff S).mp hS,?_,?_⟩
    · rw [combSyn,← checkMap_comb]
      apply (agrees_iff _ Sᶜ).mp
      simpa using hag
    · have hnj : ¬ ProximityGapP.pairJointAgreesOnP
          (code (F := F) : Set (Coord F → F)) (Sᶜ)ᶜ u := by simpa using hn
      simpa only [joint_iff,not_and_or] using hnj
  · rintro ⟨E,hE,hh,hn⟩
    refine ⟨Eᶜ,(radius_support_iff Eᶜ).mpr (by simpa using hE),?_,?_⟩
    · apply (agrees_iff _ E).mpr
      simpa only [checkMap_comb,combSyn] using hh
    · rw [joint_iff]
      exact fun hj => hn.elim (fun h => h hj.1) (fun h => h hj.2)

/-- Canonical event has exactly the same full sparse-syndrome interpretation. -/
theorem canonical_event_iff (u : Fin 2 → Coord F → F) (s : Option F) :
    CoreDefinitions.IsMCA (generator (F := F)) code s u (radius F : ℝ) ↔
      Bad (checkMap (u 0)) (checkMap (u 1)) s := by
  letI := SampleableType.ofFintype (Option F)
  rw [← ProximityGap.OperationalGeneratorJo26.genMCAEvent_iff_isMCA]
  exact event_iff_bad u s

/-- Any fixed nonjoint subspace accounts for at most one projective seed,
including linearly dependent or zero input syndromes. -/
theorem nonjoint_unique (K : Submodule F (Syn F)) (u v : Syn F)
    (hn : u ∉ K ∨ v ∉ K) {s t : Option F}
    (hs : combSyn u v s ∈ K) (ht : combSyn u v t ∈ K) : s = t := by
  by_contra hst
  have huv : u ∈ K ∧ v ∈ K := by
    cases s with
    | none =>
      cases t with
      | none => exact False.elim (hst rfl)
      | some t =>
        simp only [combSyn,generator,Matrix.cons_val_zero,Matrix.cons_val_one,
          Matrix.head_cons,zero_smul,one_smul,zero_add] at hs ht
        exact ⟨by simpa using K.sub_mem ht (K.smul_mem t hs),hs⟩
    | some s =>
      cases t with
      | none =>
        simp only [combSyn,generator,Matrix.cons_val_zero,Matrix.cons_val_one,
          Matrix.head_cons,zero_smul,one_smul,zero_add] at hs ht
        exact ⟨by simpa using K.sub_mem hs (K.smul_mem s ht),ht⟩
      | some t =>
        have hd : s-t ≠ 0 := sub_ne_zero.mpr (fun he => hst (congrArg some he))
        simp only [combSyn,generator,Matrix.cons_val_zero,Matrix.cons_val_one,
          Matrix.head_cons,one_smul] at hs ht
        have hv : v ∈ K := by
          have he : (s-t) • v = (u+s • v)-(u+t • v) := by module
          have hh : (s-t) • v ∈ K := he ▸ K.sub_mem hs ht
          exact (K.smul_mem_iff hd).mp hh
        exact ⟨by simpa using K.sub_mem hs (K.smul_mem s hv),hv⟩
  exact hn.elim (fun h => h huv.1) (fun h => h huv.2)

open Classical in
theorem fixed_support_count_le_one (E : Finset (Coord F)) (u v : Syn F) :
    (Finset.univ.filter (fun s => combSyn u v s ∈ erasedSpace E ∧
      (u ∉ erasedSpace E ∨ v ∉ erasedSpace E))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  exact nonjoint_unique _ _ _ (Finset.mem_filter.mp hs).2.2
    (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1

#print axioms event_iff_bad
#print axioms canonical_event_iff
#print axioms nonjoint_unique
end ScalarConic
