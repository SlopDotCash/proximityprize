/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ScalarConicCode

/-! # Scalar conic lower witnesses, at canonical operational MCA -/
set_option linter.unusedSectionVars false
namespace ScalarConic
open ConicGenerator Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def support (i : Option F) : Finset (Coord F) := (Finset.univ.erase i).product Finset.univ

lemma mem_support (i : Option F) (c : Coord F) : c ∈ support i ↔ c.1 ≠ i := by
  simp [support]

lemma support_size (i : Option F) :
    (support i).card = 3 * Fintype.card F := by simp [support]; omega

lemma support_large (i : Option F) :
    ((support i).card : ℝ≥0) ≥ (1-radius F) * Fintype.card (Coord F) := by
  rw [support_size]
  simp only [Coord, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [← mul_assoc, radius_size]
  exact le_of_eq (mul_comm _ _)

lemma ev_vertex (i : Option F) (k : Fin 3) : ev i (vertex i k) = 0 := by
  cases i <;> fin_cases k <;> simp [vertex, ev] <;> ring

def evMap (i : Option F) : Syn F →ₗ[F] F where
  toFun z := ev i z.2
  map_add' := by intro x y; exact ev_add i _ _
  map_smul' := by intro c x; exact ev_smul i _ _

lemma ev_checkMap_supported (i : Option F) (e : Coord F → F)
    (he : ∀ c ∈ support i, e c = 0) : ev i (checkMap e).2 = 0 := by
  change evMap i (∑ c, e c • column c) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hi : c.1 = i
  · rw [map_smul]
    change e c * ev i (vertex c.1 c.2) = 0
    rw [hi, ev_vertex, mul_zero]
  · rw [he c ((mem_support i c).mpr hi), zero_smul, map_zero]

/-- A block explains a zero-tag word iff its quadratic lies in the factor plane. -/
theorem agrees_support_iff (h2 : (2 : F) ≠ 0) (u : Coord F → F)
    (htag : (checkMap u).1 = 0) (i : Option F) :
    (∃ w ∈ code (F := F), ∀ c ∈ support i, w c = u c) ↔
      ev i (checkMap u).2 = 0 := by
  constructor
  · rintro ⟨w,hw,hag⟩
    change checkMap w = 0 at hw
    have hs : checkMap (u-w) = checkMap u := by simp [map_sub,hw]
    rw [← hs]
    apply ev_checkMap_supported
    intro c hc; simp [hag c hc]
  · intro h
    obtain ⟨a,ha⟩ := (local_range i (checkMap u).2).mpr h
    refine ⟨u-localLift i a, ?_, ?_⟩
    · change checkMap (u-localLift i a) = 0
      rw [map_sub, checkMap_localLift h2, ha]
      apply sub_eq_zero.mpr
      exact Prod.ext htag rfl
    · intro c hc
      simp [localLift_off i a c ((mem_support i c).mp hc)]

def baseStack : Fin 2 → Coord F → F := ![lift (1,0,0), lift (0,1,0)]

def wideStack : Fin 2 → Coord F → Fin 2 → F :=
  fun j c k => lift (if j = 0 then (if k = 0 then (1,0,0) else (0,1,0))
    else (if k = 0 then (0,1,0) else (0,0,1))) c

lemma checkMap_comb (u : Fin 2 → Coord F → F) (s : Option F) :
    checkMap (genComb generator u s) =
      generator s 0 • checkMap (u 0) + generator s 1 • checkMap (u 1) := by
  have he : genComb generator u s = generator s 0 • u 0 + generator s 1 • u 1 := by
    funext c; simp [genComb, Fin.sum_univ_two]
  rw [he,map_add,map_smul,map_smul]

lemma combination_column (U : Fin 2 → Coord F → Fin 2 → F)
    (s : Option F) (c : Coord F) (k : Fin 2) :
    genComb generator U s c k = genComb generator (fun j c => U j c k) s c := by
  simp [genComb, Fin.sum_univ_two]

lemma base_seed_bad (h2 : (2 : F) ≠ 0) (s : Option F) (hs : s ≠ some 0) :
    genMCAEvent (generator (F := F)) (code (F := F) : Set (Coord F → F)) (radius F) baseStack s := by
  refine ⟨support s, support_large s, ?_, ?_⟩
  · apply (agrees_support_iff h2 _ ?_ s).mpr
    · rw [checkMap_comb]
      cases s <;> simp [baseStack,checkMap_lift h2,generator,ev] <;> ring
    · rw [checkMap_comb]
      simp [baseStack,checkMap_lift h2]
  · rintro ⟨w,hw,hag⟩
    have hz (j : Fin 2) : ev s (checkMap (baseStack (F := F) j)).2 = 0 := by
      apply (agrees_support_iff h2 _ ?_ s).mp ⟨w j,hw j,fun c hc => hag c hc j⟩
      fin_cases j <;> simp [baseStack,checkMap_lift h2]
    cases s with
    | none => simpa [baseStack,checkMap_lift h2,ev] using hz 0
    | some t =>
      have ht : t ≠ 0 := by simpa using hs
      have hz0 := hz 0
      simp [baseStack,checkMap_lift h2,ev] at hz0
      exact ht hz0

theorem wide_seed_bad (h2 : (2 : F) ≠ 0) (s : Option F) :
    genMCAEvent (generator (F := F)) ((code (F := F) : Set (Coord F → F))^⋈ (Fin 2))
      (radius F) wideStack s := by
  have hex : ∀ k : Fin 2, ∃ w ∈ code (F := F),
      ∀ c ∈ support s, w c = genComb generator (fun j c => wideStack j c k) s c := by
    intro k
    apply (agrees_support_iff h2 _ ?_ s).mpr
    · rw [checkMap_comb]
      cases s <;> fin_cases k <;> simp [wideStack,checkMap_lift h2,generator,ev] <;> ring
    · rw [checkMap_comb]
      fin_cases k <;> simp [wideStack,checkMap_lift h2]
  choose w hw hag using hex
  refine ⟨support s,support_large s,?_,?_⟩
  · refine ⟨fun c k => w k c,hw,?_⟩
    intro c hc; funext k
    rw [combination_column]
    exact hag k c hc
  · rintro ⟨v,hv,hag⟩
    have hz (j k : Fin 2) : ev s (checkMap (fun c => wideStack (F := F) j c k)).2 = 0 := by
      apply (agrees_support_iff h2 _ ?_ s).mp
      · exact ⟨fun c => v j c k,hv j k,fun c hc => congrFun (hag c hc j) k⟩
      · fin_cases j <;> fin_cases k <;> simp [wideStack,checkMap_lift h2]
    cases s with
    | none => simpa [wideStack,checkMap_lift h2,ev] using hz 0 0
    | some t => simpa [wideStack,checkMap_lift h2,ev] using hz 1 1

/-- Actual scalar-alphabet interleaving has worst operational error one. -/
theorem eps_wide_eq_one (h2 : (2 : F) ≠ 0) :
    epsMCAGen (generator (F := F)) ((code (F := F) : Set (Coord F → F))^⋈ (Fin 2)) (radius F) = 1 := by
  classical
  apply le_antisymm
  · unfold epsMCAGen
    refine iSup_le fun u => ?_
    rw [Pr_uniform_eq_natCast_div]
    apply (ENNReal.div_le_iff (by simp) (by simp)).mpr
    simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr (Finset.card_filter_le (s := Finset.univ)
      (p := genMCAEvent (generator (F := F)) ((code (F := F) : Set (Coord F → F))^⋈ (Fin 2)) (radius F) u))
  · have h := le_iSup (fun u : Fin 2 → Coord F → Fin 2 → F =>
        Pr_{let s ← $ᵖ (Option F)}[genMCAEvent (generator (F := F))
          ((code (F := F) : Set (Coord F → F))^⋈ (Fin 2)) (radius F) u s]) wideStack
    rw [Pr_uniform_eq_natCast_div] at h
    have hf : Finset.univ.filter (genMCAEvent (generator (F := F))
        ((code (F := F) : Set (Coord F → F))^⋈ (Fin 2)) (radius F) wideStack) = Finset.univ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact wide_seed_bad h2 s
    rw [hf, Finset.card_univ, ENNReal.div_self (by simp) (by simp)] at h
    exact h

/-- Canonical MCA result; exactly two scalar output rows. -/
theorem canonical_wide_eq_one (h2 : (2 : F) ≠ 0) :
    letI := SampleableType.ofFintype (Option F)
    CoreDefinitions.mcaError generator
      (Code.ModuleCode.moduleInterleavedCode F F (Fin 2) (Coord F) code)
      (radius F : ℝ) = 1 := by
  letI := SampleableType.ofFintype (Option F)
  rw [← ProximityGap.OperationalGeneratorJo26.epsMCAGen_eq_mcaError]
  exact eps_wide_eq_one h2

#print axioms agrees_support_iff
#print axioms base_seed_bad
#print axioms wide_seed_bad
#print axioms canonical_wide_eq_one
end ScalarConic
