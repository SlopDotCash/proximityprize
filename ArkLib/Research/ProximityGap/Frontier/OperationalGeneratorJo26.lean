/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorLossless
import ArkLib.Data.CodingTheory.ProximityGap.Jo26GeneratorMCA

/-!
# The lossless arbitrary-generator theorem in the Jo26 interface

The new equality uses the canonical operational event. This file identifies the
legacy generator event and error with their canonical counterparts, and exports
the equality for `Jo26Gen.epsMCAGen` with no seed-count restriction.
-/

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace ProximityGap.OperationalGeneratorJo26

open Code LinearCode CoreDefinitions Jo26Gen
open scoped ProbabilityTheory NNReal ENNReal

variable {ι F A Ω : Type} [Fintype ι] [Field F]
  [AddCommGroup A] [Module F A] {ℓ : ℕ}

private theorem card_bound_iff (T : Finset ι) (δ : ℝ≥0) :
    (T.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι ↔
      (T.card : ℝ) ≥ (Fintype.card ι : ℝ) * (1 - (δ : ℝ)) := by
  by_cases hδ : δ ≤ 1
  · constructor
    · intro h
      have hR := NNReal.coe_le_coe.mpr h
      simpa only [NNReal.coe_mul, NNReal.coe_sub hδ, NNReal.coe_one,
        NNReal.coe_natCast, mul_comm] using hR
    · intro h
      apply NNReal.coe_le_coe.mp
      simpa only [NNReal.coe_mul, NNReal.coe_sub hδ, NNReal.coe_one,
        NNReal.coe_natCast, mul_comm] using h
  · have hδR : (1 : ℝ) ≤ δ := by exact_mod_cast le_of_not_ge hδ
    have hsub : (1 : ℝ≥0) - δ = 0 := tsub_eq_zero_of_le (le_of_not_ge hδ)
    constructor
    · intro _
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
        (Nat.cast_nonneg _)
    · intro _
      simp only [hsub, zero_mul, zero_le]

/-- The legacy generator event has exactly the canonical witness-local
nonjointness, including at radius greater than one and at zero columns. -/
theorem genMCAEvent_iff_isMCA (G : Ω → Fin ℓ → F)
    (C : ModuleCode ι F A) (δ : ℝ≥0) (U : Fin ℓ → ι → A) (x : Ω) :
    genMCAEvent G (C : Set (ι → A)) δ U x ↔ IsMCA G C x U (δ : ℝ) := by
  classical
  have hjoint (T : Finset ι) :
      ProximityGapP.pairJointAgreesOnP (C : Set (ι → A)) T U ↔
        ∀ j, projectedWord (U j) T ∈ projectedCodeSubmod C T := by
    constructor
    · rintro ⟨w, hw, h⟩ j
      exact (mem_projectedCodeSubmod_iff C T _).mpr
        ⟨w j, hw j, funext fun i => (h i i.property j).symm⟩
    · intro h
      choose w hw heq using fun j => (mem_projectedCodeSubmod_iff C T _).mp (h j)
      exact ⟨w, hw, fun i hi j => (congrFun (heq j) ⟨i, hi⟩).symm⟩
  constructor
  · rintro ⟨T, hT, ⟨w, hw, hagree⟩, hnot⟩
    refine ⟨T, (card_bound_iff T δ).mp hT, ?_, ?_⟩
    · exact (mem_projectedCodeSubmod_iff C T _).mpr
        ⟨w, hw, funext fun i => (hagree i i.property).symm⟩
    · exact not_forall.mp (fun h => hnot ((hjoint T).mpr h))
  · rintro ⟨T, hT, hcomb, j, hj⟩
    obtain ⟨w, hw, hagree⟩ := (mem_projectedCodeSubmod_iff C T _).mp hcomb
    refine ⟨T, (card_bound_iff T δ).mpr hT, ⟨w, hw, ?_⟩, ?_⟩
    · intro i hi
      exact (congrFun hagree ⟨i, hi⟩).symm
    · intro h
      exact hj ((hjoint T).mp h j)

/-- The two generator error interfaces agree exactly; no finite alphabet is needed. -/
theorem epsMCAGen_eq_mcaError [Fintype Ω] [SampleableType Ω]
    (G : Ω → Fin ℓ → F) (C : ModuleCode ι F A) (δ : ℝ≥0) :
    epsMCAGen G (C : Set (ι → A)) δ = mcaError G C (δ : ℝ) := by
  classical
  unfold epsMCAGen mcaError
  apply iSup_congr
  intro U
  rw [ProximityPrize.Compatibility.pmf_uniform_probability_eq_native]
  exact prEvent_congr _ _ _ (fun x => genMCAEvent_iff_isMCA G C δ U x)

/-- Jo26 generator MCA is unchanged by arbitrary positive interleaving whenever
scalar affine-line MCA is nonsaturated. The seed space may have more than q elements. -/
theorem epsMCAGen_interleaved_eq_of_line_lt_one
    [Fintype F] [SampleableType F] [Fintype Ω] [SampleableType Ω]
    {κ : Type} [Nonempty κ]
    (G : Ω → Fin ℓ → F) (C : ModuleCode ι F A) (δ : ℝ≥0)
    (hline : mcaError (AffineLineGenerator F) C (δ : ℝ) < 1) :
    epsMCAGen G ((C : Set (ι → A))^⋈κ) δ = epsMCAGen G (C : Set (ι → A)) δ := by
  change epsMCAGen G ((C^⋈κ : ModuleCode ι F (κ → A)) : Set (ι → κ → A)) δ = _
  rw [epsMCAGen_eq_mcaError, epsMCAGen_eq_mcaError]
  exact OperationalGeneratorLossless.mcaError_interleaved_eq_of_line_lt_one G C δ hline

/-- A sampler-free statement entirely in the legacy generator interface. -/
theorem epsMCAGen_interleaved_eq_of_pairGen_lt_one
    [Fintype F] [Fintype Ω] [Nonempty Ω] {κ : Type} [Nonempty κ]
    (G : Ω → Fin ℓ → F) (C : ModuleCode ι F A) (δ : ℝ≥0)
    (hline : epsMCAGen (AffineLineGenerator F) (C : Set (ι → A)) δ < 1) :
    epsMCAGen G ((C : Set (ι → A))^⋈κ) δ = epsMCAGen G (C : Set (ι → A)) δ := by
  let _ : SampleableType F := SampleableType.ofFintype F
  let _ : SampleableType Ω := SampleableType.ofFintype Ω
  rw [epsMCAGen_eq_mcaError] at hline
  exact epsMCAGen_interleaved_eq_of_line_lt_one G C δ hline

/-- The traditional `epsMCA` hypothesis supplies the same lossless generator theorem. -/
theorem epsMCAGen_interleaved_eq_of_epsMCA_lt_one
    [Nonempty ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] [Fintype Ω] [Nonempty Ω]
    {κ : Type} [Nonempty κ]
    (G : Ω → Fin ℓ → F) (C : ModuleCode ι F A) (δ : ℝ≥0)
    (hline : epsMCA (F := F) (C : Set (ι → A)) δ < 1) :
    epsMCAGen G ((C : Set (ι → A))^⋈κ) δ = epsMCAGen G (C : Set (ι → A)) δ := by
  apply epsMCAGen_interleaved_eq_of_pairGen_lt_one G C δ
  simpa only [AffineLineGenerator, epsMCAGen_pairGen_eq_epsMCA] using hline


#print axioms genMCAEvent_iff_isMCA
#print axioms epsMCAGen_eq_mcaError
#print axioms epsMCAGen_interleaved_eq_of_line_lt_one

#print axioms epsMCAGen_interleaved_eq_of_pairGen_lt_one
#print axioms epsMCAGen_interleaved_eq_of_epsMCA_lt_one

end ProximityGap.OperationalGeneratorJo26
