/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ConicGeneratorSharpness
import ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorJo26

/-!
# The conic sharpness example at canonical `CoreDefinitions.mcaError`

The common operational bridge transports the width-two conic example
from the Jo26 error to the native finite sampler.
-/

set_option linter.unusedSectionVars false

namespace ConicGenerator
open Finset Code LinearCode ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory

open ProximityGap.OperationalGeneratorJo26

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType (Option F)]

/-- Primary library error of the base code: `q/(q+1)`. -/
theorem mcaError_base_eq (hodd : (2 : F) ≠ 0) :
    CoreDefinitions.mcaError (generator (F := F)) (code (F := F)) (radius F : ℝ) =
      (Fintype.card F : ℝ≥0∞) / (Fintype.card F + 1) := by
  rw [← epsMCAGen_eq_mcaError]
  exact eps_base_eq hodd

/-- Primary library error of the actual module-interleaved code: `1`. -/
theorem mcaError_interleaved_eq_one :
    CoreDefinitions.mcaError (generator (F := F))
      (Code.ModuleCode.moduleInterleavedCode F (Alphabet F) (Fin 2) (Option F) code)
      (radius F : ℝ) = 1 := by
  rw [← epsMCAGen_eq_mcaError]
  exact eps_interleaved_eq_one

/-- The canonical operational arbitrary-seed exactness assertion is false. -/
theorem mcaError_strict (hodd : Odd (Fintype.card F)) :
    CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) <
      CoreDefinitions.mcaError (generator (F := F))
        (Code.ModuleCode.moduleInterleavedCode F (Alphabet F) (Fin 2) (Option F) code)
        (radius F : ℝ) := by
  rw [← epsMCAGen_eq_mcaError,
    ← epsMCAGen_eq_mcaError]
  exact eps_strict (two_ne_zero_of_odd_card hodd)

/-- The primary operational error attains Jo26's width-two factor. -/
theorem mcaError_sharp_factor (hodd : Odd (Fintype.card F)) :
    CoreDefinitions.mcaError (generator (F := F))
      (Code.ModuleCode.moduleInterleavedCode F (Alphabet F) (Fin 2) (Option F) code)
      (radius F : ℝ) =
      ((Fintype.card F ^ 2 - 1 : ℕ) : ℝ≥0∞) /
        ((Fintype.card F ^ 2 - Fintype.card F ^ (2 - 1) : ℕ) : ℝ≥0∞) *
        CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) := by
  rw [← epsMCAGen_eq_mcaError,
    ← epsMCAGen_eq_mcaError]
  exact jo26_theorem42_equality (two_ne_zero_of_odd_card hodd)

omit [SampleableType (Option F)] in
/-- A self-contained canonical statement: the standard finite sampler is installed
internally, so there is no sampler existence hypothesis on the caller. -/
theorem canonical_sharpness (hodd : Odd (Fintype.card F)) :
    letI := SampleableType.ofFintype (Option F)
    CoreDefinitions.mcaError (generator (F := F)) code (radius F : ℝ) =
        (Fintype.card F : ℝ≥0∞) / (Fintype.card F + 1) ∧
      CoreDefinitions.mcaError (generator (F := F))
        (Code.ModuleCode.moduleInterleavedCode F (Alphabet F) (Fin 2) (Option F) code)
        (radius F : ℝ) = 1 := by
  let _ := SampleableType.ofFintype (Option F)
  exact ⟨mcaError_base_eq (two_ne_zero_of_odd_card hodd), mcaError_interleaved_eq_one⟩

#print axioms canonical_sharpness
#print axioms mcaError_sharp_factor
#print axioms mcaError_base_eq
#print axioms mcaError_interleaved_eq_one
#print axioms mcaError_strict
end ConicGenerator
