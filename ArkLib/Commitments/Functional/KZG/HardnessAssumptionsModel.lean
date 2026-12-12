/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Extensions.Commitments.Functional.KZG.ConcreteVacuity

/-!
# Adversary classes in the KZG hardness assumptions

These predicates are exactly the premises of `KZG.evalBinding_le_of_tsdh` and
`KZG.functionBinding_le_of_arsdh`. The concrete witnesses exclude unrestricted classes
below error one. These results impose no claim about efficient adversaries.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace ArkLibVacuity

variable {F G₁ G₂ Gₜ : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  {g₁ : G₁} {g₂ : G₂} {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {D : ℕ} {ε : ℝ≥0∞}

/-- Uniform upper bound over the supplied class of t-SDH adversaries. -/
def tSdhAssumptionFor (g₁ : G₁) (g₂ : G₂) (Adv : Set (TSDH.Adversary F G₁ G₂ D))
    (ε : ℝ≥0∞) : Prop :=
  ∀ B ∈ Adv, Pr{let b ← TSDH.experiment g₁ g₂ B}[b = true] ≤ ε

/-- Uniform upper bound over the supplied class of ARSDH adversaries. -/
def arsdhAssumptionFor (g₁ : G₁) (g₂ : G₂) (Adv : Set (ARSDH.Adversary F G₁ G₂ D))
    (ε : ℝ≥0∞) : Prop :=
  ∀ B ∈ Adv, Pr{let b ← ARSDH.experiment g₁ g₂ B}[b = true] ≤ ε

/-- Restrict the t-SDH adversary class. -/
theorem tSdhAssumptionFor.mono {A B : Set (TSDH.Adversary F G₁ G₂ D)}
    (h : tSdhAssumptionFor g₁ g₂ B ε) (hab : A ⊆ B) : tSdhAssumptionFor g₁ g₂ A ε :=
  fun x hx => h x (hab hx)

/-- Restrict the ARSDH adversary class. -/
theorem arsdhAssumptionFor.mono {A B : Set (ARSDH.Adversary F G₁ G₂ D)}
    (h : arsdhAssumptionFor g₁ g₂ B ε) (hab : A ⊆ B) : arsdhAssumptionFor g₁ g₂ A ε :=
  fun x hx => h x (hab hx)

/-- A nontrivial t-SDH bound must exclude the unrestricted recovery witness. -/
theorem tSdhExhaustiveAdversary_not_mem_of_assumptionFor (hg₂ : g₂ ≠ 0)
    {A : Set (TSDH.Adversary F G₁ G₂ D)} (h : tSdhAssumptionFor g₁ g₂ A ε) (hε : ε < 1) :
    tauExtractingAdversary (F := F) g₁ hg₂ D ∉ A := by
  intro hmem
  have hle := h _ hmem
  rw [tSdhExperiment_tauExtractingAdversary] at hle
  exact hε.not_ge hle

/-- A nontrivial ARSDH bound must exclude the unrestricted recovery witness. -/
theorem arsdhExhaustiveAdversary_not_mem_of_assumptionFor (he : e g₁ g₂ ≠ 0)
    (pts : Fin (D + 2) ↪ F) {A : Set (ARSDH.Adversary F G₁ G₂ D)}
    (h : arsdhAssumptionFor g₁ g₂ A ε) (hε : ε < 1) :
    arsdhExtractingAdversary (G₁ := G₁) (KZG.ne_zero_right_of_pairing_ne_zero he) pts ∉ A := by
  intro hmem
  have hle := h _ hmem
  rw [arsdhExperiment_arsdhExtractingAdversary he pts] at hle
  exact hε.not_ge hle

/-- The entire t-SDH function space cannot satisfy a bound below one. -/
theorem not_tSdhAssumption (g₁ : G₁) (hg₂ : g₂ ≠ 0) (D : ℕ) (hε : ε < 1) :
    ¬ tSdhAssumptionFor (F := F) (D := D) g₁ g₂ Set.univ ε :=
  fun h => tSdhExhaustiveAdversary_not_mem_of_assumptionFor hg₂ h hε (Set.mem_univ _)

/-- The entire ARSDH function space cannot satisfy a bound below one. -/
theorem not_arsdhAssumption (he : e g₁ g₂ ≠ 0) (pts : Fin (D + 2) ↪ F) (hε : ε < 1) :
    ¬ arsdhAssumptionFor (F := F) (D := D) g₁ g₂ Set.univ ε :=
  fun h => arsdhExhaustiveAdversary_not_mem_of_assumptionFor he pts h hε (Set.mem_univ _)

/-- A bound at least one has no content, even on all t-SDH adversaries. -/
theorem tSdhAssumption_trivial_of_one_le (g₁ : G₁) (g₂ : G₂) (D : ℕ) (hε : 1 ≤ ε) :
    tSdhAssumptionFor (F := F) (D := D) g₁ g₂ Set.univ ε :=
  fun _ _ => (prEvent_le_one _).trans hε

/-- A bound at least one has no content, even on all ARSDH adversaries. -/
theorem arsdhAssumption_trivial_of_one_le (g₁ : G₁) (g₂ : G₂) (D : ℕ) (hε : 1 ≤ ε) :
    arsdhAssumptionFor (F := F) (D := D) g₁ g₂ Set.univ ε :=
  fun _ _ => (prEvent_le_one _).trans hε

/-- The pairing hypothesis at the KZG binding interface supplies the needed nonzero base. -/
theorem binding_hypotheses_unsatisfiable (he : e g₁ g₂ ≠ 0) (D : ℕ) (hε : ε < 1) :
    ¬ tSdhAssumptionFor (F := F) (D := D) g₁ g₂ Set.univ ε :=
  not_tSdhAssumption g₁ (KZG.ne_zero_right_of_pairing_ne_zero he) D hε

end ArkLibVacuity

#print axioms ArkLibVacuity.not_tSdhAssumption
#print axioms ArkLibVacuity.not_arsdhAssumption
