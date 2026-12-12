/-
Copyright (c) 2026 Ember Arlynx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ember Arlynx, Tobias Rothmann
-/
import ArkLib.Commitments.Functional.KZG.FunctionBinding.Wins
import ArkLib.Extensions.Commitments.Functional.KZG.ConcreteTrapdoor

/-!
# Unrestricted adversary classes in the additive KZG games

An unrestricted function can recover the scalar from the second verifier-key coordinate
by choice. The two witnesses below win VCVio's experiments with probability one.
Neither witness has an efficiency guarantee. The canonical binding reductions require
an explicit adversary class and a separate reduction-membership premise.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace ArkLibVacuity

variable {F G₁ G₂ Gₜ : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  {g₁ : G₁} {g₂ : G₂} {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {D : ℕ}

/-- Every supported trapdoor is nonzero. -/
theorem sampleTrapdoor_ne_zero {τ : F} (hτ : τ ∈ support (SDH.sampleTrapdoor F)) : τ ≠ 0 := by
  unfold SDH.sampleTrapdoor at hτ
  rw [support_map] at hτ
  obtain ⟨x, -, rfl⟩ := hτ
  exact x.property

/-- Return the t-SDH answer at offset zero. -/
noncomputable def tauExtractingAdversary (g₁ : G₁) (hg₂ : g₂ ≠ 0) (D : ℕ) :
    TSDH.Adversary F G₁ G₂ D :=
  fun _ vk => pure (0, (dlogOf (F := F) hg₂ (vk 1))⁻¹ • g₁)

/-- The t-SDH witness wins for every supported trapdoor. -/
theorem tSdhExperiment_tauExtractingAdversary (g₁ : G₁) (hg₂ : g₂ ≠ 0) (D : ℕ) :
    Pr{let b ← TSDH.experiment g₁ g₂ (tauExtractingAdversary (F := F) g₁ hg₂ D)}[b = true] =
      1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro b hb
  unfold TSDH.experiment at hb
  obtain ⟨τ, hτ, h⟩ := mem_support_bind_peel _ _ hb
  have hne := sampleTrapdoor_ne_zero hτ
  simpa [tauExtractingAdversary, dlogOf_generate, SDH.srs, dlogOf_smul, hne] using h

/-- Use the canonical KZG trapdoor answer for ARSDH with any D + 2 distinct points. -/
noncomputable def arsdhExtractingAdversary (hg₂ : g₂ ≠ 0) (pts : Fin (D + 2) ↪ F) :
    ARSDH.Adversary F G₁ G₂ D :=
  fun ck vk => pure (KZG.FunctionBinding.trapdoorAnswer pts ck (dlogOf hg₂ (vk 1)))

/-- The ARSDH witness wins by the canonical pointwise proof for the trapdoor branch. -/
theorem arsdhExperiment_arsdhExtractingAdversary (he : e g₁ g₂ ≠ 0)
    (pts : Fin (D + 2) ↪ F) :
    Pr{let b ← ARSDH.experiment g₁ g₂
      (arsdhExtractingAdversary (KZG.ne_zero_right_of_pairing_ne_zero he) pts)}[b = true] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro b hb
  unfold ARSDH.experiment at hb
  obtain ⟨τ, -, h⟩ := mem_support_bind_peel _ _ hb
  have hw := KZG.FunctionBinding.trapdoorAnswer_wins he τ pts
  simp only [arsdhExtractingAdversary, dlogOf_generate, pure_bind, support_pure,
    Set.mem_singleton_iff] at h
  rw [h, decide_eq_true_eq]
  exact hw

end ArkLibVacuity

#print axioms ArkLibVacuity.tSdhExperiment_tauExtractingAdversary
#print axioms ArkLibVacuity.arsdhExperiment_arsdhExtractingAdversary
