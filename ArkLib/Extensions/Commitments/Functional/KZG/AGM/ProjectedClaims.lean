/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib PR #1609 (b6d2df5642a657ec09fb8128e792fab08a63ea5c).
-/
module

public import ArkLib.Commitments.Functional.KZG.Generic.Security

/-! # Extracting a projected list of KZG opening claims

The canonical interface reads claims directly from a list. These variants accept a projection
from arbitrary output data, including fixed-length padding.
-/

@[expose] public section

open CompPoly OracleComp OracleSpec
open scoped ENNReal

namespace KZG.AGM

variable {F G₁ G₂ Gₜ D : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq G₂] [DecidableEq Gₜ] {n : ℕ}
  {e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ} {g₁ : G₁} {g₂ : G₂}

omit [SampleableType F] [DecidableEq G₂] in
/-- A function-binding winner has an accepted opening inconsistent with the commitment's own
coefficient vector, since that vector is among those quantified over by the existing game.
The claims are read from the output data by `claims`. -/
theorem functionBindingWins_implies_extract_of_claims (claims : D → List (F × F)) (vk : Fin 2 → G₂)
    (out : Output F G₁ G₂ D)
    (h : functionBindingWins (n := n) e g₁ vk (point out 0, openings claims out) = true) :
    extractWins (n := n) e g₁ vk claims out = true := by
  simp only [functionBindingWins, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h.2
  simp only [not_exists, not_forall] at hn
  obtain ⟨o, ho, hbad⟩ := hn (coefficients (n := n) out 0)
  simp only [extractWins, List.any_eq_true]
  refine ⟨o, ho, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1 o ho, Ne.symm hbad⟩

omit [SampleableType F] [DecidableEq G₂] in
/-- A function-binding winner supplies the all-accepted binding witness. The claims are read
from the output data by `claims`. -/
theorem functionBindingWins_bindingWitness_of_claims (claims : D → List (F × F)) (vk : Fin 2 → G₂)
    (out : Output F G₁ G₂ D)
    (h : functionBindingWins (n := n) e g₁ vk (point out 0, openings claims out) = true) :
    bindingWitness (n := n) e g₁ vk claims out := by
  have hx := functionBindingWins_implies_extract_of_claims (n := n) claims vk out h
  constructor
  · simp only [functionBindingWins, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1
  · simp only [extractWins, openings, List.any_eq_true, List.mem_ofFn] at hx
    obtain ⟨o, ⟨i, rfl⟩, hi⟩ := hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨i, hi.2⟩

end KZG.AGM
