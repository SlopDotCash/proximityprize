/-
Copyright (c) 2026 Ember Arlynx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ember Arlynx
-/
import Mathlib.Algebra.Module.Torsion.Free
import VCVio.CryptoFoundations.HardnessAssumptions.SDH

/-!
# Trapdoor recovery from the public second-source reference string

This is a choice-based witness for unrestricted functions on the concrete group.
The idea comes from ArkLib PR #655, commit 783068782ce0d4186c02eeb385ae15d41701e9db.
VCVio's additive reference string exposes the scalar multiple in coordinate one.
-/

namespace ArkLibVacuity

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- A left inverse to multiplication of a nonzero vector by a field scalar. -/
noncomputable def dlogOf {g : G} (_hg : g ≠ 0) : G → F :=
  Function.invFun (· • g : F → G)

/-- The reference-string scalar is unique since its base is nonzero. -/
theorem dlogOf_smul {g : G} (hg : g ≠ 0) (τ : F) :
    dlogOf hg (τ • g) = τ :=
  Function.leftInverse_invFun (smul_left_injective F hg) τ

/-- The second source of the public reference string determines the trapdoor. -/
theorem dlogOf_generate {G₁ : Type} [SMul F G₁] (g₁ : G₁) {g₂ : G} (hg₂ : g₂ ≠ 0)
    (D : ℕ) (τ : F) : dlogOf hg₂ ((SDH.srs g₁ g₂ τ D).2 1) = τ :=
  dlogOf_smul hg₂ τ

end ArkLibVacuity
