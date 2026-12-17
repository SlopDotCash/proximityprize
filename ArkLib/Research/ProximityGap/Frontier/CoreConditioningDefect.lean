/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-!
# Conditioning on a shared information core preserves excess dimension

Restriction to a core has the same full image on the code and on the receiver
space. Passing to its kernel removes the same number of dimensions from both.
For Reed--Solomon codes, division by the core locator then identifies that
kernel with the shortened polynomial problem. This is not a list bound.
-/
set_option autoImplicit false
namespace ProximityGap.CoreConditioningDefect
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
/-- A restriction already surjective on the code splits every receiver into
a codeword and a vector vanishing on the core. -/
theorem code_sup_kernel (C : Submodule F V) (L : V →ₗ[F] W)
    (hC : C.map L = ⊤) : C ⊔ L.ker = ⊤ := by
  rw [← Submodule.comap_map_eq L C, hC, Submodule.comap_top]

/-- The exact excess dimension is unchanged by imposing the common core. -/
theorem defect_preserved (C : Submodule F V) (L : V →ₗ[F] W)
    (hC : C.map L = ⊤) :
    Module.finrank F V - Module.finrank F C =
      Module.finrank F L.ker - Module.finrank F (C ⊓ L.ker : Submodule F V) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq C L.ker
  rw [code_sup_kernel C L hC, finrank_top] at h
  omega

/-- Discarding support constraints cannot lower the dimension excess. -/
theorem discard_constraints (U V' : Submodule F V) (k : ℕ) (hUV : U ≤ V') :
    Module.finrank F U-k ≤ Module.finrank F V'-k := by
  exact Nat.sub_le_sub_right (Submodule.finrank_mono hUV) k

#print axioms code_sup_kernel
#print axioms defect_preserved
#print axioms discard_constraints
end ProximityGap.CoreConditioningDefect
