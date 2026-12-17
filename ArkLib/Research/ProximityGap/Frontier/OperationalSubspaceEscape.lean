/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lossless operational affine lifting

The subspace-family escape theorem chooses one direction outside every proper
support kernel. This removes the averaging loss in the operational line-to-space
conversion. See `docs/research/proximity-gap/operational-lossless-lift.md`.
-/

open scoped BigOperators

namespace ProximityGap.OperationalLosslessLift

section Escape

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]

/-- A proper-subspace cover forces a pair for which every affine scalar has
membership in some subspace not containing the pair. Contrapositively, if every
pair has a nonbad scalar, there is one vector outside the entire family. -/
theorem exists_escape_of_pair_escape (K : J → Submodule F V)
    (hproper : ∀ j, K j ≠ ⊤)
    (hpair : ∀ a b : V, ∃ z : F, ∀ j,
      a + z • b ∈ K j → a ∈ K j ∧ b ∈ K j) :
    ∃ v : V, ∀ j, v ∉ K j := by
  classical
  let b := Module.finBasis F V
  have fold : ∀ S : Finset (Fin (Module.finrank F V)),
      ∃ v : V, ∀ j, v ∈ K j → ∀ i ∈ S, b i ∈ K j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨z, hz⟩ := hpair v (b i)
      refine ⟨v + z • b i, fun j hj k hk => ?_⟩
      obtain ⟨hvj, hij⟩ := hz j hj
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hij
      · exact hv j hvj k hk
  obtain ⟨v, hv⟩ := fold Finset.univ
  refine ⟨v, fun j hj => hproper j (top_unique ?_)⟩
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hv j hj i (Finset.mem_univ _)

end Escape

end ProximityGap.OperationalLosslessLift

#print axioms ProximityGap.OperationalLosslessLift.exists_escape_of_pair_escape
