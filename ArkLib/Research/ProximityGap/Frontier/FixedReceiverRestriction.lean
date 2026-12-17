/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The dimension of fixed-receiver local consistency

A local polynomial restriction is membership in the image of a single code
subspace under the restriction map. All supports must constrain the same
receiver vector. The exact dimension identity below binds that condition to
coordinate rank; it is not a whole-list safety theorem.
-/
set_option autoImplicit false
namespace ProximityGap.FixedReceiverRestriction
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V]

/-- Receiver vectors whose restriction is the restriction of a codeword. -/
def compatible (C : Submodule F V) (L : V →ₗ[F] W) : Submodule F V :=
  (C.map L).comap L

omit [FiniteDimensional F V] in
theorem mem_compatible (C : Submodule F V) (L : V →ₗ[F] W) (v : V) :
    v ∈ compatible C L ↔ ∃ c ∈ C, L v = L c := by
  simp only [compatible, Submodule.mem_comap, Submodule.mem_map]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,h.symm⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,h.symm⟩

omit [FiniteDimensional F V] in
theorem compatible_eq_sup (C : Submodule F V) (L : V →ₗ[F] W) :
    compatible C L = C ⊔ L.ker := by
  exact Submodule.comap_map_eq L C

/-- Injectivity of the restriction on the code gives the exact local codimension. -/
theorem compatible_finrank (C : Submodule F V) (L : V →ₗ[F] W)
    (hinj : Disjoint C L.ker) :
    Module.finrank F (compatible C L) + Module.finrank F L.range =
      Module.finrank F V + Module.finrank F C := by
  rw [compatible_eq_sup]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq C L.ker
  rw [hinj.eq_bot] at hs
  simp only [finrank_bot, add_zero] at hs
  have h := L.finrank_range_add_finrank_ker
  omega

/-- Any independent observed coordinates lower the residual receiver dimension. -/
theorem defect_le_of_rank (C : Submodule F V) (L : V →ₗ[F] W)
    (hinj : Disjoint C L.ker) (d b : ℕ)
    (hd : Module.finrank F V = Module.finrank F C + d)
    (hb : Module.finrank F C + b ≤ Module.finrank F L.range) :
    Module.finrank F (compatible C L) - Module.finrank F C ≤ d-b := by
  have h := compatible_finrank C L hinj
  omega

/-- If simultaneous restrictions leave only the code, every compatible receiver
is one global codeword. A distinct local message requires an additional proof
that its support determines it uniquely. -/
theorem eq_code_of_finrank (C U : Submodule F V) (hCU : C ≤ U)
    (hdim : Module.finrank F U ≤ Module.finrank F C) : U = C := by
  exact (Submodule.eq_of_le_of_finrank_le hCU hdim).symm

#print axioms mem_compatible
#print axioms compatible_eq_sup
#print axioms compatible_finrank
#print axioms defect_le_of_rank
#print axioms eq_code_of_finrank
end ProximityGap.FixedReceiverRestriction
