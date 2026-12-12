/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! # Extra local multiples of the differential equation

The ambient space consists of jets. The ordinary image and the image of
multiplication by the differential factor are subspaces of it.
These lemmas bound their intersection and compute the local gain. The
construction of the multiplication map is in mca-packet-projection.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaPacketProjection
open Module

/-- Only the projection outside the original cap is lost. -/
theorem project {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [FiniteDimensional K E]
    (mult : E →ₗ[K] V) (ordinary : Submodule K V)
    (base input output added lost : ℕ)
    (hinj : Function.Injective mult)
    (hdim : base + input * added ≤ finrank K E)
    (hcap : finrank K (ordinary ⊔ LinearMap.range mult : Submodule K V) ≤
      finrank K ordinary + output * lost) :
    base + input * added ≤
      finrank K (ordinary ⊓ LinearMap.range mult : Submodule K V) + output * lost := by
  have hf := ordinary.finrank_sup_add_finrank_inf_eq (LinearMap.range mult)
  have hm : finrank K (LinearMap.range mult) = finrank K E :=
    (LinearEquiv.ofInjective mult hinj).finrank_eq.symm
  omega

/-- The triangular counts in one homogeneous layer after clearing halves. -/
theorem layer (H L m : ℤ) :
    (L+m-1)*(2*H-(L+m-1)-1) - L*(2*(H+1)-L-1) =
      2*((m-1)*H-m*L) - m*(m-1) := by
  ring

/-- Extra scalar powers at the output must be paid even if they were
excluded from the new input monomials. -/
theorem discount (B h added lost : ℤ) :
    (B-h-199)*added - (B-h+1)*lost =
      (B-h+1)*(added-lost) - 200*added := by
  ring

/-- The change in the local dimension using the two scalar ranges. -/
def net (B h added lost : ℕ) : ℕ := (B-h-199)*added - (B-h+1)*lost

/-- Check the six changes in local cost from the two independent counts. -/
theorem prices :
    net 300000000 10034 921041 904908 = 4839553929411 ∧
    net 300000000 10034 80146 75691 = 1336439273785 ∧
    net (2^40) 532308 135413700051 135368749999 = 49423053833168504188 ∧
    net (2^40) 532308 11071144396 11058644636 = 13743622596470708240 ∧
    net (2^44) 1596922 3654416764187 3654012202106 = 7117130018531059599695 ∧
    net (2^44) 1596922 298461457375 298348959533 = 1979082726716858330790 := by
  decide

#print axioms project
#print axioms layer
#print axioms discount
#print axioms prices

end ProximityGap.McaPacketProjection
