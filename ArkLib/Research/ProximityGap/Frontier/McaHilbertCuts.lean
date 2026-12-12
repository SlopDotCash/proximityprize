/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite-dimensional bounds for two hypersurface cuts

For evaluation on an intersection, both spaces of multiples vanish. Their
overlap is controlled by the source of multiples of the product. The estimate
only requires containment of the overlap in the third image.

The application to filtered polynomials, degree estimates and terminal curves
is in mca-hilbert-cuts.md. The numerical statements below check the last
inequalities with supplied charges.
-/

set_option autoImplicit false

namespace ProximityGap.McaHilbertCuts
open Module

section
variable {K : Type*} [Field K]
    {V W U T X : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- A single injective family in the kernel gives one Hilbert difference. -/
theorem single (E : V →ₗ[K] W) (L : U →ₗ[K] V)
    (hinj : Function.Injective L) (hL : LinearMap.range L ≤ LinearMap.ker E) :
    finrank K (LinearMap.range E) + finrank K U ≤ finrank K V := by
  have hl := Submodule.finrank_mono hL
  rw [LinearMap.finrank_range_of_inj hinj] at hl
  exact (Nat.add_le_add_left hl _).trans_eq E.finrank_range_add_finrank_ker

/-- Two differences. The common-multiple map need not be injective. -/
theorem two (E : V →ₗ[K] W) (L : U →ₗ[K] V) (R : T →ₗ[K] V) (C : X →ₗ[K] V)
    (hl : Function.Injective L) (hr : Function.Injective R)
    (hL : LinearMap.range L ≤ LinearMap.ker E) (hR : LinearMap.range R ≤ LinearMap.ker E)
    (hC : LinearMap.range L ⊓ LinearMap.range R ≤ LinearMap.range C) :
    finrank K (LinearMap.range E) + finrank K U + finrank K T ≤ finrank K V + finrank K X := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (LinearMap.range R)
  rw [LinearMap.finrank_range_of_inj hl, LinearMap.finrank_range_of_inj hr] at hd
  have hs := Submodule.finrank_mono (sup_le hL hR)
  have hi := Submodule.finrank_mono hC
  have hc := C.finrank_range_add_finrank_ker
  have he := E.finrank_range_add_finrank_ker
  omega

end

/-- Multiplicity on a proper cut is paid before the three terminal degrees. -/
theorem repeated {degree mult den numerator t labels : ℕ}
    (hm : 0 < mult) (hd : 0 < den) (hdeg : degree * mult * den ≤ numerator)
    (hlabels : labels ≤ degree * t ^ 3) :
    labels ≤ numerator / (mult * den) * t ^ 3 := by
  rw [Nat.mul_assoc] at hdeg
  exact hlabels.trans (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (Nat.mul_pos hm hd)).2 hdeg))

/-- Minimum field budget in the three sponsor rows. -/
def budget : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2 ^ 128

/-- The quarter-rate charges must stay paired by case. -/
theorem quarter (fixed last : ℕ)
    (cases :
      (fixed ≤ 11224208388168045194640835624594117668 ∧
       last ≤ 142627410785525813132452591742653728000) ∨
      (fixed ≤ 14608475357514122389043328029056286414 ∧
       last ≤ 138582411414449646166030413154606400000)) :
    fixed + last ≤ budget := by
  have hb : budget = 154095187621958656428822154526901524485 := by decide
  omega

/-- Fixed charges plus the largest remaining alternative for each lower rate. -/
theorem lowerRates :
    8354351821120010572248827850112709798 + 145573977716760412210609954374848234316 ≤ budget ∧
    8107337529934609703812555523426420300 + 145621237589669329224990477616443688233 ≤ budget ∧
    2 ^ 30 + 1 - 486431063 = (587310762 : ℕ) ∧
    2 ^ 30 + 1 - 322930100 = (750811725 : ℕ) ∧
    2 ^ 30 + 1 - 214809511 = (858932314 : ℕ) := by decide

#print axioms single
#print axioms two
#print axioms repeated
#print axioms quarter
#print axioms lowerRates

end ProximityGap.McaHilbertCuts
