/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeSeparableDifferential
import ArkLib.Research.ProximityGap.Frontier.CubicPolarDescent
import ArkLib.Research.ProximityGap.Frontier.IntrinsicReceivedSections
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.FieldTheory.IsSepClosed

/-! # Descent of the ordinary-polar sheet budget to the genuine coefficient field -/

namespace ArkLib.ProximityGap.Frontier.SecondPrimeOrdinarySiteBudget

open Polynomial Finset
open scoped Differential
open GenericProjectivePolarGcd JetMultiplierGraph TruncatedJetMultipliers ReceivedPolarContacts
open CanonicalQuarticSiteOrder ScalarHessianLocalOrder

set_option maxRecDepth 4096

variable {K k : Type} [Field K] [Field k]
noncomputable local instance [Differential K] : Differential K[X] := ⟨Differential.mapCoeffs⟩

/-- A second slope in the actual infinite constant field yields the sheet budget on the original
received sites, with the gcd measured over the original scalar field. All projective sheets,
extension of the derivation, and local leaders are supplied inside the proof. -/
theorem raw_budget [Differential K] [Infinite k] [DecidableEq K] (φ : k →+* K)
    (p : ℕ) [CharP K p] (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0)
    (F : K[X][X]) (hb : F.natDegree = 3) (hp : F.IsPrimitive)
    (hV : F.resultant F.derivative 3 3 ≠ 0) (hH : F.resultant (hessian F) 3 7 ≠ 0)
    (A : K[X]) (hA : A ≠ 0) (hAp : A.natDegree < p) (except : Finset k)
    (D : Finset K) (l : K → K) (hD : ∀ a ∈ D, a′ = 0) (hl : ∀ a ∈ D, (l a)′′ = 0) :
    ∃ c ∉ except, let B := F.resultant (polar (dx F) F.derivative (φ c)) 3 3
      B ≠ 0 ∧ 3 * (∑ a ∈ D, siteOrder F a (C (l a))) + 2 * (GCDMonoid.gcd A B).natDegree ≤
        2 * D.card + 4 * F.leadingCoeff.natDegree + (F.resultant (hessian F) 3 7).natDegree := by
  apply CubicPolarDescent.cubic_site_budget φ p h₂ h₃ F hb hp hV hH A hA hAp except D l
    (fun a => siteOrder F a (C (l a)))
  intro a ha
  refine ⟨hD a ha, hl a ha, ?_⟩
  have hs : shift F a (l a) = ReceivedJetContact.shifted F a (l a) := by
    rw [shift, ReceivedJetContact.shifted, map_taylor]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, taylorAlgHom_apply, taylor_C]
  rw [← hs]
  exact exists_leader_at_site F hp a (C (l a))

#print axioms raw_budget
end ArkLib.ProximityGap.Frontier.SecondPrimeOrdinarySiteBudget
