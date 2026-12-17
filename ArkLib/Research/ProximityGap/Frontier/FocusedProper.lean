/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedCofactors
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-! # Properness after moving the grid variable to the coefficient field

A prime factor of positive last degree cannot divide a nonzero denominator
in the grid variable. Consequently a proper polynomial section stays
proper after passing to the rational function field.
-/
set_option autoImplicit false
open MvPolynomial PolynomialDifferential
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient

section Localization
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {σ R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem properAfterMap {H B : MvPolynomial σ R} (w : σ → ℕ)
    (hp : Prime H) (hw : 0 < weightedTotalDegree w H) (h : ¬ H ∣ B) :
    ¬ MvPolynomial.map (algebraMap R K) H ∣ MvPolynomial.map (algebraMap R K) B := by
  rintro ⟨Q, hQ⟩
  let S := (nonZeroDivisors R).map (C (σ := σ))
  obtain ⟨⟨P,d⟩, he⟩ := IsLocalization.surj S Q
  change Q * MvPolynomial.map (algebraMap R K) d.val = MvPolynomial.map (algebraMap R K) P at he
  have hd : H ∣ B * d.val := by
    refine ⟨P, ?_⟩
    apply MvPolynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
    rw [map_mul, hQ, mul_assoc, he, map_mul]
  have hd' := (hp.dvd_or_dvd hd).resolve_left h
  obtain ⟨r,hr,hrd⟩ := d.property
  rw [← hrd] at hd'
  have hc := weightedTotalDegree_le_of_dvd w hd'
    (C_ne_zero.mpr (nonZeroDivisors.ne_zero hr))
  rw [weightedTotalDegree_C] at hc
  exact Nat.not_le_of_lt hw hc

end Localization

variable {F K : Type*} [Field F] [Field K] [Algebra (Polynomial F) K]
  [IsFractionRing (Polynomial F) K]

theorem properJets {H B : DifferentialPolynomial F 4}
    (hp : Prime H) (hq : 0 < weightedTotalDegree lastWt H) (h : ¬ H ∣ B) :
    ¬ jets (algebraMap (Polynomial F) K) H ∣ jets (algebraMap (Polynomial F) K) B := by
  let e := optionEquivRight F (Fin 5)
  let w : Fin 5 → ℕ := fun j : Fin 5 => if j.val = 4 then 1 else 0
  have hw : 0 < weightedTotalDegree w (e H) := by
    dsimp only [e]
    rw [weightedTotalDegree_optionEquivRight]
    have hw' : (fun v : Option (Fin 5) => v.elim 0 w) = lastWt := by
      funext v
      cases v <;> rfl
    rw [hw']
    exact hq
  have hn : ¬ e H ∣ e B := by
    intro hd
    apply h
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hd
  exact properAfterMap (K := K) w ((MulEquiv.prime_iff e).mpr hp) hw hn

#print axioms properAfterMap
#print axioms properJets
end ProximityGap.FocusedGradeBudget
