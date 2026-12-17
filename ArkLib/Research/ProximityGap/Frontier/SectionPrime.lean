/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedSection

/-! # Prime first equations and exact jet degrees after localization -/
set_option autoImplicit false
noncomputable section
open MvPolynomial PolynomialDifferential
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient

section Localization
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {σ R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem primeAfterMap {H : MvPolynomial σ R} (w : σ → ℕ)
    (hp : Prime H) (hw : 0 < weightedTotalDegree w H) :
    Prime (MvPolynomial.map (algebraMap R K) H) := by
  let f := MvPolynomial.map (σ := σ) (algebraMap R K)
  let S := (nonZeroDivisors R).map (C (σ := σ))
  have inj : Function.Injective f :=
    MvPolynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  change Prime (f H)
  refine ⟨fun h => hp.ne_zero (inj (h.trans (map_zero f).symm)), ?_, ?_⟩
  · intro hu
    have hn : ¬ H ∣ 1 := fun h => hp.not_isUnit (isUnit_iff_dvd_one.mpr h)
    have h := properAfterMap (K := K) w hp hw hn
    exact h (by rw [map_one]; exact isUnit_iff_dvd_one.mp hu)
  intro a b hab
  obtain ⟨⟨P,d⟩, ha⟩ := IsLocalization.surj S a
  obtain ⟨⟨Q,e⟩, hb⟩ := IsLocalization.surj S b
  change a * f d.val = f P at ha
  change b * f e.val = f Q at hb
  have div : f H ∣ f (P*Q) := by
    rw [map_mul,← ha,← hb,mul_mul_mul_comm]
    exact hab.mul_right _
  have src : H ∣ P*Q := by
    by_contra h
    exact properAfterMap (K := K) w hp hw h div
  rcases hp.dvd_or_dvd src with h | h
  · left
    have hd : IsUnit (f d.val) := IsLocalization.map_units (MvPolynomial σ K) d
    apply hd.dvd_mul_right.mp
    rw [ha]
    exact map_dvd f h
  · right
    have he : IsUnit (f e.val) := IsLocalization.map_units (MvPolynomial σ K) e
    apply he.dvd_mul_right.mp
    rw [hb]
    exact map_dvd f h

end Localization

variable {F K : Type*} [Field F] [Field K] [Algebra (Polynomial F) K]
  [IsFractionRing (Polynomial F) K]

theorem primeJets {H : DifferentialPolynomial F 4}
    (hp : Prime H) (hq : 0 < weightedTotalDegree lastWt H) :
    Prime (jets (algebraMap (Polynomial F) K) H) := by
  let e := optionEquivRight F (Fin 5)
  let w : Fin 5 → ℕ := fun j => if j.val = 4 then 1 else 0
  have hw : 0 < weightedTotalDegree w (e H) := by
    dsimp only [e]
    rw [weightedTotalDegree_optionEquivRight]
    have hw' : (fun v : Option (Fin 5) => v.elim 0 w) = lastWt := by
      funext v
      cases v <;> rfl
    rw [hw']
    exact hq
  exact primeAfterMap (K := K) w ((MulEquiv.prime_iff e).mpr hp) hw

theorem exactJetsWeight (H : DifferentialPolynomial F 4) (w : Fin 5 → ℕ) :
    weightedTotalDegree w (jets (algebraMap (Polynomial F) K) H) =
      weightedTotalDegree (fun v => v.elim 0 w) H := by
  rw [← weightedTotalDegree_optionEquivRight]
  change weightedTotalDegree w
    (MvPolynomial.map (algebraMap (Polynomial F) K) (optionEquivRight F (Fin 5) H)) = _
  unfold weightedTotalDegree
  rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial F) K)]

#print axioms primeJets
#print axioms exactJetsWeight
end ProximityGap.FocusedGradeBudget
