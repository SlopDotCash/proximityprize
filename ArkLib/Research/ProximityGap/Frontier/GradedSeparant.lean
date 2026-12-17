/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedTrajectory
import Mathlib.Tactic.FinCases

/-! # Fourth-order separant budget for regular messages

For the normalized local substitution L, apply T times the last visible
partial plus the error partial. The two terms from the zeroth jet cancel,
since their parameter factors are -T⁵ and T⁵. The resulting derivative
is T times the image of the separant. Both partials preserve divisibility
by Tᵍ, so one unit of contact can be lost.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
namespace ProximityGap.GradedQuotient

variable {K ι : Type*} [Field K]

set_option maxHeartbeats 800000 in
private theorem sep_generator (x y : K) (i : JetVariable 4) :
    X (localT 4) * normalizedLocalSubstitution 4 x y (pderiv (some 4) (X i)) =
      X (localT 4) * pderiv (localY 3) (normalizedLocalSubstitution 4 x y (X i)) +
        pderiv (localE 4) (normalizedLocalSubstitution 4 x y (X i)) := by
  cases i with
  | none => simp [localY,localE,localT,localAux]
  | some j =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [localCorrection,Fin.sum_univ_four,localY,localE,localT,localAux]
      ring
    · rw [normalizedLocalSubstitution_Y_succ]
      fin_cases k <;> simp [localY,localE,localT,localAux]

theorem sep_chain (x y : K) (G : DifferentialPolynomial K 4) :
    X (localT 4) * normalizedLocalSubstitution 4 x y (separant G 4) =
      X (localT 4) * pderiv (localY 3) (normalizedLocalSubstitution 4 x y G) +
        pderiv (localE 4) (normalizedLocalSubstitution 4 x y G) := by
  unfold separant
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,mul_add]
    rw [hp,hq]
    ring
  | mul_X p i hp =>
    let L := normalizedLocalSubstitution 4 x y
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,pderiv_mul,pderiv_mul]
    calc
      _ = X (localT 4) * L (pderiv (some 4) p) * L (X i) +
          L p * (X (localT 4) * L (pderiv (some 4) (X i))) := by unfold L; ring
      _ = _ := by
        unfold L
        rw [hp,sep_generator]
        ring

private theorem partial_divides (v : LocalVariable 4) (hv : localT 4 ≠ v)
    (P : LocalPolynomial K 4) (n : ℕ) (h : X (localT 4)^n ∣ P) :
    X (localT 4)^n ∣ pderiv v P := by
  obtain ⟨Q,rfl⟩ := h
  rw [pderiv_mul,pderiv_pow,pderiv_X_of_ne hv,mul_zero,zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem sep_contact {x y : K} {G : DifferentialPolynomial K 4} {g : ℕ}
    (h : SatisfiesLocalConstraints g x y G) :
    SatisfiesLocalConstraints (g-1) x y (separant G 4) := by
  rw [contact_iff] at h ⊢
  cases g with
  | zero => simp
  | succ n =>
    change X (localT 4)^n ∣ _
    have hn : (X (localT 4) : LocalPolynomial K 4) ≠ 0 := X_ne_zero _
    apply (mul_dvd_mul_iff_left hn).mp
    rw [← pow_succ',sep_chain]
    exact dvd_add (dvd_mul_of_dvd_right (partial_divides (localY 3) (by decide) _ _ h) _)
      (partial_divides (localE 4) (by decide) _ _ h)

theorem sep_degree (G : DifferentialPolynomial K 4) (P : Polynomial K) {D : ℕ}
    (hP : P.natDegree ≤ D) (hn : differentialSpecialization (separant G 4) P ≠ 0) :
    (differentialSpecialization (separant G 4) P).natDegree + (D - 4) ≤
      differentialWeightedDegree D G := by
  have hs : separant G 4 ≠ 0 := by
    intro he
    apply hn
    rw [he,differentialSpecialization,map_zero]
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hs
  have he' : G.coeff (e + Finsupp.single (some 4) 1) ≠ 0 := by
    intro hz
    rw [MvPolynomial.mem_support_iff,separant,coeff_pderiv,hz,zero_mul] at he
    exact he rfl
  have hl := le_weightedTotalDegree (differentialWeight D) (MvPolynomial.mem_support_iff.mpr he')
  rw [map_add,Finsupp.weight_single,one_smul] at hl
  change _ + (D - 4) ≤ differentialWeightedDegree D G at hl
  have ht := natDegree_differentialSpecialization_separant_le_sub G 4 P hP
  change _ ≤ differentialWeightedDegree D G - (D - 4) at ht
  omega

theorem regular_payment (G : DifferentialPolynomial K 4) (P : Polynomial K)
    (I : Finset ι) (x y : ι → K) (g : ι → ℕ) (hx : Function.Injective x)
    {D : ℕ} (hP : P.natDegree ≤ D) (hit : ∀ i ∈ I, P.eval (x i) = y i)
    (hc : ∀ i ∈ I, SatisfiesLocalConstraints (g i) (x i) (y i) G)
    (hn : differentialSpecialization (separant G 4) P ≠ 0) :
    (∑ i ∈ I, g i) + (D - 4) ≤ differentialWeightedDegree D G + I.card := by
  classical
  let S := differentialSpecialization (separant G 4) P
  have hsite (i : ι) (hi : i ∈ I) : g i ≤ S.rootMultiplicity (x i) + 1 := by
    have hroot : g i - 1 ≤ S.rootMultiplicity (x i) := (Polynomial.le_rootMultiplicity_iff hn).mpr
      (X_sub_C_pow_dvd_differentialSpecialization_of_contact _ P _ _ (hit i hi)
        (sep_contact (hc i hi)))
    omega
  have hsum := sum_le_sum hsite
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hsum
  have htot := Polynomial.sum_rootMultiplicity_le_natDegree (W := S) (I.image x)
  rw [sum_image hx.injOn] at htot
  have hs : S.natDegree + (D-4) ≤ differentialWeightedDegree D G := sep_degree G P hP hn
  omega

#print axioms sep_chain
#print axioms sep_contact
#print axioms sep_degree
#print axioms regular_payment
end ProximityGap.GradedQuotient
