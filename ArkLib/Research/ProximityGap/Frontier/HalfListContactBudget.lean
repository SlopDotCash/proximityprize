/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.Contact
import ArkLib.Data.Polynomial.Differential.JetDegree
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The separant loses one contact order: the ordinary site-cost row

For a first-order equation `g(X, Y₀, Y₁)` the local substitution at a received point `(x, y)` is
`X ↦ x + T`, `Y₀ ↦ y + T Y + T E`, `Y₁ ↦ Y`. It satisfies the chain rule
`L(∂g/∂Y₁) = ∂_Y L(g) - ∂_E L(g)` (`unscaledLocalSubstitution_separant`). Differentiation in `Y`
keeps every contact order and differentiation in `E` lowers it by one. Hence if `g` satisfies the
order-`k` local constraints at `(x, y)`, its separant satisfies those of order `k - 1`
(`satisfiesLocalConstraints_separant`). This holds over every commutative ring.

Along any polynomial `P` through the point, the separant specialization is therefore divisible by
`(X - x)^(k - 1)`. Summing over the agreement sites of one solution gives the ordinary contact
budget `∑ (k_i - 1) ≤ deg (∂g/∂Y₁)(X, P, P')` (`sum_contact_sub_one_le_natDegree`). It is the
local input of the ordinary mean-contact estimate `E[p (o - 1)] ≤ (wdeg g - (w - 1))/n` used by
the written secondary interpolations at every rate.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.HalfListContactBudget

open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative

variable {R : Type*} [CommRing R]

/-- The chain rule on the three generators. -/
theorem unscaledLocalSubstitution_separant_X (x y : R) (i : JetVariable 1) :
    unscaledLocalSubstitution 1 x y (pderiv (some 1) (X i)) =
      pderiv (localY 0) (unscaledLocalSubstitution 1 x y (X i)) -
        pderiv (localE 1) (unscaledLocalSubstitution 1 x y (X i)) := by
  rcases i with _ | j
  · simp [unscaledLocalSubstitution, unscaledLocalImage, localT, localY, localE, localAux,
      pderiv_X]
  · fin_cases j
    · simp [unscaledLocalSubstitution, unscaledLocalImage, localCorrection, localT, localY,
        localE, localAux, pderiv_X]
    · show unscaledLocalSubstitution 1 x y (pderiv (some 1) (X (some (1 : Fin 2)))) =
        pderiv (localY 0) (unscaledLocalSubstitution 1 x y (X (some (1 : Fin 2)))) -
          pderiv (localE 1) (unscaledLocalSubstitution 1 x y (X (some (1 : Fin 2))))
      have h1 : unscaledLocalSubstitution 1 x y (X (some (1 : Fin 2))) =
          (X (localY 0) : LocalPolynomial R 1) := by
        simp only [unscaledLocalSubstitution, bind₁_X_right, unscaledLocalImage]
        rfl
      rw [h1]
      simp [localY, localE, localAux, pderiv_X]

/-- **Chain rule for the first-order local substitution.** -/
theorem unscaledLocalSubstitution_separant (x y : R) (g : DifferentialPolynomial R 1) :
    unscaledLocalSubstitution 1 x y (separant g 1) =
      pderiv (localY 0) (unscaledLocalSubstitution 1 x y g) -
        pderiv (localE 1) (unscaledLocalSubstitution 1 x y g) := by
  unfold separant
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, map_add]
    ring
  | mul_X p i hp =>
    set L := unscaledLocalSubstitution (R := R) 1 x y
    have h1 : pderiv (some (1 : Fin 2)) (p * X i) =
        p * pderiv (some 1) (X i) + X i * pderiv (some 1) p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h2 (v : LocalVariable 1) : pderiv v (L p * L (X i)) =
        L p * pderiv v (L (X i)) + L (X i) * pderiv v (L p) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_add, map_mul, map_mul, map_mul, h2, h2, hp,
      unscaledLocalSubstitution_separant_X x y i]
    ring

/-- Adding one jet variable `Y` keeps the contact order; adding `E` raises it by one. -/
theorem localContactOrder_add_single_Y (e : LocalVariable 1 →₀ ℕ) :
    localContactOrder 1 (e + Finsupp.single (localY 0) 1) = localContactOrder 1 e := by
  unfold localContactOrder
  rw [map_add, Finsupp.weight_single, localContactWeight_Y, smul_zero, add_zero]

theorem localContactOrder_add_single_E (e : LocalVariable 1 →₀ ℕ) :
    localContactOrder 1 (e + Finsupp.single (localE 1) 1) = localContactOrder 1 e + 1 := by
  unfold localContactOrder
  rw [map_add, Finsupp.weight_single, localContactWeight_E, smul_eq_mul, mul_one]

/-- **The separant loses at most one contact order.** If `g` satisfies the order-`k` local
constraints at `(x, y)`, its separant in `Y₁` satisfies those of order `k - 1`. -/
theorem satisfiesLocalConstraints_separant (k : ℕ) (x y : R) (g : DifferentialPolynomial R 1)
    (hg : SatisfiesLocalConstraints k x y g) :
    SatisfiesLocalConstraints (k - 1) x y (separant g 1) := by
  unfold SatisfiesLocalConstraints localConstraintAt at hg ⊢
  rw [LinearMap.comp_apply, projectLowContact_eq_zero_iff] at hg ⊢
  intro e he
  have hY : (unscaledLocalSubstitution 1 x y g).coeff (e + Finsupp.single (localY 0) 1) = 0 :=
    hg (e + Finsupp.single (localY 0) 1) (by rw [localContactOrder_add_single_Y]; omega)
  have hE : (unscaledLocalSubstitution 1 x y g).coeff (e + Finsupp.single (localE 1) 1) = 0 :=
    hg (e + Finsupp.single (localE 1) 1) (by rw [localContactOrder_add_single_E]; omega)
  change (unscaledLocalSubstitution 1 x y (separant g 1)).coeff e = 0
  rw [unscaledLocalSubstitution_separant, MvPolynomial.coeff_sub, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, hY, hE]
  ring

/-- Along every polynomial through `(x, y)`, the separant specialization is divisible by
`(X - x)^(k - 1)` when `g` satisfies the order-`k` constraints there. -/
theorem X_sub_C_pow_dvd_separant_specialization (k : ℕ) {x y : R}
    (g : DifferentialPolynomial R 1) (hg : SatisfiesLocalConstraints k x y g) (P : Polynomial R)
    (hP : P.eval x = y) :
    (Polynomial.X - Polynomial.C x) ^ (k - 1) ∣ differentialSpecialization (separant g 1) P :=
  X_sub_C_pow_dvd_differentialSpecialization_of_contact (separant g 1) P x y hP
    (satisfiesLocalConstraints_separant k x y g hg)

/-- **Ordinary contact budget.** Let `P` have a nonzero separant specialization (it need not solve
`g`), and let `g` satisfy the order-`k i` local constraints at the distinct agreement sites
`i ∈ H` of `P`. Then `∑_{i ∈ H} (k i - 1) ≤ deg (∂g/∂Y₁)(X, P, P')`, and the right side is at
most `wdeg g - (w - 1)` when `deg P ≤ w`. -/
theorem sum_contact_sub_one_le_natDegree {F ι : Type*} [Field F] (g : DifferentialPolynomial F 1)
    (centers received : ι → F) (hcenters : Function.Injective centers) (k : ι → ℕ)
    (hcon : ∀ i, SatisfiesLocalConstraints (k i) (centers i) (received i) g)
    (P : Polynomial F) (H : Finset ι) (hH : ∀ i ∈ H, P.eval (centers i) = received i)
    (hne : differentialSpecialization (separant g 1) P ≠ 0) {w : ℕ} (hw : P.natDegree ≤ w) :
    ∑ i ∈ H, (k i - 1) ≤ differentialWeightedDegree w g - (w - 1) := by
  classical
  have hprod_dvd : (∏ i ∈ H, (Polynomial.X - Polynomial.C (centers i)) ^ (k i - 1)) ∣
      differentialSpecialization (separant g 1) P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr fun h => hij (hcenters h)).isUnit).pow_left.pow_right
    · intro i hi
      exact X_sub_C_pow_dvd_separant_specialization (k i) g (hcon i) P (hH i hi)
  have hprod_deg : (∏ i ∈ H, (Polynomial.X - Polynomial.C (centers i)) ^ (k i - 1)).natDegree =
      ∑ i ∈ H, (k i - 1) := by
    rw [Polynomial.natDegree_prod _ _
      (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (centers i)))]
    simp [Polynomial.natDegree_pow]
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hne
  have hdeg := natDegree_differentialSpecialization_separant_le_sub g 1 P hw
  rw [hprod_deg] at hle
  exact hle.trans (by simpa using hdeg)

open Classical in
/-- **Group contact budget.** Summed over a finite family `G` of polynomials of degree at most `w`
with nonzero separant specializations, the site occupancies weighted by `k i - 1` are at most
`|G| (wdeg g - (w - 1))`. With occupancy `p_i = #{P ∈ G : P(x_i) = y_i} / |G|` this is the
ordinary row `E[p (k - 1)] ≤ (wdeg g - (w - 1)) / n`. -/
theorem group_contact_budget {F ι : Type*} [Field F] [Fintype ι] (g : DifferentialPolynomial F 1)
    (centers received : ι → F) (hcenters : Function.Injective centers) (k : ι → ℕ)
    (hcon : ∀ i, SatisfiesLocalConstraints (k i) (centers i) (received i) g)
    {w : ℕ} (G : Finset (Polynomial F))
    (hG : ∀ P ∈ G, P.natDegree ≤ w ∧ differentialSpecialization (separant g 1) P ≠ 0) :
    ∑ i, (G.filter fun P => P.eval (centers i) = received i).card * (k i - 1) ≤
      G.card * (differentialWeightedDegree w g - (w - 1)) := by
  have hswap : ∑ i, (G.filter fun P => P.eval (centers i) = received i).card * (k i - 1) =
      ∑ P ∈ G, ∑ i ∈ Finset.univ.filter (fun i => P.eval (centers i) = received i), (k i - 1) := by
    simp only [Finset.card_filter, Finset.sum_mul, Finset.sum_filter, ite_mul, one_mul, zero_mul]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ P ∈ G, ∑ i ∈ Finset.univ.filter (fun i => P.eval (centers i) = received i), (k i - 1)
      ≤ ∑ _P ∈ G, (differentialWeightedDegree w g - (w - 1)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        exact sum_contact_sub_one_le_natDegree g centers received hcenters k hcon P _
          (fun i hi => (Finset.mem_filter.mp hi).2) (hG P hP).2 (hG P hP).1
    _ = G.card * (differentialWeightedDegree w g - (w - 1)) := by simp

end ArkLib.ProximityGap.Frontier.HalfListContactBudget

#print axioms ArkLib.ProximityGap.Frontier.HalfListContactBudget.satisfiesLocalConstraints_separant
#print axioms ArkLib.ProximityGap.Frontier.HalfListContactBudget.sum_contact_sub_one_le_natDegree
#print axioms ArkLib.ProximityGap.Frontier.HalfListContactBudget.group_contact_budget
