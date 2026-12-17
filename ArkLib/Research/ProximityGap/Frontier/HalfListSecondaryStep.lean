/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfListKernelFloors
import ArkLib.Research.ProximityGap.Frontier.PrimeHDResultant
import ArkLib.Research.ProximityGap.Frontier.DrdosResultantDescent

/-!
# Rate-1/2 list floors: the secondary step for one heavy factor

`HalfListKernelFloors` reduces the written first-prime floor `319,373,769` to the hypothesis
`HeavyGroupBound`, and `half-list-kernel-floors.md` names four inputs of the written proof of
that hypothesis that were not in Lean. This module proves two of them and assembles the
secondary step they belong to.

* **Input (a), exact contact orders** (`unscaledLocalSubstitution_injective`,
  `hasExactLocalContactOrder_contactOrderAt`). Over an integral domain the unscaled local
  substitution `X ↦ x + T`, `Y₀ ↦ y + correction + T E` is injective, so every nonzero
  differential polynomial has an exact local contact order `contactOrderAt x y f` at every
  point. `satisfiesLocalConstraints_iff_le_contactOrderAt` identifies it with the largest order
  of local constraints that `f` satisfies there.
* **Input (c), the resultant bridge** (`toContact`, `evalContact_toContact`,
  `natDegree_toContact`, `contactWDeg_toContact_le`, `card_common_solutions_le`). The ring
  isomorphism `F[X, Y₀, Y₁] ≃ F[X][Y₀][Y₁]` carries differential specialization to
  `PrimeHDResultant.evalContact`, the derivative degree to the outer degree and the weighted degree
  to `contactWDeg`. Hence an irreducible `g` of positive derivative degree and any `Q` not
  divisible by `g` have at most
  `(deg_{Y₁} g · W_Q + s_Q · (wdeg g - deg_{Y₁} g · (w - 1))) / w` common polynomial solutions.
* **The secondary step** (`group_card_le_of_secondary_surplus`). For an irreducible `g` of
  positive derivative degree, if the quotient-contact surplus inequality of
  `PrimeHDQuotientContact.exists_quotient_contact_interpolant` holds at the exact contact orders
  of `g` at the received points, then the polynomials of degree at most `w` with at least `t`
  agreements that solve `g` number at most the resultant bound. No hypothesis on contact orders
  is left: they are the canonical `contactOrderAt`.

What this does **not** prove: `HeavyGroupBound` itself. The surplus inequality is still a
hypothesis; proving it for every heavy factor needs the mean-order rows (input (b)) and
certificates uniform in the weight of the factor (input (d)).
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.HalfListSecondaryStep

-- Keep univariate notation distinct from CompPoly’s scoped multivariate notation.
local notation:9000 R "[X]" => Polynomial R

open Polynomial MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open ArkLib.ProximityGap.Frontier.PrimeHDQuotientContact
open ArkLib.ProximityGap.Frontier.PrimeHDResultant
open ArkLib.ProximityGap.Frontier.HalfListKernelFloors

/-! ### Input (a): exact contact orders exist -/

section ExactContact

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Over an integral domain the unscaled local substitution is injective: the normalized
substitution factors through it. -/
theorem unscaledLocalSubstitution_injective [IsDomain R] (d : ℕ) (center received : R) :
    Function.Injective (unscaledLocalSubstitution d center received) := by
  intro a b hab
  apply DrdosResultantDescent.normalizedLocalSubstitution_injective d center received
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled]
  simp only [AlgHom.coe_comp, Function.comp_apply, hab]

/-- The local contact order of `f` at `(center, received)`: the least contact order of a monomial
of the unscaled local substitution of `f` (and `0` for `f = 0`). -/
noncomputable def contactOrderAt (center received : R) (f : DifferentialPolynomial R d) : ℕ :=
  sInf ((fun e => localContactOrder d e) ''
    ((unscaledLocalSubstitution d center received f).support : Set (LocalVariable d →₀ ℕ)))

/-- **Exact contact orders exist.** A nonzero differential polynomial over an integral domain has
exact local contact order `contactOrderAt` at every point. -/
theorem hasExactLocalContactOrder_contactOrderAt [IsDomain R] (center received : R)
    {f : DifferentialPolynomial R d} (hf : f ≠ 0) :
    HasExactLocalContactOrder center received f (contactOrderAt center received f) := by
  have hne : unscaledLocalSubstitution d center received f ≠ 0 := fun h =>
    hf (unscaledLocalSubstitution_injective d center received (by rw [h, map_zero]))
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
  have hS : ((fun e => localContactOrder d e) ''
      ((unscaledLocalSubstitution d center received f).support :
        Set (LocalVariable d →₀ ℕ))).Nonempty := ⟨_, e, he, rfl⟩
  refine ⟨fun e' he' => Nat.sInf_le ⟨e', he', rfl⟩, ?_⟩
  obtain ⟨e', he', h⟩ := Nat.sInf_mem hS
  exact ⟨e', he', h⟩

/-- An exact local contact order is the canonical one. -/
theorem eq_contactOrderAt_of_hasExactLocalContactOrder {center received : R}
    {f : DifferentialPolynomial R d} {k : ℕ}
    (h : HasExactLocalContactOrder center received f k) :
    k = contactOrderAt center received f := by
  obtain ⟨hall, e, he, hek⟩ := h
  apply le_antisymm
  · refine le_csInf ⟨_, e, he, rfl⟩ ?_
    rintro _ ⟨e', he', rfl⟩
    exact hall e' he'
  · exact hek ▸ Nat.sInf_le ⟨e, he, rfl⟩

/-- A nonzero `f` satisfies the order-`m` local constraints at a point exactly when `m` is at most
its contact order there. -/
theorem satisfiesLocalConstraints_iff_le_contactOrderAt [IsDomain R] (m : ℕ) (center received : R)
    {f : DifferentialPolynomial R d} (hf : f ≠ 0) :
    SatisfiesLocalConstraints m center received f ↔ m ≤ contactOrderAt center received f := by
  obtain ⟨hall, e, he, hek⟩ := hasExactLocalContactOrder_contactOrderAt center received hf
  unfold SatisfiesLocalConstraints localConstraintAt
  rw [LinearMap.comp_apply, projectLowContact_eq_zero_iff]
  constructor
  · intro h
    by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp he) (h e (by rw [hek]; omega))
  · intro h e' he'
    by_contra hne
    have := hall e' (MvPolynomial.mem_support_iff.mpr hne)
    omega

end ExactContact

/-! ### Input (c): the bridge to nested polynomial rings -/

section Bridge

variable {F : Type*} [Field F]

/-- `X ↦ C (C X)`, `Y₀ ↦ C X`, `Y₁ ↦ X`: a first-order differential polynomial as an element of
`F[X][Y₀][Y₁]`. -/
noncomputable def toContact : DifferentialPolynomial F 1 →ₐ[F] ContactPoly F :=
  MvPolynomial.aeval fun v : JetVariable 1 => match v with
    | none => (Polynomial.C (Polynomial.C Polynomial.X) : ContactPoly F)
    | some j => if j = 0 then (Polynomial.C Polynomial.X : ContactPoly F) else Polynomial.X

/-- The inverse direction. -/
noncomputable def fromContact : ContactPoly F →+* DifferentialPolynomial F 1 :=
  Polynomial.eval₂RingHom biPolyToDiff (MvPolynomial.X (some 1))

theorem fromContact_toContact (g : DifferentialPolynomial F 1) :
    fromContact (toContact g) = g := by
  have h : (fromContact (F := F)).comp (toContact (F := F)).toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp [toContact, fromContact, biPolyToDiff]
    · rcases v with _ | j
      · simp [toContact, fromContact, biPolyToDiff]
      · fin_cases j <;> simp [toContact, fromContact, biPolyToDiff]
  exact RingHom.congr_fun h g

theorem toContact_fromContact (H : ContactPoly F) : toContact (fromContact H) = H := by
  have h : (toContact (F := F)).toRingHom.comp (fromContact (F := F)) = RingHom.id _ := by
    ext a <;> simp [toContact, fromContact, biPolyToDiff]
  exact RingHom.congr_fun h H

/-- The ring isomorphism `F[X, Y₀, Y₁] ≃ F[X][Y₀][Y₁]`. -/
noncomputable def contactEquiv : DifferentialPolynomial F 1 ≃+* ContactPoly F :=
  RingEquiv.ofRingHom (toContact (F := F)).toRingHom fromContact
    (RingHom.ext toContact_fromContact) (RingHom.ext fromContact_toContact)

@[simp] theorem contactEquiv_apply (g : DifferentialPolynomial F 1) :
    contactEquiv g = toContact g := rfl

/-- Differential specialization is evaluation of the nested form at `(P, P')`. -/
theorem evalContact_toContact (g : DifferentialPolynomial F 1) (P : F[X]) :
    evalContact (toContact g) P = differentialSpecialization g P := by
  have h : ((Polynomial.eval₂RingHom (evalBiHom P) (Polynomial.derivative P)).comp
      (toContact (F := F)).toRingHom) = (differentialSpecializationHom (d := 1) P).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp [toContact, differentialSpecializationHom, evalBiHom]
    · rcases v with _ | j
      · simp [toContact, differentialSpecializationHom, evalBiHom]
      · fin_cases j
        · simp [toContact, differentialSpecializationHom, evalBiHom, Polynomial.hasseDeriv_zero]
        · simp [toContact, differentialSpecializationHom, evalBiHom, Polynomial.hasseDeriv_one]
  have h2 := RingHom.congr_fun h g
  simpa [evalContact, Polynomial.eval_map] using h2

/-- The nested form of a monomial. -/
theorem toContact_monomial (u : JetVariable 1 →₀ ℕ) (c : F) :
    toContact (MvPolynomial.monomial u c : DifferentialPolynomial F 1) =
      Polynomial.monomial (u (some 1))
        (Polynomial.monomial (u (some 0)) (Polynomial.monomial (u none) c)) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fintype.prod_option, Fin.prod_univ_two]
  simp only [map_pow, toContact, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, one_ne_zero, ite_false, ite_true]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- **Coefficient formula.** The coefficient of `X^a Y₀^j Y₁^k` is read off the nested form. -/
theorem coeff_toContact (g : DifferentialPolynomial F 1) (a j k : ℕ) :
    (((toContact g).coeff k).coeff j).coeff a = g.coeff (d1Exp a j k) := by
  induction g using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [toContact_monomial, MvPolynomial.coeff_monomial]
    by_cases h : u = d1Exp a j k
    · subst h
      simp [Polynomial.coeff_monomial]
    · have hnot : ¬ (u (some 1) = k ∧ u (some 0) = j ∧ u none = a) := by
        rintro ⟨h1, h0, hn⟩
        exact h (by rw [← hn, ← h0, ← h1, d1Exp_eta])
      by_cases h1 : u (some 1) = k
      · by_cases h0 : u (some 0) = j
        · have hn : u none ≠ a := fun hn => hnot ⟨h1, h0, hn⟩
          simp [Polynomial.coeff_monomial, h1, h0, hn, h]
        · simp [Polynomial.coeff_monomial, h1, h0, h]
      · simp [Polynomial.coeff_monomial, h1, h]
  | add p q hp hq =>
    simp [hp, hq]

/-- The outer degree of the nested form is the derivative degree. -/
theorem natDegree_toContact (g : DifferentialPolynomial F 1) :
    (toContact g).natDegree = g.degreeOf (some 1) := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext j a
    rw [coeff_toContact, Polynomial.coeff_zero, Polynomial.coeff_zero]
    by_contra hne
    have hle := MvPolynomial.le_degreeOf_of_mem_support (some 1)
      (MvPolynomial.mem_support_iff.mpr hne)
    rw [d1Exp_some_one] at hle
    omega
  · rw [MvPolynomial.degreeOf_le_iff]
    intro u hu
    apply Polynomial.le_natDegree_of_ne_zero
    intro h0
    have hc := coeff_toContact g (u none) (u (some 0)) (u (some 1))
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero, d1Exp_eta] at hc
    exact (MvPolynomial.mem_support_iff.mp hu) hc.symm

/-- The weighted support degree of the nested form is at most the weighted total degree. -/
theorem contactWDeg_toContact_le (w : ℕ) (g : DifferentialPolynomial F 1) :
    contactWDeg w (toContact g) ≤ differentialWeightedDegree w g := by
  unfold contactWDeg
  refine Finset.sup_le fun k hk => ?_
  have hk' : biWeightedDeg ((toContact g).coeff k) w + k * (w - 1) ≤
      differentialWeightedDegree w g := by
    unfold biWeightedDeg
    have hsup : ((toContact g).coeff k).support.sup
        (fun j => (((toContact g).coeff k).coeff j).natDegree + w * j) ≤
        differentialWeightedDegree w g - k * (w - 1) := by
      refine Finset.sup_le fun j hj => ?_
      have hne : ((toContact g).coeff k).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hlead : (((toContact g).coeff k).coeff j).coeff
          (((toContact g).coeff k).coeff j).natDegree ≠ 0 := by
        rw [Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [coeff_toContact] at hlead
      have hw := MvPolynomial.le_weightedTotalDegree (differentialWeight w)
        (MvPolynomial.mem_support_iff.mpr hlead)
      rw [weight_differentialWeight_d1, d1Exp_none, d1Exp_some_zero, d1Exp_some_one] at hw
      unfold differentialWeightedDegree
      have hmul : (w - 1) * k = k * (w - 1) := Nat.mul_comm _ _
      omega
    have hkw : k * (w - 1) ≤ differentialWeightedDegree w g := by
      obtain ⟨j, hj'⟩ := Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hk)
      have hj : ((toContact g).coeff k).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj'
      have hlead : (((toContact g).coeff k).coeff j).coeff
          (((toContact g).coeff k).coeff j).natDegree ≠ 0 := by
        rw [Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hj
      rw [coeff_toContact] at hlead
      have hw := MvPolynomial.le_weightedTotalDegree (differentialWeight w)
        (MvPolynomial.mem_support_iff.mpr hlead)
      rw [weight_differentialWeight_d1, d1Exp_none, d1Exp_some_zero, d1Exp_some_one] at hw
      unfold differentialWeightedDegree
      have hmul : (w - 1) * k = k * (w - 1) := Nat.mul_comm _ _
      omega
    omega
  exact hk'

/-- An equation of derivative degree `d` has weighted degree at least `d (w - 1)`. -/
theorem jetDegree_mul_le_weightedDegree (w : ℕ) {g : DifferentialPolynomial F 1} (hg : g ≠ 0) :
    g.degreeOf (some 1) * (w - 1) ≤ differentialWeightedDegree w g := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup g.support (MvPolynomial.support_nonempty.mpr hg)
    (fun u => u (some 1))
  have hdeg : g.degreeOf (some 1) = u (some 1) := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact hmax
  have hw := MvPolynomial.le_weightedTotalDegree (differentialWeight w) hu
  rw [weight_differentialWeight_d1] at hw
  unfold differentialWeightedDegree
  rw [hdeg]
  have hmul : (w - 1) * u (some 1) = u (some 1) * (w - 1) := Nat.mul_comm _ _
  omega

/-- **The resultant bridge.** An irreducible first-order equation `g` of positive derivative
degree and an equation `Q` not divisible by `g` have boundedly many common polynomial solutions:
at most `(deg_{Y₁} g · W + s · (wdeg g - deg_{Y₁} g · (w - 1))) / w`, where `deg_{Y₁} Q ≤ s` and
`wdeg Q ≤ W` in the weights `(1, w, w - 1)`. -/
theorem card_common_solutions_le {w s W : ℕ} (hw : 1 ≤ w) {g Q : DifferentialPolynomial F 1}
    (hirr : Irreducible g) (hpos : 0 < g.degreeOf (some 1)) (hndvd : ¬ g ∣ Q)
    (hQs : Q.degreeOf (some 1) ≤ s) (hQW : differentialWeightedDegree w Q ≤ W)
    (T : Finset F[X])
    (hT : ∀ P ∈ T, differentialSpecialization g P = 0 ∧ differentialSpecialization Q P = 0) :
    T.card ≤ (g.degreeOf (some 1) * W +
      s * (differentialWeightedDegree w g - g.degreeOf (some 1) * (w - 1))) / w := by
  have hirr' : Irreducible (toContact g) := by
    have := (MulEquiv.irreducible_iff (contactEquiv (F := F)).toMulEquiv).mpr hirr
    simpa using this
  have hndvd' : ¬ toContact g ∣ toContact Q := by
    intro h
    apply hndvd
    have := (map_dvd_iff (contactEquiv (F := F))).mp (by simpa using h)
    exact this
  refine card_common_roots_le_of_resultant_scalar (toContact g) (toContact Q) w
    (differentialWeightedDegree w g) W (g.degreeOf (some 1)) s hw hirr' (natDegree_toContact g)
    hpos ((natDegree_toContact Q).trans_le hQs) (contactWDeg_toContact_le w g)
    ((contactWDeg_toContact_le w Q).trans hQW)
    (jetDegree_mul_le_weightedDegree w hirr.ne_zero) hndvd' T fun P hP => ?_
  rw [evalContact_toContact, evalContact_toContact]
  exact hT P hP

end Bridge

/-! ### The secondary step for one factor -/

section Secondary

variable {F : Type*} [Field F]

open Classical in
/-- **Secondary step.** Let `g` be an irreducible first-order equation of positive derivative
degree at most `s`. If the quotient-contact surplus inequality holds at the exact contact orders
of `g` at the `n` received points, and `D ≤ m t`, then the polynomials of degree at most `w` with
at least `t` agreements that solve `g` number at most
`(deg_{Y₁} g · (D - 1) + s · (wdeg g - deg_{Y₁} g · (w - 1))) / w`. -/
theorem group_card_le_of_secondary_surplus {n w D s m t : ℕ} (hw : 2 ≤ w)
    (domain : Fin n ↪ F) (received : Fin n → F)
    {g : DifferentialPolynomial F 1} (hirr : Irreducible g) (hpos : 0 < g.degreeOf (some 1))
    (hgs : g.degreeOf (some 1) ≤ s)
    (hsurplus :
      (∑ i : Fin n, (exactRankD1 m s w D -
        exactRankD1 (m - contactOrderAt (domain i) (received i) g) (s - g.degreeOf (some 1)) w
          (D - differentialWeightedDegree w g))) +
      exactDimD1 w (D - differentialWeightedDegree w g) (s - g.degreeOf (some 1)) <
      exactDimD1 w D s)
    (hD : D ≤ m * t)
    (S : Finset F[X])
    (hS : ∀ P ∈ S, P.natDegree ≤ w ∧ t ≤ (agreeSet domain received P).card ∧
      differentialSpecialization g P = 0) :
    S.card ≤ (g.degreeOf (some 1) * (D - 1) +
      s * (differentialWeightedDegree w g - g.degreeOf (some 1) * (w - 1))) / w := by
  obtain ⟨Q, hQ, hndvd, -, hvan⟩ := exists_quotient_contact_interpolant (ι := Fin n) hw
    (fun i => domain i) received domain.injective g hirr.ne_zero hgs
    (fun i => contactOrderAt (domain i) (received i) g)
    (fun i => hasExactLocalContactOrder_contactOrderAt (domain i) (received i) hirr.ne_zero)
    hsurplus
  have hQs : Q.degreeOf (some 1) ≤ s := degreeOf_some_one_le hw hQ
  have hQW : differentialWeightedDegree w Q ≤ D - 1 := by
    unfold differentialWeightedDegree MvPolynomial.weightedTotalDegree
    refine Finset.sup_le fun u hu => ?_
    have := ((mem_primeFirstOrderSpace_iff hw).mp hQ u hu).2
    omega
  refine card_common_solutions_le (by omega) hirr hpos hndvd hQs hQW S fun P hP => ?_
  obtain ⟨hdeg, hagree, hsol⟩ := hS P hP
  refine ⟨hsol, hvan P (agreeSet domain received P) hdeg hsol
    (fun i hi => (Finset.mem_filter.mp hi).2) ?_⟩
  exact hD.trans (Nat.mul_le_mul_left m hagree)

end Secondary

end ArkLib.ProximityGap.Frontier.HalfListSecondaryStep

#print axioms ArkLib.ProximityGap.Frontier.HalfListSecondaryStep.unscaledLocalSubstitution_injective
#print axioms
  ArkLib.ProximityGap.Frontier.HalfListSecondaryStep.hasExactLocalContactOrder_contactOrderAt
#print axioms
  ArkLib.ProximityGap.Frontier.HalfListSecondaryStep.satisfiesLocalConstraints_iff_le_contactOrderAt
#print axioms ArkLib.ProximityGap.Frontier.HalfListSecondaryStep.card_common_solutions_le
#print axioms ArkLib.ProximityGap.Frontier.HalfListSecondaryStep.group_card_le_of_secondary_surplus
