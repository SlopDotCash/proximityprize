/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CompressedListCertificate
import ArkLib.Research.ProximityGap.Frontier.StratifiedPolarIncidence
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedTests
import ArkLib.Research.ProximityGap.Frontier.WeightedPinnedCount
import ArkLib.Research.ProximityGap.Frontier.PinnedResultantList
import ArkLib.Research.ProximityGap.Frontier.PinnedJetCuts
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertSound
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertAssembly
import ArkLib.Research.ProximityGap.Frontier.ExtendedTaylorList
import ArkLib.Research.ProximityGap.Frontier.FrobeniusListAlg

/-!
# Frobenius jet compression list bound via factorization

Connects `TiltedHilbertAssembly.exists_tilted_interpolant_of_EM` through
`CompressedListCertificate.common_equation` to the factor-by-factor incidence bounds:
1. High-multiplicity order-3 irreducible factors (`G^l ∣ Q`):
   `ExtendedTaylorList.extended_regular_card_le`.
2. Low-multiplicity order-3 irreducible factors (`¬ G^l ∣ Q`):
   Leibniz derivative `∂^r Q / ∂Y_3^r` + `StratifiedPolarIncidence.proper_pair_card_le`
   with `WeightedPinnedTaylor.local_tests`.
3. Singular locus of the squarefree order-3 part `R = R_hi * R_lo`:
   derivative stratification + `proper_pair_card_le` with `local_tests`.
4. Order-`≤ 2` part (`R_ord2` times `leadingCoeff_{Y_3}(R)`):
   regular/singular stratification in `Fin 3` and `Fin 2` with `PinnedJetCuts`.

Over prime fields `ZMod p` with `fits` verified, `Lambda_interleaved_le_ratFunc` lifts the
bound unconditionally to arbitrary interleaving width.
-/

set_option autoImplicit false

namespace ProximityGap.FrobeniusListFactor

open Finset MvPolynomial PolynomialDifferential
open ProximityGap.TiltedHilbertEM ProximityGap.TiltedHilbertSound
open ProximityGap.TiltedHilbertAssembly
open ProximityGap.CompressedListCertificate
open ProximityGap.StratifiedPolarIncidence
open ProximityGap.WeightedPinnedTaylor
open ProximityGap.ShiftedPowerLift
open ProximityGap.MixedJetDescent
open ProximityGap.ExtendedTaylorList
open ProximityGap.FrobeniusListAlg
open scoped Classical
open ReedSolomon ReedSolomon.HiddenDerivative
open scoped Polynomial

noncomputable section

private lemma exists_mem_support_degreeOf_eq {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ≠ 0) (i : σ) :
    ∃ e ∈ f.support, e i = degreeOf i f := by
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hf) (fun m => m i)
  exact ⟨e, he, by rw [degreeOf_eq_sup, hsup]⟩

private lemma degreeOf_le_of_mem_support {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ) {f : MvPolynomial σ R} {e : σ →₀ ℕ} (he : e ∈ f.support) :
    e i ≤ degreeOf i f := by
  rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun m => m i) he

private lemma degreeOf_le_of_dvd {K σ : Type*} [CommRing K] [IsDomain K] [DecidableEq σ]
    (i : σ) {f g : MvPolynomial σ K} (hfg : f ∣ g) (hg : g ≠ 0) :
    degreeOf i f ≤ degreeOf i g := by
  obtain ⟨u, hu⟩ := hfg
  have hf : f ≠ 0 := fun h0 => hg (by rw [hu, h0, zero_mul])
  have hu0 : u ≠ 0 := fun h0 => hg (by rw [hu, h0, mul_zero])
  rw [hu, degreeOf_mul_eq_of_ne_zero i hf hu0]; omega

private lemma eq_of_jet_eq_regular {E : Type*} [Field E] {r : ℕ}
    (ξ : E) (Q : DifferentialPolynomial E r) (k : ℕ)
    (hbin : ∀ i : ℕ, r < i → i < k → (i.choose r : E) ≠ 0)
    {P P' : Polynomial E} (hP : P.degree < k) (hP' : P'.degree < k)
    (hsol : differentialSpecialization Q P = 0)
    (hsol' : differentialSpecialization Q P' = 0)
    (hsep : jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ P) ≠ 0)
    (hjet : polynomialJet (d := r) ξ P = polynomialJet (d := r) ξ P') : P = P' := by
  have hk_le : ∀ S : Polynomial E, S.degree < k → S.degree ≤ (k - 1 : ℕ) := fun S hS => by
    by_cases h0 : S = 0
    · simp [h0]
    · have := Polynomial.degree_eq_natDegree h0
      rw [this] at hS
      have hlt : S.natDegree < k := WithBot.coe_lt_coe.mp hS
      rw [this]; exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt hlt)
  exact eq_of_polynomialJet_eq_of_isLeftRegular Q ξ (hk_le P hP) (hk_le P' hP')
    (hsol.trans hsol'.symm) hjet fun j hj hjk => by
      have hne : (((j + r).choose r : E) *
          jetEvaluation (separant Q (Fin.last r)) ξ (polynomialJet ξ P)) ≠ 0 :=
        mul_ne_zero (hbin (j + r) (by omega) (by omega)) hsep
      exact fun x y hxy => mul_left_cancel₀ hne hxy

private lemma jetDegree_prod_le {F ι : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    (s : Finset ι) (f : ι → DifferentialPolynomial F d) :
    jetDegree (∏ a ∈ s, f a) i ≤ ∑ a ∈ s, jetDegree (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jetDegree]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    by_cases hf : f a = 0
    · simp [hf, jetDegree]
    · by_cases hp : (∏ b ∈ s, f b) = 0
      · simp [hp, jetDegree]
      · exact (degreeOf_mul_eq_of_ne_zero (some i) hf hp).le.trans (Nat.add_le_add_left ih _)

private lemma weightedTotalDegree_pow {R σ : Type*} [CommRing R] [NoZeroDivisors R]
    (w : σ → ℕ) (p : MvPolynomial σ R) (l : ℕ) (hp : p ≠ 0) :
    (p ^ l).weightedTotalDegree w = l * p.weightedTotalDegree w := by
  induction l with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le; intro i hi
    rw [mem_support_iff] at hi
    by_cases h : i = 0
    · subst h; simp
    · exfalso; apply hi; rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm h)]
  | succ l ih =>
    rw [pow_succ', weightedTotalDegree_mul w p (p ^ l) hp (pow_ne_zero l hp), ih]
    ring

private lemma weightedTotalDegree_prod_le {R σ ι : Type*} [CommSemiring R]
    (w : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).weightedTotalDegree w ≤ ∑ i ∈ s, (f i).weightedTotalDegree w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    apply Finset.sup_le; intro i hi
    rw [mem_support_iff] at hi
    by_cases h : i = 0
    · subst h; simp
    · exfalso; apply hi; rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm h)]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (weightedTotalDegree_mul_le w (f a) (∏ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_initialJetEquation_le {F : Type*} [Field F] {d : ℕ}
    (ξ : F) (Q : DifferentialPolynomial F d) :
    (initialJetEquation ξ Q).totalDegree ≤ jetTotalDegree Q := by
  have h1 := WeightedPinnedTaylor.initial ξ Q 1 0
  have hw1 : (WeightedPinnedTaylor.weight 1 0 : Fin (d + 1) → ℕ) = fun _ => 1 := by
    funext i; simp [WeightedPinnedTaylor.weight]
  have hw2 : (jetWeight 1 0 : JetVariable d → ℕ) = jetDegreeWeight := by
    funext v; cases v <;> simp [jetWeight, jetDegreeWeight, indexWeight]
  rw [hw1, hw2] at h1
  refine (Finset.sup_le fun e he => ?_).trans h1
  have : e.sum (fun _ k => k) = Finsupp.weight (fun _ : Fin (d + 1) => 1) e := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [this]
  exact Finset.le_sup (f := Finsupp.weight (fun _ : Fin (d + 1) => 1)) he

private lemma diffSpec_mul {F : Type*} [Field F] {d : ℕ}
    (a b : DifferentialPolynomial F d) (P : Polynomial F) :
    differentialSpecialization (a * b) P =
      differentialSpecialization a P * differentialSpecialization b P :=
  map_mul (differentialSpecializationHom P) a b

private lemma diffSpec_add {F : Type*} [Field F] {d : ℕ}
    (a b : DifferentialPolynomial F d) (P : Polynomial F) :
    differentialSpecialization (a + b) P =
      differentialSpecialization a P + differentialSpecialization b P :=
  map_add (differentialSpecializationHom P) a b

private lemma diffSpec_one {F : Type*} [Field F] {d : ℕ} (P : Polynomial F) :
    differentialSpecialization (1 : DifferentialPolynomial F d) P = 1 :=
  map_one (differentialSpecializationHom P)

private lemma diffSpec_C {F : Type*} [Field F] {d : ℕ} (c : F) (P : Polynomial F) :
    differentialSpecialization (C c : DifferentialPolynomial F d) P = Polynomial.C c :=
  aeval_C _ _

private lemma diffSpec_map {F E : Type*} [Field F] [Field E] {d : ℕ}
    (φ : F →+* E) (Q : DifferentialPolynomial F d) (P : Polynomial F) :
    differentialSpecialization (MvPolynomial.map φ Q) (P.map φ) =
      (differentialSpecialization Q P).map φ :=
  (map_differentialSpecialization φ Q P).symm

/-- Map `DifferentialPolynomial F d →+* MvPolynomial (Fin (d + 1)) (Polynomial F)`. -/
def toPolyMvGen {F : Type*} [Field F] {d : ℕ} :
    DifferentialPolynomial F d →+* MvPolynomial (Fin (d + 1)) (Polynomial F) :=
  eval₂Hom (C.comp Polynomial.C) fun v => match v with
    | none => C Polynomial.X
    | some i => X i

lemma fromPolyMv_toPolyMvGen {F : Type*} [Field F] {d : ℕ} (Q : DifferentialPolynomial F d) :
    fromPolyMv (toPolyMvGen Q) = Q := by
  change (fromPolyMv.comp toPolyMvGen) Q = Q
  suffices h : fromPolyMv.comp toPolyMvGen = RingHom.id _ by
    simpa [RingHom.comp_apply] using congrArg (fun φ => φ Q) h
  apply MvPolynomial.ringHom_ext
  · intro a; simp [fromPolyMv, toPolyMvGen]
  · rintro (_ | i) <;> simp [fromPolyMv, toPolyMvGen]

lemma coprime_toPolyMvGen_imp {F : Type*} [Field F] {d : ℕ}
    (f g : DifferentialPolynomial F d)
    (hcop : ∀ q : DifferentialPolynomial F d, q ∣ f → q ∣ g → IsUnit q) :
    ∀ q : MvPolynomial (Fin (d + 1)) (RatFunc F),
      q ∣ MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) (toPolyMvGen f) →
      q ∣ MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F)) (toPolyMvGen g) → IsUnit q := by
  classical
  let θ := algebraMap (Polynomial F) (RatFunc F)
  let R := MvPolynomial (Fin (d + 1)) (Polynomial F)
  have hθ_inj : Function.Injective θ := IsFractionRing.injective (Polynomial F) (RatFunc F)
  let e : DifferentialPolynomial F d ≃+* R :=
    { toFun := toPolyMvGen, invFun := fromPolyMv
      left_inv := fromPolyMv_toPolyMvGen
      right_inv := fun p => by
        change (toPolyMvGen.comp fromPolyMv) p = p
        suffices h : toPolyMvGen.comp fromPolyMv = RingHom.id _ by
          simpa [RingHom.comp_apply] using congrArg (fun φ => φ p) h
        apply MvPolynomial.ringHom_ext
        · intro q; induction q using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial]
            simp [fromPolyMv, toPolyMvGen, map_mul, map_pow]
        · intro i; simp [fromPolyMv, toPolyMvGen]
      map_mul' := map_mul _, map_add' := map_add _ }
  intro q hqf hqg
  by_cases hq0 : q = 0
  · exfalso; subst hq0
    have hf0 : e f = 0 := MvPolynomial.map_injective θ hθ_inj
      ((zero_dvd_iff.mp hqf).trans (map_zero _).symm)
    have hg0 : e g = 0 := MvPolynomial.map_injective θ hθ_inj
      ((zero_dvd_iff.mp hqg).trans (map_zero _).symm)
    exact not_isUnit_zero (hcop 0 (by rw [e.injective (hf0.trans (map_zero _).symm)])
      (by rw [e.injective (hg0.trans (map_zero _).symm)]))
  by_contra hnu
  obtain ⟨r, hr_irr, hr_q⟩ := exists_irred_dvd hnu hq0
  obtain ⟨rP, hrP_ne, _, dr, hdr_ne, hmapr⟩ := clear_ratFunc_denom r hr_irr.ne_zero
  let rD : DifferentialPolynomial F d := e.symm rP
  have hnon_unit_fac : ∃ s : DifferentialPolynomial F d, Irreducible s ∧ s ∣ rD ∧
      ¬ IsUnit (MvPolynomial.map θ (e s)) := by
    by_contra hall; push Not at hall
    have hprod_u : IsUnit (MvPolynomial.map θ (e rD)) := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (show rD ≠ 0 from fun h0 =>
        hrP_ne (by rw [← e.apply_symm_apply rP]; exact (congrArg e h0).trans (map_zero e)))
      rw [← hu, map_mul, map_mul]
      refine IsUnit.mul ?_ ((u.isUnit.map e.toRingHom).map (MvPolynomial.map θ))
      have hgo : ∀ m : Multiset (DifferentialPolynomial F d),
          (∀ s ∈ m, Irreducible s ∧ s ∣ rD) → IsUnit (MvPolynomial.map θ (e m.prod)) := by
        intro m; induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a t iht =>
          intro hm; rw [Multiset.prod_cons, map_mul, map_mul]
          exact IsUnit.mul (hall a (hm a (Multiset.mem_cons_self _ _)).1
            (hm a (Multiset.mem_cons_self _ _)).2)
            (iht fun s hs => hm s (Multiset.mem_cons_of_mem hs))
      exact hgo _ fun s hs => ⟨UniqueFactorizationMonoid.irreducible_of_factor s hs,
        UniqueFactorizationMonoid.dvd_of_mem_factors hs⟩
    rw [e.apply_symm_apply, hmapr] at hprod_u
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hprod_u
    exact hr_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨C (θ dr) * v, by
      rw [show r * (C (θ dr) * v) = C (θ dr) * r * v by ring, hv]⟩)
  obtain ⟨s, hs_irr, hs_rD, hs_nu⟩ := hnon_unit_fac
  have hsr : MvPolynomial.map θ (e s) ∣ r := by
    have h1 : MvPolynomial.map θ (e s) ∣ MvPolynomial.map θ rP := by
      obtain ⟨t, ht⟩ := hs_rD
      exact ⟨MvPolynomial.map θ (e t), by rw [← map_mul, ← map_mul, ← ht, e.apply_symm_apply]⟩
    rw [hmapr] at h1
    have hdθ : θ dr ≠ 0 := fun h0 => hdr_ne (hθ_inj (h0.trans (map_zero θ).symm))
    obtain ⟨u, hu⟩ := h1
    exact ⟨C (θ dr)⁻¹ * u, by
      calc r = C (θ dr)⁻¹ * (C (θ dr) * r) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdθ, map_one, one_mul]
        _ = MvPolynomial.map θ (e s) * (C (θ dr)⁻¹ * u) := by rw [hu]; ring⟩
  have hs_dvd : ∀ p : DifferentialPolynomial F d,
      MvPolynomial.map θ (e s) ∣ MvPolynomial.map θ (e p) → s ∣ p := by
    intro p ⟨w, hw⟩
    by_cases hw0 : w = 0
    · rw [hw0, mul_zero] at hw
      have : p = 0 := e.injective (MvPolynomial.map_injective θ hθ_inj
        (hw.trans (map_zero _).symm))
      rw [this]; exact dvd_zero s
    obtain ⟨wP, _, _, dw, hdw_ne, hmapw⟩ := clear_ratFunc_denom w hw0
    have heq : (e.symm (C dw)) * p = s * e.symm wP := by
      apply e.injective; apply MvPolynomial.map_injective θ hθ_inj
      simp only [map_mul, e.apply_symm_apply, map_C]
      rw [hmapw, ← mul_assoc, mul_comm (MvPolynomial.map θ (e s)), mul_assoc, ← hw]
    rcases hs_irr.prime.dvd_or_dvd ⟨e.symm wP, heq⟩ with hsc | hsp
    · exfalso; apply hs_nu
      have hd_unit : IsUnit (MvPolynomial.map θ (e (e.symm (C dw)))) := by
        rw [e.apply_symm_apply, map_C]
        exact (isUnit_iff_ne_zero.mpr fun h0 => hdw_ne (hθ_inj (h0.trans (map_zero θ).symm))).map C
      exact isUnit_of_dvd_unit (map_dvd (MvPolynomial.map θ) (map_dvd e hsc)) hd_unit
    · exact hsp
  exact hs_irr.not_isUnit (hcop s (hs_dvd f (hsr.trans (hr_q.trans hqf)))
    (hs_dvd g (hsr.trans (hr_q.trans hqg))))

lemma initialJetEquation_eq_map_evξ_gen {F E : Type*} [Field F] [Field E] {d : ℕ}
    (φ : F →+* E) (ξ : E) (Q : DifferentialPolynomial F d) :
    initialJetEquation ξ (MvPolynomial.map φ Q) =
      MvPolynomial.map (Polynomial.eval₂RingHom φ ξ) (toPolyMvGen Q) := by
  let evξ := Polynomial.eval₂RingHom φ ξ
  let lhs : DifferentialPolynomial F d →+* MvPolynomial (Fin (d + 1)) E :=
    ((MvPolynomial.aeval (fun i : Option (Fin (d + 1)) =>
        i.elim (C ξ) X)).toRingHom).comp (MvPolynomial.map φ)
  let rhs : DifferentialPolynomial F d →+* MvPolynomial (Fin (d + 1)) E :=
    (MvPolynomial.map evξ).comp toPolyMvGen
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_C, aeval_C, MvPolynomial.algebraMap_eq,
        toPolyMvGen, evξ, eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · rintro (_ | i)
      · simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_X, aeval_X, Option.elim_none,
          toPolyMvGen, evξ, eval₂Hom_X', map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      · simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_X, aeval_X, Option.elim_some,
          toPolyMvGen, evξ, eval₂Hom_X']
  exact congrArg (fun f => f Q) hhom

lemma dropTop_ne_zero {F : Type*} [Field F] {d : ℕ} {Q : DifferentialPolynomial F (d + 1)}
    (hQ : Q ≠ 0) (hd : jetDegree Q (Fin.last (d + 1)) = 0) : dropTop Q ≠ 0 := by
  classical
  let incl : DifferentialPolynomial F d →+* DifferentialPolynomial F (d + 1) :=
    eval₂Hom C fun v => match v with
      | none => X none
      | some i => X (some i.castSucc)
  have hret : incl (dropTop Q) = Q := by
    have hlhs : incl (dropTop Q) = ∑ e ∈ Q.support, incl (dropTop (monomial e (Q.coeff e))) := by
      conv_lhs => rw [Q.as_sum]
      rw [map_sum dropTop, map_sum incl]
    rw [hlhs]
    conv_rhs => rw [Q.as_sum]
    refine sum_congr rfl fun e he => ?_
    have hlast : e (some (Fin.last (d + 1))) = 0 := by
      simpa [jetDegree] using degreeOf_le_iff.mp hd.le e he
    rw [monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd]
    congr 1
    · simp only [dropTop, eval₂Hom_C, incl]
    · refine prod_congr rfl fun v hv => ?_
      cases v with
      | none => simp only [dropTop, map_pow, eval₂Hom_X', incl]
      | some i =>
        by_cases hi : i.val < d + 1
        · simp only [dropTop, map_pow, eval₂Hom_X', dite_eq_left hi, incl, Fin.castSucc_mk]
        · have heq : i = Fin.last (d + 1) :=
            Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
          subst heq; simp [hlast] at hv
  intro h0; exact hQ (hret.symm.trans (by rw [h0, map_zero]))

lemma jetTotalDegree_dropTop_le {F : Type*} [Field F] {d : ℕ}
    (Q : DifferentialPolynomial F (d + 1)) :
    jetTotalDegree (dropTop Q) ≤ jetTotalDegree Q := by
  classical
  have hdrop : dropTop Q = ∑ e ∈ Q.support, dropTop (monomial e (Q.coeff e)) := by
    conv_lhs => rw [Q.as_sum]; exact map_sum dropTop _ _
  rw [hdrop]
  apply Finset.sup_le; intro u hu
  obtain ⟨e, he, hu'⟩ := mem_biUnion.mp (support_sum hu)
  rw [monomial_eq, map_mul, map_finsuppProd] at hu'
  by_cases h0 : e (some (Fin.last (d + 1))) = 0
  · let e' : JetVariable d →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun (v : JetVariable d) => match v with
      | none => e none
      | some i => e (some i.castSucc)
    have hterm : e.prod (fun v k => dropTop (X v ^ k : DifferentialPolynomial F (d + 1))) =
        monomial e' (1 : F) := by
      have h1 : e.prod (fun v k => dropTop (X v ^ k : DifferentialPolynomial F (d + 1))) =
          dropTop (X none ^ e none : DifferentialPolynomial F (d + 1)) *
            ∏ i : Fin (d + 2),
              dropTop (X (some i) ^ e (some i) : DifferentialPolynomial F (d + 1)) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => by rw [pow_zero, map_one]),
          Fintype.prod_option]
      rw [h1, Fin.prod_univ_castSucc, monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun (_ : JetVariable d) => pow_zero _), Fintype.prod_option]
      simp only [h0, pow_zero, map_one, mul_one, dropTop, map_pow, eval₂Hom_X']
      have hprod : (∏ i : Fin (d + 1),
          (if h : i.castSucc.val < d + 1 then
            (X (some ⟨i.castSucc.val, h⟩) : DifferentialPolynomial F d) else 0) ^
            e (some i.castSucc)) =
          ∏ i : Fin (d + 1), (X (some i) : DifferentialPolynomial F d) ^ e' (some i) :=
        prod_congr rfl fun i _ => by
          have hlt : i.castSucc.val < d + 1 := i.isLt
          have hfi : (⟨i.castSucc.val, hlt⟩ : Fin (d + 1)) = i := Fin.ext rfl
          have he' : e' (some i) = e (some i.castSucc) := rfl
          simp only [dite_eq_left hlt, hfi, he']
      exact congrArg ((X none : DifferentialPolynomial F d) ^ e none * ·) hprod
    rw [hterm, show dropTop (C (Q.coeff e)) = C (Q.coeff e) from eval₂Hom_C _ _ _] at hu'
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := mem_add.mp (support_mul _ _ hu')
    rw [mem_singleton.mp (support_C_subset hm1), zero_add,
      mem_singleton.mp (support_monomial_subset hm2)]
    calc Finsupp.weight jetDegreeWeight e' ≤ Finsupp.weight jetDegreeWeight e := by
          change (e'.sum fun i c => c * jetDegreeWeight i) ≤
            (e.sum fun i c => c * jetDegreeWeight i)
          have h1 : (e'.sum fun i c => c * jetDegreeWeight i) =
              ∑ i : JetVariable d, e' i * jetDegreeWeight i :=
            Finsupp.sum_fintype e' (fun i c => c * jetDegreeWeight i) (fun _ => Nat.zero_mul _)
          have h2 : (e.sum fun i c => c * jetDegreeWeight i) =
              ∑ i : JetVariable (d + 1), e i * jetDegreeWeight i :=
            Finsupp.sum_fintype e (fun i c => c * jetDegreeWeight i) (fun _ => Nat.zero_mul _)
          rw [h1, h2, Fintype.sum_option, Fintype.sum_option,
            Fin.sum_univ_castSucc (n := d + 1)
              (f := fun i : Fin (d + 2) => e (some i) * jetDegreeWeight (some i)), h0]
          simp only [jetDegreeWeight, Nat.mul_zero, zero_add, add_zero, mul_one]
          exact le_of_eq (sum_congr rfl fun i _ => rfl)
      _ ≤ jetTotalDegree Q := Finset.le_sup (f := Finsupp.weight jetDegreeWeight) he
  · have hterm : e.prod (fun v k => dropTop (X v ^ k : DifferentialPolynomial F (d + 1))) = 0 := by
      rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option, Fin.prod_univ_castSucc]
      have hn : ¬ (Fin.last (d + 1)).val < d + 1 := by simp [Fin.last]
      simp only [dropTop, map_pow, eval₂Hom_X', dite_eq_right hn, zero_pow h0, mul_zero]
    rw [hterm, mul_zero, support_zero] at hu'; simp at hu'

/-- Total `jetWeight` of a product of distinct irreducible factors dividing `H`. -/
lemma sum_jetWeight_factors_le {F : Type*} [Field F] {d u b : ℕ}
    {H : DifferentialPolynomial F d} (hH : H ≠ 0) (T : Finset (DifferentialPolynomial F d))
    (hT_dvd : (∏ g ∈ T, g) ∣ H) :
    ∑ g ∈ T, g.weightedTotalDegree (jetWeight u b) ≤ H.weightedTotalDegree (jetWeight u b) :=
  sum_weightedTotalDegree_le_of_prod_dvd (jetWeight u b) T id hH hT_dvd

/-- Order-3 squarefree singular-locus bound using `StratifiedPolarIncidence.proper_pair_card_le`
and `WeightedPinnedTaylor.local_tests` over `E = AlgebraicClosure (RatFunc F)`. -/
lemma order3_proper_pair_bound {F : Type*} [Field F] {n k A u b ν W Jf Jg : ℕ}
    (hk : 5 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n) (hu : 0 < u) (hub : u ≤ b)
    (_hw_le : u + 3 * b ≤ Jf) (hM_le_k : multiplicity 3 u b ≤ k)
    (hchar_w : ∀ i : Fin 4, ((u + b * i.val : ℕ) : F) ≠ 0)
    (hbin : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : F) ≠ 0)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (f g : DifferentialPolynomial F 3)
    (hf_ne : f ≠ 0) (_hg_ne : g ≠ 0)
    (_hf_wt : f.weightedTotalDegree (jetWeight u b) ≤ Jf)
    (_hg_wt : g.weightedTotalDegree (jetWeight u b) ≤ Jg)
    (hcop : ∀ q : DifferentialPolynomial F 3, q ∣ f → q ∣ g → IsUnit q)
    {t : ℕ} (sel : Fin t → DifferentialPolynomial F 3)
    (_hsel_wt : ∀ i, (sel i).weightedTotalDegree (jetWeight u b) ≤ Jf)
    (stratQ : Fin t → DifferentialPolynomial F 3)
    (hstrat_sep : ∀ i, separant (stratQ i) (Fin.last 3) = sel i)
    (hstrat_deg : ∀ i, jetTotalDegree (stratQ i) ≤ ν)
    (hstrat_idx : ∀ i, (stratQ i).weightedTotalDegree (indexWeight 4) ≤ W)
    (_hstrat_wt : ∀ i, (stratQ i).weightedTotalDegree (jetWeight u b) ≤ Jf)
    (hstrat_eq : ∀ i P,
      differentialSpecialization f P = 0 → differentialSpecialization g P = 0 →
      (∀ j < i, differentialSpecialization (sel j) P = 0) →
      differentialSpecialization (stratQ i) P = 0)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P.degree < k ∧
      differentialSpecialization f P = 0 ∧
      differentialSpecialization g P = 0 ∧
      (∃ i : Fin t, differentialSpecialization (sel i) P ≠ 0) ∧
      A ≤ (univ.filter fun j => P.eval (dom j) = y j).card)
    {Ecost : ℕ} (hEcost : ∀ i, (sel i).weightedTotalDegree (jetWeight u b) ≤ Ecost)
    {B : ℚ} (hB : (rate n A k (max u (b + 2 * (u * ν + b * W - (u + 3 * b)))) : ℚ) ≤
      B * ((n : ℚ) / A)) :
    (multiplicity 3 u b : ℚ) * (S.card : ℚ) ≤
      ((f.weightedTotalDegree (jetWeight u b) : ℕ) : ℚ) *
      ((g.weightedTotalDegree (jetWeight u b) : ℕ) : ℚ) *
      StratifiedPolarIncidence.price (B * ((n : ℚ) / A)) Ecost 2 := by
  classical
  -- Move to `E := AlgebraicClosure (RatFunc F)` with transcendental center `ξ := X`!
  let K := RatFunc F
  let E := AlgebraicClosure K
  let φ : F →+* E := (algebraMap K E).comp (algebraMap F K)
  let ξ : E := algebraMap K E (algebraMap (Polynomial F) K Polynomial.X)
  let domE : Fin n ↪ E := dom.trans ⟨φ, φ.injective⟩
  let yE : Fin n → E := fun j => φ (y j)
  have hoff : ∀ j : Fin n, domE j ≠ ξ := by
    intro j heq
    have hK : algebraMap F K (dom j) = algebraMap (Polynomial F) K Polynomial.X :=
      (algebraMap K E).injective heq
    have hP : Polynomial.C (dom j) = Polynomial.X :=
      IsFractionRing.injective (Polynomial F) K hK
    have := congrArg Polynomial.natDegree hP
    simp at this
  -- Lift `f, g, sel` via `φ` (preserving coprimality via `coprime_pair_map`!).
  -- View `DifferentialPolynomial F 3 = MvPolynomial (Option (Fin 4)) F` as
  -- `MvPolynomial (Fin 4) (Polynomial F)` and evaluate `X ↦ ξ`.
  let evξ : Polynomial F →+* E := Polynomial.eval₂RingHom φ ξ
  have hevξ_inj : Function.Injective evξ := by
    intro p q hpq
    have h1 : algebraMap K E (algebraMap (Polynomial F) K p) =
        algebraMap K E (algebraMap (Polynomial F) K q) := by
      have : ∀ r : Polynomial F, evξ r = algebraMap K E (algebraMap (Polynomial F) K r) := by
        intro r
        induction r using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [evξ, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X, ξ, φ, RingHom.comp_apply]
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (Polynomial F) K c]

      rw [← this p, ← this q, hpq]
    exact IsFractionRing.injective (Polynomial F) K ((algebraMap K E).injective h1)
  have hchar_E : ∀ i : Fin 4, ((weight u b i : ℕ) : E) ≠ 0 := fun i h0 =>
    hchar_w i (φ.injective (by simpa [weight] using h0))
  have hbin_E : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : E) ≠ 0 := fun i h1 h2 h0 =>
    hbin i h1 h2 (φ.injective (by simpa using h0))
  -- Lift `S` to `T ⊆ Polynomial E`, map to `J`, then lift by `powerMap w γ`.
  let w : Fin 4 → ℕ := weight u b
  have hw_pos : ∀ i : Fin 4, 0 < w i := fun i => Nat.add_pos_left hu _
  let T := S.image (Polynomial.map φ)
  have hT_card : T.card = S.card :=
    card_image_of_injective S (Polynomial.map_injective φ φ.injective)
  let fE : DifferentialPolynomial E 3 := MvPolynomial.map φ f
  let gE : DifferentialPolynomial E 3 := MvPolynomial.map φ g
  let selE : Fin t → DifferentialPolynomial E 3 := fun i => MvPolynomial.map φ (sel i)
  let stratQE : Fin t → DifferentialPolynomial E 3 := fun i => MvPolynomial.map φ (stratQ i)
  -- `J := T.image (polynomialJet ξ)` is injective on `T`!
  have hJ_card : (T.image (polynomialJet (d := 3) ξ)).card = T.card := by
    refine card_image_of_injOn fun P1 hP1 P2 hP2 heq => ?_
    obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hP1
    obtain ⟨p2, hp2, rfl⟩ := mem_image.mp hP2
    -- Choose first `i : Fin t` where `sel i` does not vanish on `p1`.
    obtain ⟨i0, hi0⟩ := (hS p1 hp1).2.2.2.1
    let cands : Finset (Fin t) := univ.filter fun i => differentialSpecialization (sel i) p1 ≠ 0
    have hc_ne : cands.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ _, hi0⟩⟩
    let i := cands.min' hc_ne
    have hi_p1 : differentialSpecialization (sel i) p1 ≠ 0 :=
      (mem_filter.mp (min'_mem cands hc_ne)).2
    have hbef_p1 : ∀ j < i, differentialSpecialization (sel j) p1 = 0 := fun j hj => by
      by_contra hne; exact (not_le_of_gt hj) (min'_le cands j (mem_filter.mpr ⟨mem_univ _, hne⟩))
    have hsep_p1 : jetEvaluation (separant (stratQE i) (Fin.last 3)) ξ
        (polynomialJet ξ (p1.map φ)) ≠ 0 := by
      have h1 : jetEvaluation (selE i) ξ (polynomialJet ξ (p1.map φ)) =
          evξ (differentialSpecialization (sel i) p1) := by
        rw [← eval_differentialSpecialization]
        have hmap : differentialSpecialization (selE i) (p1.map φ) =
            (differentialSpecialization (sel i) p1).map φ := by
          rw [← map_differentialSpecialization]
        rw [hmap]
        induction (differentialSpecialization (sel i) p1) using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
      rw [show separant (stratQE i) (Fin.last 3) = selE i by
        simp [stratQE, selE, ← hstrat_sep i, separant, MvPolynomial.pderiv_map]]
      rw [h1]
      exact fun h0 => hi_p1 (hevξ_inj (h0.trans (map_zero evξ).symm))
    have hsol1 : differentialSpecialization (stratQE i) (p1.map φ) = 0 := by
      rw [← map_differentialSpecialization]; simp [ hstrat_eq i p1 (hS p1 hp1).2.1
        (hS p1 hp1).2.2.1 hbef_p1]
    have hbef_p2 : ∀ j < i, differentialSpecialization (sel j) p2 = 0 := fun j hj => by
      have h1 : jetEvaluation (selE j) ξ (polynomialJet ξ (p1.map φ)) = 0 := by
        rw [← eval_differentialSpecialization]
        rw [← map_differentialSpecialization, hbef_p1 j hj,
          Polynomial.map_zero, Polynomial.eval_zero]
      rw [heq, ← eval_differentialSpecialization] at h1
      have hmap : differentialSpecialization (selE j) (p2.map φ) =
          (differentialSpecialization (sel j) p2).map φ := by
        rw [← map_differentialSpecialization]
      rw [hmap] at h1
      have h2 : evξ (differentialSpecialization (sel j) p2) = 0 := by
        rw [← h1]
        induction (differentialSpecialization (sel j) p2) using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
      exact hevξ_inj (h2.trans (map_zero evξ).symm)
    have hsol2 : differentialSpecialization (stratQE i) (p2.map φ) = 0 := by
      rw [← map_differentialSpecialization]; simp [ hstrat_eq i p2 (hS p2 hp2).2.1
        (hS p2 hp2).2.2.1 hbef_p2]
    have hdeg1 : (p1.map φ).degree < k := (Polynomial.degree_map_le).trans_lt (hS p1 hp1).1
    have hdeg2 : (p2.map φ).degree < k := (Polynomial.degree_map_le).trans_lt (hS p2 hp2).1
    have hinj := eq_of_jet_eq_regular ξ (stratQE i) k hbin_E hdeg1 hdeg2 hsol1 hsol2
      (by simpa [jetEvaluation] using hsep_p1) heq
    exact congrArg (Polynomial.map φ) (Polynomial.map_injective φ φ.injective hinj)
  -- Pick `γ : Fin 4 → E` with every lifted point away from branch values, then apply
  -- `StratifiedPolarIncidence.proper_pair_card_le` + `WeightedPinnedTaylor.local_tests`!
  let J := T.image (polynomialJet (d := 3) ξ)
  obtain ⟨γ, hγ⟩ := ShiftedPowerLift.exists_avoiding_shifts J
  let π := powerMap w γ
  let U : Finset (Fin 4 → E) := J.biUnion (fiber w γ)
  have hfib : ∀ y' ∈ J, (fiber w γ y').card = multiplicity 3 u b := fun y' hy' =>
    ShiftedPowerLift.card_fiber w hw_pos hchar_E γ y' (hγ y' hy')
  have hU_card : U.card = J.card * multiplicity 3 u b := by
    rw [card_biUnion]
    · rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
    · intro x _ z _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((((ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp h1).symm).trans
          ((ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp h2))
  let fp : MvPolynomial (Fin 4) E := pullback w γ (initialJetEquation ξ fE)
  let gp : MvPolynomial (Fin 4) E := pullback w γ (initialJetEquation ξ gE)
  let sp : Fin t → MvPolynomial (Fin 4) E := fun i => pullback w γ (initialJetEquation ξ (selE i))
  have hcop_fg : ∀ q : MvPolynomial (Fin 4) E, q ∣ fp → q ∣ gp → IsUnit q := by
    refine coprime_pair_pullback hw_pos hchar_E γ ?_
    have hevξ_eq : evξ = (algebraMap K E).comp (algebraMap (Polynomial F) K) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [evξ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, φ]
        exact IsScalarTower.algebraMap_apply F (Polynomial F) K c |> congrArg (algebraMap K E)
      · simp [evξ, ξ, φ]
    have heq_f : initialJetEquation ξ fE =
        MvPolynomial.map (algebraMap K E)
          (MvPolynomial.map (algebraMap (Polynomial F) K) (toPolyMvGen f)) := by
      rw [MvPolynomial.map_map, ← hevξ_eq]; exact initialJetEquation_eq_map_evξ_gen φ ξ f
    have heq_g : initialJetEquation ξ gE =
        MvPolynomial.map (algebraMap K E)
          (MvPolynomial.map (algebraMap (Polynomial F) K) (toPolyMvGen g)) := by
      rw [MvPolynomial.map_map, ← hevξ_eq]; exact initialJetEquation_eq_map_evξ_gen φ ξ g
    rw [heq_f, heq_g]
    exact coprime_pair_map (algebraMap K E) (coprime_toPolyMvGen_imp f g hcop)
  let hex_p : ∀ x ∈ U, ∃ p ∈ T, polynomialJet (d := 3) ξ p = π x := fun x hx => by
    obtain ⟨y', hy', hx'⟩ := mem_biUnion.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy'
    exact ⟨p, hp, ((ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp hx').symm⟩
  choose! p hp_mem hp_jet using hex_p
  let rel := fun x j => (p x).eval (domE j) = yE j
  let Ccost := max u (b + 2 * (u * ν + b * W - (u + 3 * b)))
  let R := rate n A k Ccost
  have hR1 : 1 ≤ R := rate_one_le (by omega) hkA hAn (hu.trans_le (le_max_left _ _))
  have hR_le : R ≤ B * ((n : ℚ) / A) := hB
  have hM_le_R : (multiplicity 3 u b : ℚ) ≤ R := by
    have h1 : multiplicity 3 u b ≤ k * n * Ccost / A := by
      have : multiplicity 3 u b * A ≤ k * n * Ccost := by
        calc multiplicity 3 u b * A ≤ k * n := Nat.mul_le_mul hM_le_k hAn
          _ ≤ k * n * Ccost := Nat.le_mul_of_pos_right _ (hu.trans_le (le_max_left _ _))
      exact (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr this
    unfold R rate
    exact (Nat.cast_le.mpr h1).trans (by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)]
      exact_mod_cast Nat.div_mul_le_self (k * n * Ccost) A)
  have hfp_ne : fp ≠ 0 := fun h0 =>
    hf_ne (by
      have h1 := pullback_injective w hw_pos γ (h0.trans (map_zero _).symm)
      rw [show initialJetEquation ξ fE = MvPolynomial.map evξ (toPolyMvGen f) from
        initialJetEquation_eq_map_evξ_gen φ ξ f] at h1
      have h2 := MvPolynomial.map_injective evξ hevξ_inj (h1.trans (map_zero _).symm)
      rw [← fromPolyMv_toPolyMvGen f, h2, map_zero])
  have hproper : ∀ P ∈ (Ideal.span {fp}).minimalPrimes, gp ∉ P := by
    intro P hP hgp
    obtain ⟨q, hq_irr, hq_fp, hP_eq⟩ := eq_span_irred_of_minimalPrime hfp_ne hP
    rw [hP_eq, Ideal.mem_span_singleton] at hgp
    exact hq_irr.not_isUnit (hcop_fg q hq_fp hgp)
  have hbound := StratifiedPolarIncidence.proper_pair_card_le rel hR1 sp
    (fun i => (totalDegree_pullback_le w γ _).trans
      ((initial ξ (selE i) u b).trans (by
        have he : (selE i).weightedTotalDegree (jetWeight u b) =
            (sel i).weightedTotalDegree (jetWeight u b) := by
          unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]
        exact he.le.trans (hEcost i))))
    U fp gp hfp_ne hproper
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      rw [show aeval x _ = eval x _ from rfl, eval_pullback,
        show powerMap w γ x = π x from rfl, ← hp_jet x hx, ← hpx]
      exact aeval_initialJetEquation_polynomialJet ξ fE _ (by
        rw [← map_differentialSpecialization]; simp [(hS p0 hp0).2.1]))
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      rw [show aeval x _ = eval x _ from rfl, eval_pullback,
        show powerMap w γ x = π x from rfl, ← hp_jet x hx, ← hpx]
      exact aeval_initialJetEquation_polynomialJet ξ gE _ (by
        rw [← map_differentialSpecialization]; simp [(hS p0 hp0).2.2.1]))
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      obtain ⟨i, hi⟩ := (hS p0 hp0).2.2.2.1
      refine ⟨i, ?_⟩
      rw [show aeval x _ = eval x _ from rfl, eval_pullback,
        show powerMap w γ x = π x from rfl, ← hp_jet x hx, ← hpx,
        show eval (polynomialJet ξ (p0.map φ)) (initialJetEquation ξ (selE i)) =
          aeval (polynomialJet ξ (p0.map φ)) (initialJetEquation ξ (selE i)) from rfl,
        aeval_initialJetEquation]
      rw [← eval_differentialSpecialization, ← map_differentialSpecialization]
      have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
      rw [hval]
      exact fun h0 => hi (hevξ_inj (h0.trans (map_zero evξ).symm)))
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      have hA0 := (hS p0 hp0).2.2.2.2
      have hnc : A ≤ {j | (p0.map φ).eval (domE j) = yE j}.ncard := by
        refine hA0.trans ?_
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
        change (p0.map φ).eval (φ (dom j)) = φ (y j)
        rw [Polynomial.eval_map_apply, hj]
      simpa [rel, hpx] using hnc)
    (fun i Tsub hTsub hst hbig => by
      have hR_eq : rate n A k (cost 3 u b ν W) = R := by
        dsimp only [R, Ccost, cost, loss]; rw [mul_comm b 3]
      rw [← hR_eq]
      refine local_tests (ν := ν) (W := W) ξ (stratQE i) (by
        rw [jetTotalDegree_map_eq φ.injective]; exact hstrat_deg i)
        (by
          unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]
          exact hstrat_idx i) u b (by omega) _ (fun j => (totalDegree_add _ _).trans
            (max_le (by simp [w]) (by simp))) π
        (fun x P => eval_pullback w γ x P) domE yE hoff hkA hAn hbin_E p Tsub ?_ ?_
      · intro x hx
        have hxU := hTsub hx
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hxU)
        have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
        have hbef : ∀ j < i, differentialSpecialization (sel j) p0 = 0 := fun j hj => by
          have hz := (hst x hx).1 j hj
          dsimp only [sp] at hz
          rw [show aeval x _ = eval x _ from rfl, eval_pullback,
            show powerMap w γ x = π x from rfl, ← hp_jet x hxU, ← hpx,
            show eval (polynomialJet ξ (p0.map φ)) (initialJetEquation ξ (selE j)) =
              aeval (polynomialJet ξ (p0.map φ)) (initialJetEquation ξ (selE j)) from rfl,
            aeval_initialJetEquation, ← eval_differentialSpecialization,
            diffSpec_map, hval] at hz
          exact hevξ_inj (hz.trans (map_zero evξ).symm)
        refine ⟨hp_jet x hxU,
          hpx ▸ (Polynomial.degree_map_le).trans_lt (hS p0 hp0).1,
          hpx ▸ by rw [diffSpec_map, hstrat_eq i p0 (hS p0 hp0).2.1 (hS p0 hp0).2.2.1 hbef,
            Polynomial.map_zero],
          ?_⟩
        have hsne := (hst x hx).2
        dsimp only [sp] at hsne
        rw [show aeval x _ = eval x _ from rfl, eval_pullback,
          show powerMap w γ x = π x from rfl, ← hp_jet x hxU,
          show eval (polynomialJet ξ (p x)) (initialJetEquation ξ (selE i)) =
            aeval (polynomialJet ξ (p x)) (initialJetEquation ξ (selE i)) from rfl,
          aeval_initialJetEquation] at hsne
        have hsep_eq : separant (stratQE i) (Fin.last 3) = selE i := by
          dsimp only [stratQE, selE]; rw [← map_separant, hstrat_sep i]
        rw [hsep_eq, ← hp_jet x hxU]
        exact hsne
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
          have : (0 : ℚ) < (Tsub.card : ℚ) := (Nat.cast_nonneg _).trans_lt (hM_le_R.trans_lt hbig)
          exact_mod_cast this)
        refine ⟨x, hx, ?_⟩
        by_contra! hall
        have hsub : Tsub ⊆ fiber w γ (π x) := fun z hz => by
          have hzU := hTsub hz
          exact (ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mpr (hall z hz).symm
        have hle := (card_le_card hsub).trans_eq (hfib (π x) (by
          obtain ⟨y', hy', hx'⟩ := mem_biUnion.mp (hTsub hx)
          rwa [← (ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp hx'] at hy'))
        have hleQ : (Tsub.card : ℚ) ≤ multiplicity 3 u b := Nat.cast_le.mpr hle
        linarith [hM_le_R, hbig])
  have hdeg_f : fp.totalDegree ≤ f.weightedTotalDegree (jetWeight u b) :=
    (totalDegree_pullback_le w γ _).trans ((initial ξ fE u b).trans (by
      unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]))
  have hdeg_g : gp.totalDegree ≤ g.weightedTotalDegree (jetWeight u b) :=
    (totalDegree_pullback_le w γ _).trans ((initial ξ gE u b).trans (by
      unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]))
  rw [Nat.card_fin, hU_card, hJ_card, hT_card, Nat.cast_mul, mul_comm] at hbound
  have hprice_le : StratifiedPolarIncidence.price R Ecost (4 - 2) ≤
      StratifiedPolarIncidence.price (B * ((n : ℚ) / A)) Ecost 2 := by
    simp only [show (4 : ℕ) - 2 = 2 from rfl, StratifiedPolarIncidence.price_two]
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    exact add_le_add (add_le_add (pow_le_pow_left₀ hR0 hR_le 2)
      (mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg _))) le_rfl
  exact hbound.trans (by
    refine mul_le_mul (mul_le_mul (Nat.cast_le.mpr hdeg_f) (Nat.cast_le.mpr hdeg_g)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hprice_le
      (StratifiedPolarIncidence.price_nonneg (zero_le_one.trans hR1) (Nat.cast_nonneg _) _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- In a UFD, every nonzero element admits a finite set of pairwise non-associated irreducible
factors whose product is squarefree, divides `f`, and represents every irreducible divisor. -/
lemma exists_sqfree_radical {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f : R} (hf : f ≠ 0) :
    ∃ fs : Finset R,
      (∀ g ∈ fs, Irreducible g) ∧
      (∀ g ∈ fs, g ∣ f) ∧
      (∀ g ∈ fs, ∀ h ∈ fs, Associated g h → g = h) ∧
      (∏ g ∈ fs, g) ∣ f ∧
      Squarefree (∏ g ∈ fs, g) ∧
      (∀ p : R, Irreducible p → p ∣ f → ∃ g ∈ fs, Associated p g) := by
  classical
  have hbuild : ∀ (m : Multiset R), (∀ a ∈ m, Irreducible a) →
      ∃ fs : Finset R,
        (∀ g ∈ fs, Irreducible g) ∧
        (∀ g ∈ fs, g ∈ m) ∧
        (∀ g ∈ fs, ∀ h ∈ fs, Associated g h → g = h) ∧
        (∀ a ∈ m, ∃ g ∈ fs, Associated a g) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; exact ⟨∅, by simp, by simp, by simp, by simp⟩
    | cons a s ih =>
      intro hm
      have ha : Irreducible a := hm a (Multiset.mem_cons_self a s)
      obtain ⟨fs, h1, h2, h3, h4⟩ := ih fun b hb => hm b (Multiset.mem_cons_of_mem hb)
      by_cases hex : ∃ g ∈ fs, Associated a g
      · refine ⟨fs, h1, fun g hg => Multiset.mem_cons_of_mem (h2 g hg), h3, fun b hb => ?_⟩
        rcases Multiset.mem_cons.mp hb with rfl | hbs
        · exact hex
        · exact h4 b hbs
      · push Not at hex
        refine ⟨insert a fs, ?_, ?_, ?_, ?_⟩
        · intro g hg; rcases mem_insert.mp hg with rfl | hgf
          · exact ha
          · exact h1 g hgf
        · intro g hg; rcases mem_insert.mp hg with rfl | hgf
          · exact Multiset.mem_cons_self _ _
          · exact Multiset.mem_cons_of_mem (h2 g hgf)
        · intro g hg h hh hass
          rcases mem_insert.mp hg with rfl | hgf <;> rcases mem_insert.mp hh with rfl | hhf
          · rfl
          · exact absurd hass (hex h hhf)
          · exact absurd hass.symm (hex g hgf)
          · exact h3 g hgf h hhf hass
        · intro b hb; rcases Multiset.mem_cons.mp hb with rfl | hbs
          · exact ⟨b, mem_insert_self _ _, Associated.refl _⟩
          · obtain ⟨g, hg, hbg⟩ := h4 b hbs; exact ⟨g, mem_insert_of_mem hg, hbg⟩
  obtain ⟨fs, hirr, hmem, hna, hrep⟩ := hbuild (UniqueFactorizationMonoid.factors f)
    (fun a ha => UniqueFactorizationMonoid.irreducible_of_factor a ha)
  have hdvd_each : ∀ g ∈ fs, g ∣ f := fun g hg =>
    UniqueFactorizationMonoid.dvd_of_mem_factors (hmem g hg)
  have hpow_dvd : ∀ (l : ℕ) (s : Finset R),
      (∀ g ∈ s, Irreducible g) →
      (∀ g ∈ s, ∀ h ∈ s, Associated g h → g = h) →
      (∀ g ∈ s, g ^ l ∣ f) → (∏ g ∈ s, g) ^ l ∣ f := by
    intro l s
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert a s ha ih =>
      intro hi hnn hd
      rw [prod_insert ha, mul_pow]
      have hds := ih (fun g hg => hi g (mem_insert_of_mem hg))
        (fun g hg h hh => hnn g (mem_insert_of_mem hg) h (mem_insert_of_mem hh))
        (fun g hg => hd g (mem_insert_of_mem hg))
      obtain ⟨u, hu⟩ := hds
      have hda : a ^ l ∣ (∏ g ∈ s, g) ^ l * u := hu ▸ hd a (mem_insert_self a s)
      have hna_prod : ¬ a ∣ ∏ g ∈ s, g := fun h => by
        have hairr := hi a (mem_insert_self a s)
        obtain ⟨g, hg, hag⟩ := hairr.prime.exists_mem_finset_dvd h
        obtain ⟨u', hu'⟩ := hag
        have huu : IsUnit u' := ((hi g (mem_insert_of_mem hg)).isUnit_or_isUnit hu').resolve_left
          hairr.not_isUnit
        exact ha (hnn a (mem_insert_self a s) g (mem_insert_of_mem hg) ⟨huu.unit, hu'.symm⟩ ▸ hg)
      have hstep : ∀ k : ℕ, ∀ x y : R, (¬ a ∣ x) → a ^ k ∣ x * y → a ^ k ∣ y := by
        intro k; induction k with
        | zero => intro _ _ _ _; simp
        | succ k ihk =>
          intro x y hnx hd'
          have h1 : a ∣ x * y := dvd_trans ⟨a ^ k, by rw [pow_succ']⟩ hd'
          have hay : a ∣ y := ((hi a (mem_insert_self a s)).prime.dvd_or_dvd h1).resolve_left hnx
          obtain ⟨y', rfl⟩ := hay
          have hd'' : a ^ k ∣ x * y' := by
            rw [pow_succ', show x * (a * y') = a * (x * y') by ring] at hd'
            exact (mul_dvd_mul_iff_left (hi a (mem_insert_self a s)).ne_zero).mp hd'
          rw [pow_succ']
          exact mul_dvd_mul_left a (ihk x y' hnx hd'')
      have hnpow : ¬ a ∣ (∏ g ∈ s, g) ^ l := fun h =>
        hna_prod ((hi a (mem_insert_self a s)).prime.dvd_of_dvd_pow h)
      obtain ⟨v, hv⟩ := hstep l _ _ hnpow hda
      exact ⟨v, by rw [hu, hv]; ring⟩
  have hprod_dvd : (∏ g ∈ fs, g) ∣ f := by
    simpa using hpow_dvd 1 fs hirr hna (fun g hg => by simpa using hdvd_each g hg)
  have hsq : Squarefree (∏ g ∈ fs, g) :=
    squarefree_prod_toFinset_factors hirr fun g1 h1 g2 h2 hne hd => by
      obtain ⟨u', hu'⟩ := hd
      have huu : IsUnit u' :=
        ((hirr g2 h2).isUnit_or_isUnit hu').resolve_left (hirr g1 h1).not_isUnit
      exact hne (hna g1 h1 g2 h2 ⟨huu.unit, hu'.symm⟩)
  refine ⟨fs, hirr, hdvd_each, hna, hprod_dvd, hsq, fun p hp hpf => ?_⟩
  obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hf hp hpf
  obtain ⟨g, hg, hqg⟩ := hrep q hq
  exact ⟨g, hg, hpq.trans hqg⟩

/-- Product of `l`-th powers of pairwise non-associated irreducibles divides `f`. -/
lemma prod_pow_dvd_of_forall_pow_dvd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f : R} {l : ℕ} (s : Finset R)
    (hirr : ∀ g ∈ s, Irreducible g)
    (hna : ∀ g ∈ s, ∀ h ∈ s, Associated g h → g = h)
    (hd : ∀ g ∈ s, g ^ l ∣ f) : (∏ g ∈ s, g) ^ l ∣ f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, mul_pow]
    have hds := ih (fun g hg => hirr g (mem_insert_of_mem hg))
      (fun g hg h hh => hna g (mem_insert_of_mem hg) h (mem_insert_of_mem hh))
      (fun g hg => hd g (mem_insert_of_mem hg))
    obtain ⟨u, hu⟩ := hds
    have hda : a ^ l ∣ (∏ g ∈ s, g) ^ l * u := hu ▸ hd a (mem_insert_self a s)
    have hna_prod : ¬ a ∣ ∏ g ∈ s, g := fun h => by
      have hairr := hirr a (mem_insert_self a s)
      obtain ⟨g, hg, hag⟩ := hairr.prime.exists_mem_finset_dvd h
      have hass := hairr.associated_of_dvd (hirr g (mem_insert_of_mem hg)) hag
      exact ha (hna a (mem_insert_self a s) g (mem_insert_of_mem hg) hass ▸ hg)
    have hstep : ∀ k : ℕ, ∀ x y : R, (¬ a ∣ x) → a ^ k ∣ x * y → a ^ k ∣ y := by
      intro k; induction k with
      | zero => intro _ _ _ _; simp
      | succ k ihk =>
        intro x y hnx hd'
        have h1 : a ∣ x * y := (dvd_trans ⟨a ^ k, by rw [pow_succ']⟩ hd')
        have hay : a ∣ y := ((hirr a (mem_insert_self a s)).prime.dvd_or_dvd h1).resolve_left hnx
        obtain ⟨y', rfl⟩ := hay
        have hd'' : a ^ k ∣ x * y' := by
          rw [pow_succ', show x * (a * y') = a * (x * y') by ring] at hd'
          exact (mul_dvd_mul_iff_left (hirr a (mem_insert_self a s)).ne_zero).mp hd'
        rw [pow_succ']
        exact mul_dvd_mul_left a (ihk x y' hnx hd'')
    have hnpow : ¬ a ∣ (∏ g ∈ s, g) ^ l := fun h =>
      hna_prod ((hirr a (mem_insert_self a s)).prime.dvd_of_dvd_pow h)
    obtain ⟨v, hv⟩ := hstep l _ _ hnpow hda
    exact ⟨v, by rw [hu, hv]; ring⟩

/-- Leading coefficient of `Q` viewed as a polynomial in `Y_i`. -/
def topCoeff {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    (Q : DifferentialPolynomial F d) : DifferentialPolynomial F d :=
  ∑ e ∈ Q.support.filter (fun e => e (some i) = jetDegree Q i),
    monomial (e - Finsupp.single (some i) (jetDegree Q i)) (Q.coeff e)

lemma topCoeff_ne_zero {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    {Q : DifferentialPolynomial F d} (hQ : Q ≠ 0) : topCoeff i Q ≠ 0 := by
  classical
  obtain ⟨e0, he0, hdeg0⟩ := exists_mem_support_degreeOf_eq hQ (some i)
  have hmem : e0 ∈ Q.support.filter (fun e => e (some i) = jetDegree Q i) :=
    mem_filter.mpr ⟨he0, hdeg0⟩
  intro h0
  have hc := congrArg (fun p => p.coeff (e0 - Finsupp.single (some i) (jetDegree Q i))) h0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, topCoeff, coeff_sum] at hc
  rw [Finset.sum_eq_single_of_mem e0 hmem] at hc
  · rw [coeff_monomial, ite_eq_left rfl] at hc; exact mem_support_iff.mp he0 hc
  · intro e he hne
    rw [coeff_monomial, ite_eq_right]; intro heq; apply hne
    have he1 := (mem_filter.mp he).2
    ext v; by_cases hv : v = some i
    · subst hv; rw [he1, hdeg0]; rfl
    · have := congrArg (fun f : JetVariable d →₀ ℕ => f v) heq
      simpa [Finsupp.single_eq_of_ne hv] using this

lemma topCoeff_jetDegree_eq_zero {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    (Q : DifferentialPolynomial F d) : jetDegree (topCoeff i Q) i = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  refine degreeOf_le_iff.mpr fun m hm => ?_
  obtain ⟨e, he, hme⟩ := mem_biUnion.mp (support_sum hm)
  have heq := mem_singleton.mp (support_monomial_subset hme)
  subst heq
  have := (mem_filter.mp he).2
  simp [this]

lemma topCoeff_jetTotalDegree_le {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    (Q : DifferentialPolynomial F d) : jetTotalDegree (topCoeff i Q) ≤ jetTotalDegree Q := by
  classical
  apply Finset.sup_le; intro m hm
  obtain ⟨e, he, hme⟩ := mem_biUnion.mp (support_sum hm)
  have heq := mem_singleton.mp (support_monomial_subset hme)
  subst heq
  calc Finsupp.weight jetDegreeWeight (e - Finsupp.single (some i) (jetDegree Q i))
      ≤ Finsupp.weight jetDegreeWeight e := by
        rw [Finsupp.weight_apply, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
        exact sum_le_sum fun v _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ jetTotalDegree Q := Finset.le_sup (f := Finsupp.weight jetDegreeWeight) (mem_filter.mp he).1

lemma iterPDeriv_top {F : Type*} [Field F] {d : ℕ} (i : Fin (d + 1))
    (Q : DifferentialPolynomial F d) :
    iterPDeriv (some i) (jetDegree Q i) Q =
      C ((jetDegree Q i).factorial : F) * topCoeff i Q := by
  classical
  have hmon : ∀ (k : ℕ) (e : JetVariable d →₀ ℕ) (a : F),
      iterPDeriv (some i) k (monomial e a) =
        monomial (e - Finsupp.single (some i) k)
          ((Nat.descFactorial (e (some i)) k : ℕ) * a) := by
    intro k; induction k with
    | zero => intro e a; simp [iterPDeriv]
    | succ k ih =>
      intro e a
      rw [iterPDeriv, ih, pderiv_monomial, Nat.descFactorial_succ]
      by_cases hlt : e (some i) ≤ k
      · have h0 : (e - Finsupp.single (some i) k) (some i) = 0 := by simp; omega
        rw [h0, Nat.cast_zero, mul_zero, map_zero]
        have : e (some i) - k = 0 := by omega
        simp [this]
      · have hsub : e - Finsupp.single (some i) k - Finsupp.single (some i) 1 =
            e - Finsupp.single (some i) (k + 1) := by
          ext v; by_cases hv : v = some i
          · subst hv; simp; omega
          · simp [Finsupp.single_eq_of_ne hv]
        rw [hsub]; congr 1
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_mul]; ring
  have hlin : ∀ (k : ℕ) (s : Finset (JetVariable d →₀ ℕ)) (f : _ → DifferentialPolynomial F d),
      iterPDeriv (some i) k (∑ e ∈ s, f e) = ∑ e ∈ s, iterPDeriv (some i) k (f e) := by
    intro k s f; induction k with
    | zero => rfl
    | succ k ih => simp [iterPDeriv, ih, map_sum]
  rw [show iterPDeriv (some i) (jetDegree Q i) Q =
      iterPDeriv (some i) (jetDegree Q i) (∑ e ∈ Q.support, monomial e (Q.coeff e)) from
        congrArg _ Q.as_sum, hlin, topCoeff, mul_sum]
  conv_lhs => rw [← sum_filter_add_sum_filter_not Q.support (fun e => e (some i) = jetDegree Q i)]
  have hzero : ∑ e ∈ Q.support.filter (fun e => ¬ e (some i) = jetDegree Q i),
      iterPDeriv (some i) (jetDegree Q i) (monomial e (Q.coeff e)) = 0 :=
    sum_eq_zero fun e he => by
      have hle : e (some i) ≤ jetDegree Q i :=
        degreeOf_le_of_mem_support (some i) (mem_filter.mp he).1
      have hne := (mem_filter.mp he).2
      rw [hmon, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, map_zero]
  have hzero' : ∑ e ∈ Q.support.filter (fun e => ¬ e (some i) = jetDegree Q i),
      iterPDeriv (some i) (jetDegree Q i) (monomial e (Q.coeff e)) = 0 := hzero
  rw [hzero', add_zero]
  refine sum_congr rfl fun e he => ?_
  rw [hmon, (mem_filter.mp he).2, Nat.descFactorial_self, C_mul_monomial]

lemma jetTotalDegree_iterPDeriv_le {F : Type*} [Field F] {d : ℕ} (i : JetVariable d) :
    ∀ (k : ℕ) (Q : DifferentialPolynomial F d),
      jetTotalDegree (iterPDeriv i k Q) ≤ jetTotalDegree Q
  | 0, _ => le_rfl
  | k + 1, Q => (weightedTotalDegree_pderiv_le_sub jetDegreeWeight i _).trans
      ((Nat.sub_le _ _).trans (jetTotalDegree_iterPDeriv_le i k Q))

lemma weightedTotalDegree_iterPDeriv_le {F : Type*} [Field F] {d : ℕ}
    (w : JetVariable d → ℕ) (i : JetVariable d) :
    ∀ (k : ℕ) (Q : DifferentialPolynomial F d),
      (iterPDeriv i k Q).weightedTotalDegree w ≤ Q.weightedTotalDegree w
  | 0, _ => le_rfl
  | k + 1, Q => (weightedTotalDegree_pderiv_le_sub w i _).trans
      ((Nat.sub_le _ _).trans (weightedTotalDegree_iterPDeriv_le w i k Q))

lemma price_zero_right (R : ℚ) : ∀ d : ℕ, StratifiedPolarIncidence.price R 0 d = R ^ d
  | 0 => by simp [StratifiedPolarIncidence.price]
  | d + 1 => by simp [StratifiedPolarIncidence.price, price_zero_right R d, pow_succ']

/-- Dimension-`2` (order `3`) proper-pair bound with no stratification boundary cut:
`M * |S| ≤ f.wt * g.wt * R^2` when every point of `S` has `∂f/∂Y_3 ≠ 0`. -/
lemma order3_proper_pair_no_cut {F : Type*} [Field F] {n k A u b ν W Jf Jg : ℕ}
    (hk : 5 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n) (hu : 0 < u) (hub : u ≤ b)
    (_hw_le : u + 3 * b ≤ Jf) (hM_le_k : multiplicity 3 u b ≤ k)
    (hchar_w : ∀ i : Fin 4, ((u + b * i.val : ℕ) : F) ≠ 0)
    (hbin : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : F) ≠ 0)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (f g : DifferentialPolynomial F 3)
    (hf_ne : f ≠ 0)
    (hf_deg : jetTotalDegree f ≤ ν) (hf_idx : f.weightedTotalDegree (indexWeight 4) ≤ W)
    (_hf_wt : f.weightedTotalDegree (jetWeight u b) ≤ Jf)
    (_hg_wt : g.weightedTotalDegree (jetWeight u b) ≤ Jg)
    (hcop : ∀ q : DifferentialPolynomial F 3, q ∣ f → q ∣ g → IsUnit q)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P.degree < k ∧
      differentialSpecialization f P = 0 ∧
      differentialSpecialization g P = 0 ∧
      differentialSpecialization (separant f (Fin.last 3)) P ≠ 0 ∧
      A ≤ (univ.filter fun j => P.eval (dom j) = y j).card)
    {B : ℚ} (hB : (rate n A k (max u (b + 2 * (u * ν + b * W - (u + 3 * b)))) : ℚ) ≤
      B * ((n : ℚ) / A)) :
    (multiplicity 3 u b : ℚ) * (S.card : ℚ) ≤
      ((f.weightedTotalDegree (jetWeight u b) : ℕ) : ℚ) *
      ((g.weightedTotalDegree (jetWeight u b) : ℕ) : ℚ) *
      (B * ((n : ℚ) / A)) ^ 2 := by
  classical
  by_cases hSe : S = ∅
  · rw [hSe, card_empty]; simp; positivity
  let K := RatFunc F
  let E := AlgebraicClosure K
  let φ : F →+* E := (algebraMap K E).comp (algebraMap F K)
  let ξ : E := algebraMap K E (algebraMap (Polynomial F) K Polynomial.X)
  let domE : Fin n ↪ E := dom.trans ⟨φ, φ.injective⟩
  let yE : Fin n → E := fun j => φ (y j)
  have hoff : ∀ j : Fin n, domE j ≠ ξ := fun j heq => by
    have hP : Polynomial.C (dom j) = Polynomial.X :=
      IsFractionRing.injective (Polynomial F) K ((algebraMap K E).injective heq)
    have := congrArg Polynomial.natDegree hP; simp at this
  let evξ : Polynomial F →+* E := Polynomial.eval₂RingHom φ ξ
  have hevξ_inj : Function.Injective evξ := fun p q hpq => by
    have hval : ∀ r : Polynomial F, evξ r = algebraMap K E (algebraMap (Polynomial F) K r) := by
      intro r; induction r using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [evξ, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, ξ, φ, RingHom.comp_apply]
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (Polynomial F) K c]

    exact IsFractionRing.injective (Polynomial F) K
      ((algebraMap K E).injective (by rw [← hval p, ← hval q, hpq]))
  have hchar_E : ∀ i : Fin 4, ((weight u b i : ℕ) : E) ≠ 0 := fun i h0 =>
    hchar_w i (φ.injective (by simpa [weight] using h0))
  have hbin_E : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : E) ≠ 0 := fun i h1 h2 h0 =>
    hbin i h1 h2 (φ.injective (by simpa using h0))
  let w : Fin 4 → ℕ := weight u b
  have hw_pos : ∀ i : Fin 4, 0 < w i := fun i => Nat.add_pos_left hu _
  let T := S.image (Polynomial.map φ)
  have hT_card : T.card = S.card :=
    card_image_of_injective S (Polynomial.map_injective φ φ.injective)
  let fE : DifferentialPolynomial E 3 := MvPolynomial.map φ f
  let gE : DifferentialPolynomial E 3 := MvPolynomial.map φ g
  have hJ_card : (T.image (polynomialJet (d := 3) ξ)).card = T.card := by
    refine card_image_of_injOn fun P1 hP1 P2 hP2 heq => ?_
    obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hP1
    obtain ⟨p2, hp2, rfl⟩ := mem_image.mp hP2
    have hsep1 : jetEvaluation (separant fE (Fin.last 3)) ξ (polynomialJet ξ (p1.map φ)) ≠ 0 := by
      rw [← eval_differentialSpecialization]
      have hmap : differentialSpecialization (separant fE (Fin.last 3)) (p1.map φ) =
          (differentialSpecialization (separant f (Fin.last 3)) p1).map φ := by
        rw [← map_separant, ← map_differentialSpecialization]
      rw [hmap]
      have hval : ∀ r : Polynomial F,
          (r.map φ).eval ξ = evξ r := fun r => by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
      rw [hval]
      exact fun h0 => (hS p1 hp1).2.2.2.1 (hevξ_inj (h0.trans (map_zero evξ).symm))
    exact congrArg (Polynomial.map φ) (Polynomial.map_injective φ φ.injective
      (eq_of_jet_eq_regular ξ fE k hbin_E
        ((Polynomial.degree_map_le).trans_lt (hS p1 hp1).1)
        ((Polynomial.degree_map_le).trans_lt (hS p2 hp2).1)
        (by rw [← map_differentialSpecialization]; simp [ (hS p1 hp1).2.1])
        (by rw [← map_differentialSpecialization]; simp [ (hS p2 hp2).2.1])
        (by simpa [jetEvaluation] using hsep1) heq))
  let J := T.image (polynomialJet (d := 3) ξ)
  obtain ⟨γ, hγ⟩ := ShiftedPowerLift.exists_avoiding_shifts J
  let π := powerMap w γ
  let U : Finset (Fin 4 → E) := J.biUnion (fiber w γ)
  have hfib : ∀ y' ∈ J, (fiber w γ y').card = multiplicity 3 u b := fun y' hy' =>
    ShiftedPowerLift.card_fiber w hw_pos hchar_E γ y' (hγ y' hy')
  have hU_card : U.card = J.card * multiplicity 3 u b := by
    rw [card_biUnion]
    · rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
    · intro x _ z _ hne; exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((((ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp h1).symm).trans
          ((ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp h2))
  let fp : MvPolynomial (Fin 4) E := pullback w γ (initialJetEquation ξ fE)
  let gp : MvPolynomial (Fin 4) E := pullback w γ (initialJetEquation ξ gE)
  have hcop_fg : ∀ q : MvPolynomial (Fin 4) E, q ∣ fp → q ∣ gp → IsUnit q := by
    refine coprime_pair_pullback hw_pos hchar_E γ ?_
    have hevξ_eq : evξ = (algebraMap K E).comp (algebraMap (Polynomial F) K) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [evξ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, φ]
        exact IsScalarTower.algebraMap_apply F (Polynomial F) K c |> congrArg (algebraMap K E)
      · simp [evξ, ξ, φ]
    have heq_f : initialJetEquation ξ fE =
        MvPolynomial.map (algebraMap K E)
          (MvPolynomial.map (algebraMap (Polynomial F) K) (toPolyMvGen f)) := by
      rw [MvPolynomial.map_map, ← hevξ_eq]; exact initialJetEquation_eq_map_evξ_gen φ ξ f
    have heq_g : initialJetEquation ξ gE =
        MvPolynomial.map (algebraMap K E)
          (MvPolynomial.map (algebraMap (Polynomial F) K) (toPolyMvGen g)) := by
      rw [MvPolynomial.map_map, ← hevξ_eq]; exact initialJetEquation_eq_map_evξ_gen φ ξ g
    rw [heq_f, heq_g]
    exact coprime_pair_map (algebraMap K E) (coprime_toPolyMvGen_imp f g hcop)
  let hex_p : ∀ x ∈ U, ∃ p ∈ T, polynomialJet (d := 3) ξ p = π x := fun x hx => by
    obtain ⟨y', hy', hx'⟩ := mem_biUnion.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy'
    exact ⟨p, hp, ((ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp hx').symm⟩
  choose! p hp_mem hp_jet using hex_p
  let rel := fun x j => (p x).eval (domE j) = yE j
  let Ccost := max u (b + 2 * (u * ν + b * W - (u + 3 * b)))
  let R := rate n A k Ccost
  have hR1 : 1 ≤ R := rate_one_le (by omega) hkA hAn (hu.trans_le (le_max_left _ _))
  have hM_le_R : (multiplicity 3 u b : ℚ) ≤ R := by
    have h1 : multiplicity 3 u b ≤ k * n * Ccost / A :=
      (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr (by
        calc multiplicity 3 u b * A ≤ k * n := Nat.mul_le_mul hM_le_k hAn
          _ ≤ k * n * Ccost := Nat.le_mul_of_pos_right _ (hu.trans_le (le_max_left _ _)))
    unfold R rate
    exact (Nat.cast_le.mpr h1).trans (by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)]
      exact_mod_cast Nat.div_mul_le_self (k * n * Ccost) A)
  have hfp_ne : fp ≠ 0 := fun h0 =>
    hf_ne (by
      have h1 := pullback_injective w hw_pos γ (h0.trans (map_zero _).symm)
      rw [show initialJetEquation ξ fE = MvPolynomial.map evξ (toPolyMvGen f) from
        initialJetEquation_eq_map_evξ_gen φ ξ f] at h1
      have h2 := MvPolynomial.map_injective evξ hevξ_inj (h1.trans (map_zero _).symm)
      rw [← fromPolyMv_toPolyMvGen f, h2, map_zero])
  have hproper : ∀ P ∈ (Ideal.span {fp}).minimalPrimes, gp ∉ P := by
    intro P hP hgp
    obtain ⟨q, hq_irr, hq_fp, hP_eq⟩ := eq_span_irred_of_minimalPrime hfp_ne hP
    rw [hP_eq, Ideal.mem_span_singleton] at hgp
    exact hq_irr.not_isUnit (hcop_fg q hq_fp hgp)
  have hbound := StratifiedPolarIncidence.proper_pair_card_le rel hR1
    (E := 0) (fun _ : Fin 1 => (1 : MvPolynomial (Fin 4) E)) (fun _ => by simp)
    U fp gp hfp_ne hproper
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      rw [show aeval x _ = eval x _ from rfl, eval_pullback,
        show powerMap w γ x = π x from rfl, ← hp_jet x hx, ← hpx]
      exact aeval_initialJetEquation_polynomialJet ξ fE _ (by
        rw [← map_differentialSpecialization]; simp [(hS p0 hp0).2.1]))
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      rw [show aeval x _ = eval x _ from rfl, eval_pullback,
        show powerMap w γ x = π x from rfl, ← hp_jet x hx, ← hpx]
      exact aeval_initialJetEquation_polynomialJet ξ gE _ (by
        rw [← map_differentialSpecialization]; simp [(hS p0 hp0).2.2.1]))
    (fun _ _ => ⟨0, by simp⟩)
    (fun x hx => by
      obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
      refine (hS p0 hp0).2.2.2.2.trans ?_
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
      change (p x).eval (φ (dom j)) = φ (y j)
      rw [← hpx, Polynomial.eval_map_apply, hj])
    (fun _ Tsub hTsub _ hbig => by
      have hR_eq : rate n A k (cost 3 u b ν W) = R := by
        dsimp only [R, Ccost, cost, loss]; rw [mul_comm b 3]
      rw [← hR_eq]
      refine local_tests (ν := ν) (W := W) ξ fE
        (by rw [jetTotalDegree_map_eq φ.injective]; exact hf_deg)
        (by unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]
            exact hf_idx)
        u b (by omega) _ (fun j => (totalDegree_add _ _).trans
          (max_le (by simp [w])
            (by simp))) π (fun x P => eval_pullback w γ x P)
        domE yE hoff hkA hAn hbin_E p Tsub ?_ ?_
      · intro x hx
        have hxU := hTsub hx
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hxU)
        refine ⟨hp_jet x hxU, hpx ▸ (Polynomial.degree_map_le).trans_lt (hS p0 hp0).1,
          hpx ▸ by rw [← map_differentialSpecialization]; simp [ (hS p0 hp0).2.1], ?_⟩
        rw [← hp_jet x hxU, ← eval_differentialSpecialization]
        have hmap : differentialSpecialization (separant fE (Fin.last 3)) (p x) =
            (differentialSpecialization (separant f (Fin.last 3)) p0).map φ := by
          rw [← hpx, ← map_separant, ← map_differentialSpecialization]
        rw [hmap]
        have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
        rw [hval]
        exact fun h0 => (hS p0 hp0).2.2.2.1 (hevξ_inj (h0.trans (map_zero evξ).symm))
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
          have : (0 : ℚ) < (Tsub.card : ℚ) :=
            (Nat.cast_nonneg _ |>.trans_lt (hM_le_R.trans_lt hbig))
          exact_mod_cast this)
        refine ⟨x, hx, ?_⟩
        by_contra! hall
        have hsub : Tsub ⊆ fiber w γ (π x) :=
          fun z hz => (ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mpr (hall z hz).symm
        have hle := (card_le_card hsub).trans_eq (hfib (π x) (by
          obtain ⟨y', hy', hx'⟩ := mem_biUnion.mp (hTsub hx)
          rwa [← (ShiftedPowerLift.mem_fiber w hw_pos γ _ _).mp hx'] at hy'))
        have hleQ : (Tsub.card : ℚ) ≤ multiplicity 3 u b := Nat.cast_le.mpr hle
        linarith [hM_le_R, hbig])
  have hdeg_f : fp.totalDegree ≤ f.weightedTotalDegree (jetWeight u b) :=
    (totalDegree_pullback_le w γ _).trans ((initial ξ fE u b).trans (by
      unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]))
  have hdeg_g : gp.totalDegree ≤ g.weightedTotalDegree (jetWeight u b) :=
    (totalDegree_pullback_le w γ _).trans ((initial ξ gE u b).trans (by
      unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φ.injective]))
  rw [Nat.card_fin, hU_card, hJ_card, hT_card, Nat.cast_mul, mul_comm,
    show (4 : ℕ) - 2 = 2 from rfl, Nat.cast_zero, price_zero_right] at hbound
  exact hbound.trans (mul_le_mul
    (mul_le_mul (Nat.cast_le.mpr hdeg_f) (Nat.cast_le.mpr hdeg_g)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (zero_le_one.trans hR1) hB 2)
    (pow_nonneg (zero_le_one.trans hR1) 2)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- Order-`≤ 2` bound matching `CompressedListCertificate.fits`:
`v0 * B0^2 * (n/A)^2 + (v0^2 + v0*(v0+1)) * B0 * (n/A) + v0^3`
for `2 ≤ v0` and `B0 = 1 + 2*k*(v0-1)`. -/
lemma order2_card_le {F : Type*} [Field F] {n k A v0 : ℕ}
    (hk : 5 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n) (hv0 : 2 ≤ v0)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ v0 → (i : F) ≠ 0)
    (hbin : ∀ i : ℕ, 1 < i → i < k → (i.choose 1 : F) ≠ 0 ∧ (i.choose 2 : F) ≠ 0)
    (dom : Fin n ↪ F) (y : Fin n → F)
    (Rord2 : DifferentialPolynomial F 2) (hR_ne : Rord2 ≠ 0)
    (hR_deg : jetTotalDegree Rord2 ≤ v0)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S, P.degree < k ∧
      differentialSpecialization Rord2 P = 0 ∧
      A ≤ (univ.filter fun i => P.eval (dom i) = y i).card) :
    let B0 : ℚ := (1 + 2 * k * (v0 - 1) : ℕ)
    let rho : ℚ := (n : ℚ) / A
    (S.card : ℚ) ≤
      (v0 : ℚ) * B0 ^ 2 * rho ^ 2 +
      ((v0 : ℚ) ^ 2 + (v0 : ℚ) * ((v0 : ℚ) + 1)) * B0 * rho +
      (v0 : ℚ) ^ 3 := by
  classical
  intro B0 rho
  have hB0_rate : PinnedJetCuts.rate n A k v0 ≤ B0 * rho := by
    have huc : PinnedJetCuts.unitCost v0 ≤ 1 + 2 * k * (v0 - 1) := by
      unfold PinnedJetCuts.unitCost; exact max_le (by nlinarith) (by nlinarith)
    have hkc : k * PinnedJetCuts.unitCost v0 ≤ 1 + 2 * k * (v0 - 1) := by
      unfold PinnedJetCuts.unitCost
      have : max 1 (2 * (v0 - 1)) = 2 * (v0 - 1) := max_eq_right (by omega)
      rw [this]; nlinarith
    unfold PinnedJetCuts.rate B0 rho
    rw [show (1 + 2 * k * (v0 - 1) : ℕ) * ((n : ℚ) / A) =
      (((1 + 2 * k * (v0 - 1)) * n : ℕ) : ℚ) / A by push_cast; ring]
    apply div_le_div_of_nonneg_right _ (by exact_mod_cast (by omega : 0 ≤ A))
    exact_mod_cast (by
      calc k * n * PinnedJetCuts.unitCost v0
          = (k * PinnedJetCuts.unitCost v0) * n := by ring
        _ ≤ (1 + 2 * k * (v0 - 1)) * n := Nat.mul_le_mul_right n hkc)
  -- Factor `Rord2` into pairwise non-associated irreducibles; split into `R2` (`deg_{Y_2} > 0`)
  -- and `R1` (`deg_{Y_2} = 0`).
  obtain ⟨fs, hfs_irr, _, hfs_na, hfs_dvd, _, hfs_rep⟩ := exists_sqfree_radical hR_ne
  let fs2 := fs.filter fun g => 0 < jetDegree g (Fin.last 2)
  let fs1 := fs.filter fun g => jetDegree g (Fin.last 2) = 0
  let R2 : DifferentialPolynomial F 2 := ∏ g ∈ fs2, g
  let R1 : DifferentialPolynomial F 2 := ∏ g ∈ fs1, g
  have hdisj : Disjoint fs2 fs1 :=
    Finset.disjoint_left.mpr fun g h1 h2 =>
      (mem_filter.mp h1).2.ne' (mem_filter.mp h2).2
  have hunion : fs2 ∪ fs1 = fs := by
    ext g; simp only [mem_union, fs2, fs1, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hd : 0 < jetDegree g (Fin.last 2)
      · exact Or.inl ⟨h, hd⟩
      · exact Or.inr ⟨h, Nat.eq_zero_of_not_pos hd⟩
  have hprod_dvd : R2 * R1 ∣ Rord2 := by
    rw [show R2 * R1 = ∏ g ∈ fs, g by rw [← hunion, prod_union hdisj]]; exact hfs_dvd
  have hR2_ne : R2 ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
    (hfs_irr g (mem_filter.mp hg).1).ne_zero
  have hR1_ne : R1 ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
    (hfs_irr g (mem_filter.mp hg).1).ne_zero
  have hdeg_sum : jetTotalDegree R2 + jetTotalDegree R1 ≤ v0 := by
    have htot : (∑ g ∈ fs2, jetTotalDegree g) + (∑ g ∈ fs1, jetTotalDegree g) ≤ v0 := by
      rw [← sum_union hdisj, hunion]
      exact (sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight fs id hR_ne hfs_dvd).trans
        hR_deg
    exact (Nat.add_le_add (weightedTotalDegree_prod_le jetDegreeWeight fs2 id)
      (weightedTotalDegree_prod_le jetDegreeWeight fs1 id)).trans htot
  have hR2_sq : Squarefree R2 :=
    squarefree_prod_toFinset_factors
      (fun g hg => hfs_irr g (mem_filter.mp hg).1)
      (fun g1 h1 g2 h2 hne hd => hne (hfs_na g1 (mem_filter.mp h1).1 g2 (mem_filter.mp h2).1
        ((hfs_irr g1 (mem_filter.mp h1).1).associated_of_dvd
          (hfs_irr g2 (mem_filter.mp h2).1) hd)))
  let lc2 : DifferentialPolynomial F 2 := topCoeff (Fin.last 2) R2
  have hlc2_ne : lc2 ≠ 0 := topCoeff_ne_zero (Fin.last 2) hR2_ne
  let S2reg := S.filter fun P => differentialSpecialization R2 P = 0 ∧
    differentialSpecialization (separant R2 (Fin.last 2)) P ≠ 0
  let S2sing := S.filter fun P => differentialSpecialization R2 P = 0 ∧
    differentialSpecialization (separant R2 (Fin.last 2)) P = 0 ∧
    differentialSpecialization lc2 P ≠ 0
  let R1tot : DifferentialPolynomial F 1 := dropTop R1 * dropTop lc2
  let S1 := S.filter fun P => differentialSpecialization R1tot P = 0
  have hS_cover : S ⊆ S2reg ∪ S2sing ∪ S1 := by
    intro P hP
    by_cases h1 : differentialSpecialization R1tot P = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hP, h1⟩)
    · have hR1_nz : differentialSpecialization R1 P ≠ 0 := fun h0 => h1 (by
        have hR1_d : jetDegree R1 (Fin.last 2) = 0 := Nat.eq_zero_of_le_zero (by
          calc jetDegree R1 (Fin.last 2) ≤ ∑ g ∈ fs1, jetDegree g (Fin.last 2) :=
                jetDegree_prod_le (Fin.last 2) fs1 id
            _ = 0 := sum_eq_zero fun g hg => (mem_filter.mp hg).2)
        change differentialSpecializationHom P (dropTop R1 * dropTop lc2) = 0
        rw [map_mul]
        change differentialSpecialization (dropTop R1) P *
          differentialSpecialization (dropTop lc2) P = 0
        rw [dropTop_spec hR1_d P, h0, zero_mul])
      have hlc_nz : differentialSpecialization lc2 P ≠ 0 := fun h0 => h1 (by
        change differentialSpecializationHom P (dropTop R1 * dropTop lc2) = 0
        rw [map_mul]
        change differentialSpecialization (dropTop R1) P *
          differentialSpecialization (dropTop lc2) P = 0
        rw [dropTop_spec (topCoeff_jetDegree_eq_zero (Fin.last 2) R2) P, h0, mul_zero])
      have hR2_z : differentialSpecialization R2 P = 0 := by
        have hspec_f : ∃ g ∈ fs, differentialSpecialization g P = 0 := by
          have hgo : ∀ m : Multiset (DifferentialPolynomial F 2),
              differentialSpecialization m.prod P = 0 →
              ∃ p ∈ m, differentialSpecialization p P = 0 := by
            intro m; induction m using Multiset.induction_on with
            | empty =>
              intro h; simp only [Multiset.prod_zero, differentialSpecialization, map_one] at h
              exact absurd h one_ne_zero
            | cons a s ih =>
              intro h; rw [Multiset.prod_cons] at h
              change differentialSpecializationHom P (a * s.prod) = 0 at h
              rw [map_mul] at h
              rcases mul_eq_zero.mp h with ha | hs
              · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
              · obtain ⟨p, hp, hpp⟩ := ih hs; exact ⟨p, Multiset.mem_cons_of_mem hp, hpp⟩
          obtain ⟨uu, huu⟩ := UniqueFactorizationMonoid.factors_prod hR_ne
          have hpr :
              differentialSpecialization (UniqueFactorizationMonoid.factors Rord2).prod P = 0 := by
            have h0' := (hS P hP).2.1
            rw [← huu] at h0'
            change differentialSpecializationHom P _ = 0 at h0'
            rw [map_mul] at h0'
            exact (mul_eq_zero.mp h0').resolve_right fun hunit =>
              (uu.isUnit.map (differentialSpecializationHom P)).ne_zero hunit
          obtain ⟨p, hp, hpp⟩ := hgo _ hpr
          obtain ⟨g, hg, vv, hvv⟩ :=
            hfs_rep p (UniqueFactorizationMonoid.irreducible_of_factor p hp)
            (UniqueFactorizationMonoid.dvd_of_mem_factors hp)
          refine ⟨g, hg, ?_⟩
          have h1' : differentialSpecialization p P *
              differentialSpecialization (vv : DifferentialPolynomial F 2) P =
              differentialSpecialization g P := by
            rw [← hvv]; exact (map_mul (differentialSpecializationHom P) _ _).symm
          rw [hpp, zero_mul] at h1'; exact h1'.symm
        obtain ⟨g, hg, hgp⟩ := hspec_f
        rw [← hunion] at hg
        rcases mem_union.mp hg with hg2 | hg1
        · obtain ⟨q, hq⟩ := dvd_prod_of_mem id hg2
          rw [show R2 = g * q from hq]
          change differentialSpecializationHom P (g * q) = 0
          rw [map_mul]; exact mul_eq_zero_of_left hgp _
        · exfalso; apply hR1_nz
          obtain ⟨q, hq⟩ := dvd_prod_of_mem id hg1
          rw [show R1 = g * q from hq]
          change differentialSpecializationHom P (g * q) = 0
          rw [map_mul]; exact mul_eq_zero_of_left hgp _
      by_cases hsep : differentialSpecialization (separant R2 (Fin.last 2)) P = 0
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hP, hR2_z, hsep, hlc_nz⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hP, hR2_z, hsep⟩))
  have hS2reg_le : (S2reg.card : ℚ) ≤ (jetTotalDegree R2 : ℚ) * (B0 * rho) ^ 2 := by
    have h1 := PinnedJetCuts.regular R2 (by omega : jetTotalDegree R2 ≤ v0) dom y
      (by omega) hkA hAn (fun i h2 hik => (hbin i (by omega) hik).2) S2reg
      (fun P hP => (mem_filter.mp hP).2.2)
      (fun P hP => ⟨(mem_filter.mp hP).2.1, (hS P (mem_filter.mp hP).1).1,
        (hS P (mem_filter.mp hP).1).2.2⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (PinnedJetCuts.rate_one_le (by omega) hkA hAn v0))
        hB0_rate 2)
      (Nat.cast_nonneg _))
  have hS2sing_le : (S2sing.card : ℚ) ≤
      (v0 : ℚ) ^ 2 * (B0 * rho) + (v0 : ℚ) ^ 3 := by
    by_cases hSe : S2sing = ∅
    · rw [hSe, card_empty]; simp; positivity
    let c2 := jetDegree R2 (Fin.last 2)
    have hR2_deg_le : jetTotalDegree R2 ≤ v0 := by omega
    have hc2_ge2 : 2 ≤ c2 := by
      by_contra hlt; push Not at hlt
      obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      by_cases hc0 : c2 = 0
      · have hfs2_ne : fs2.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => by
          have h1 : R2 = 1 := by simp [R2, h0]
          have hz := (mem_filter.mp hP).2.1
          rw [h1] at hz; simp only [differentialSpecialization, map_one] at hz; exact one_ne_zero hz
        obtain ⟨g, hg⟩ := hfs2_ne
        have hpos := (mem_filter.mp hg).2
        have hle : jetDegree g (Fin.last 2) ≤ c2 :=
          degreeOf_le_of_dvd (some (Fin.last 2)) (dvd_prod_of_mem id hg) hR2_ne
        omega
      · have hc1 : c2 = 1 := by omega
        have heq_sep : separant R2 (Fin.last 2) = lc2 := by
          have htop := iterPDeriv_top (Fin.last 2) R2
          change iterPDeriv (some (Fin.last 2)) c2 R2 = C (c2.factorial : F) * lc2 at htop
          rw [hc1] at htop; simpa [iterPDeriv, separant] using htop
        exact (mem_filter.mp hP).2.2.2 (heq_sep ▸ (mem_filter.mp hP).2.2.1)
    have hc2_le : c2 ≤ v0 := (jetDegree_le_total R2 (Fin.last 2)).trans hR2_deg_le
    have hcop2 : ∀ q : DifferentialPolynomial F 2,
        q ∣ R2 → q ∣ separant R2 (Fin.last 2) → IsUnit q :=
      coprime_pderiv_of_squarefree (some (Fin.last 2)) hR2_sq
        (fun g hgi hgR => by
          obtain ⟨g', hg', hass⟩ :=
            hfs_rep g hgi (hgR.trans ((dvd_mul_right R2 R1).trans hprod_dvd))
          have hdg : jetDegree g (Fin.last 2) = jetDegree g' (Fin.last 2) := by
            obtain ⟨u, hu⟩ := hass
            change degreeOf (some (Fin.last 2)) g = degreeOf (some (Fin.last 2)) g'
            rw [← hu, degreeOf_mul_eq_of_ne_zero (some (Fin.last 2)) hgi.ne_zero u.isUnit.ne_zero,
              show degreeOf (some (Fin.last 2)) (u : DifferentialPolynomial F 2) = 0 from
                Nat.eq_zero_of_le_zero (by
                  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u.isUnit
                  have hv0' : v ≠ 0 := fun h0 => by
                    rw [h0, mul_zero] at hv; exact one_ne_zero hv.symm
                  have := degreeOf_mul_eq_of_ne_zero (some (Fin.last 2)) u.isUnit.ne_zero hv0'
                  rw [hv, degreeOf_one] at this; omega), add_zero]
          have hg2 : g' ∈ fs2 := by
            by_contra hng
            have hg1 : g' ∈ fs1 := by
              rw [← hunion] at hg'; exact (mem_union.mp hg').resolve_left hng
            have : g' ∣ R2 := by
              obtain ⟨u, hu⟩ := hass
              exact dvd_trans ⟨((u⁻¹ : (DifferentialPolynomial F 2)ˣ) :
                DifferentialPolynomial F 2),
                by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hgR
            have hgi' := hfs_irr g' (mem_filter.mp hg1).1
            obtain ⟨h', hh', hgh'⟩ := hgi'.prime.exists_mem_finset_dvd this
            exact hng (hfs_na g' (mem_filter.mp hg1).1 h' (mem_filter.mp hh').1
              (hgi'.associated_of_dvd (hfs_irr h' (mem_filter.mp hh').1) hgh') ▸ hh')
          change 0 < jetDegree g (Fin.last 2); rw [hdg]; exact (mem_filter.mp hg2).2)
        (fun g hgR hpos => hchar _ hpos ((jetDegree_le_total g _).trans
          ((weightedTotalDegree_le_of_dvd jetDegreeWeight hgR hR2_ne).trans hR2_deg_le)))
    -- Apply `StratifiedPolarIncidence.proper_pair_card_le` in `Fin 3` over `E`!
    let K := RatFunc F; let E := AlgebraicClosure K
    let φ : F →+* E := (algebraMap K E).comp (algebraMap F K)
    let ξ : E := algebraMap K E (algebraMap (Polynomial F) K Polynomial.X)
    let domE : Fin n ↪ E := dom.trans ⟨φ, φ.injective⟩
    let yE : Fin n → E := fun j => φ (y j)
    let evξ : Polynomial F →+* E := Polynomial.eval₂RingHom φ ξ
    have hevξ_inj : Function.Injective evξ := fun p q hpq => by
      have hval : ∀ r : Polynomial F, evξ r = algebraMap K E (algebraMap (Polynomial F) K r) := by
        intro r; induction r using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [evξ, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X, ξ, φ, RingHom.comp_apply]
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (Polynomial F) K c]

      exact IsFractionRing.injective (Polynomial F) K
        ((algebraMap K E).injective (by rw [← hval p, ← hval q, hpq]))
    have hoff : ∀ j : Fin n, domE j ≠ ξ := fun j heq => by
      have hP : Polynomial.C (dom j) = Polynomial.X :=
        IsFractionRing.injective (Polynomial F) K ((algebraMap K E).injective heq)
      have := congrArg Polynomial.natDegree hP; simp at this
    have hbin_E : ∀ i : ℕ, 2 < i → i < k → (i.choose 2 : E) ≠ 0 := fun i h1 h2 h0 =>
      (hbin i (by omega) h2).2 (φ.injective (by simpa using h0))
    let T := S2sing.image (Polynomial.map φ)
    let stratQ : Fin (c2 - 1) → DifferentialPolynomial F 2 :=
      fun i => iterPDeriv (some (Fin.last 2)) (i.val + 1) R2
    let sel : Fin (c2 - 1) → DifferentialPolynomial F 2 :=
      fun i => iterPDeriv (some (Fin.last 2)) (i.val + 2) R2
    let J := T.image (polynomialJet (d := 2) ξ)
    have hJ_card : J.card = S2sing.card := by
      rw [← card_image_of_injective S2sing (Polynomial.map_injective φ φ.injective)]
      refine card_image_of_injOn fun P1 hP1 P2 hP2 heq => ?_
      obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hP1
      obtain ⟨p2, hp2, rfl⟩ := mem_image.mp hP2
      have hex_i : ∃ i : Fin (c2 - 1), differentialSpecialization (sel i) p1 ≠ 0 := by
        refine ⟨⟨c2 - 2, by omega⟩, ?_⟩
        dsimp only [sel]; rw [show c2 - 2 + 2 = c2 by omega, iterPDeriv_top (Fin.last 2) R2]
        change differentialSpecializationHom p1
          (C (c2.factorial : F) * topCoeff (Fin.last 2) R2) ≠ 0
        rw [map_mul, show differentialSpecializationHom p1 (C (c2.factorial : F)) =
          Polynomial.C (c2.factorial : F) from aeval_C _ _]
        exact mul_ne_zero (by
          intro h0; have hfz : (c2.factorial : F) = 0 := by
            simpa using congrArg (fun r : Polynomial F => r.coeff 0) h0
          have hfac : ∀ m : ℕ, m ≤ v0 → (m.factorial : F) ≠ 0 := fun m => by
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
              exact mul_ne_zero (hchar _ (by omega) hm) (ihm (by omega))
          exact hfac c2 hc2_le hfz) (mem_filter.mp hp1).2.2.2
      let cands := univ.filter fun i : Fin (c2 - 1) => differentialSpecialization (sel i) p1 ≠ 0
      let i0 := cands.min' (by obtain ⟨i, hi⟩ := hex_i; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
      have hi0_nz : differentialSpecialization (sel i0) p1 ≠ 0 :=
        (mem_filter.mp (min'_mem cands _)).2
      have hsol1 : differentialSpecialization (stratQ i0) p1 = 0 := by
        by_cases hz : i0.val = 0
        · dsimp only [stratQ]; rw [hz]; exact (mem_filter.mp hp1).2.2.1
        · let j : Fin (c2 - 1) :=
            ⟨i0.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
              (Nat.le_of_lt i0.isLt)⟩
          have hlt : j < i0 := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
          have heqj : sel j = stratQ i0 := by
            dsimp only [sel, stratQ, j]; rw [show i0.val - 1 + 2 = i0.val + 1 by omega]
          by_contra hne; rw [← heqj] at hne
          exact not_le_of_gt hlt (min'_le cands j (mem_filter.mpr ⟨mem_univ _, hne⟩))
      have hsol2 : differentialSpecialization (stratQ i0) p2 = 0 := by
        by_cases hz : i0.val = 0
        · dsimp only [stratQ]; rw [hz]; exact (mem_filter.mp hp2).2.2.1
        · let j : Fin (c2 - 1) :=
            ⟨i0.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
              (Nat.le_of_lt i0.isLt)⟩
          have hlt : j < i0 := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
          have heqj : sel j = stratQ i0 := by
            dsimp only [sel, stratQ, j]; rw [show i0.val - 1 + 2 = i0.val + 1 by omega]
          have hj1 : differentialSpecialization (sel j) p1 = 0 := by
            by_contra hne
            exact not_le_of_gt hlt (min'_le cands j (mem_filter.mpr ⟨mem_univ _, hne⟩))
          have h1 : jetEvaluation (MvPolynomial.map φ (sel j)) ξ
              (polynomialJet ξ (p1.map φ)) = 0 := by
            rw [← eval_differentialSpecialization, ← map_differentialSpecialization, hj1,
              Polynomial.map_zero, Polynomial.eval_zero]
          rw [heq, ← eval_differentialSpecialization, ← map_differentialSpecialization] at h1
          have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
            induction r using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial m c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
          rw [hval] at h1
          rw [← heqj]; exact hevξ_inj (h1.trans (map_zero evξ).symm)
      have hsep1 : jetEvaluation (separant (MvPolynomial.map φ (stratQ i0)) (Fin.last 2)) ξ
          (polynomialJet ξ (p1.map φ)) ≠ 0 := by
        rw [show separant (MvPolynomial.map φ (stratQ i0)) (Fin.last 2) =
          MvPolynomial.map φ (sel i0) by
            rw [← map_separant]; dsimp only [stratQ, sel, separant]; rfl,
          ← eval_differentialSpecialization, ← map_differentialSpecialization]
        have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
        rw [hval]
        exact fun h0 => hi0_nz (hevξ_inj (h0.trans (map_zero evξ).symm))
      exact congrArg (Polynomial.map φ) (Polynomial.map_injective φ φ.injective
        (eq_of_jet_eq_regular ξ (MvPolynomial.map φ (stratQ i0)) k hbin_E
          ((Polynomial.degree_map_le).trans_lt (hS p1 (mem_filter.mp hp1).1).1)
          ((Polynomial.degree_map_le).trans_lt (hS p2 (mem_filter.mp hp2).1).1)
          (by rw [← map_differentialSpecialization, hsol1, Polynomial.map_zero])
          (by rw [← map_differentialSpecialization, hsol2, Polynomial.map_zero])
          hsep1 heq))
    let fp := initialJetEquation ξ (MvPolynomial.map φ R2)
    let gp := initialJetEquation ξ (MvPolynomial.map φ (separant R2 (Fin.last 2)))
    let sp : Fin (c2 - 1) → MvPolynomial (Fin 3) E :=
      fun i => initialJetEquation ξ (MvPolynomial.map φ (sel i))
    let hex_p : ∀ x ∈ J, ∃ p ∈ T, polynomialJet (d := 2) ξ p = x := fun _ h => mem_image.mp h
    choose! p hp_mem hp_jet using hex_p
    let rel := fun (x : Fin 3 → E) j => (p x).eval (domE j) = yE j
    have hfp_ne : fp ≠ 0 := by
      intro h0
      have heq : fp = MvPolynomial.map evξ (toPolyMvGen R2) :=
        initialJetEquation_eq_map_evξ_gen φ ξ R2
      rw [heq] at h0
      exact hR2_ne (fromPolyMv_toPolyMvGen R2 ▸
        ((MvPolynomial.map_injective evξ hevξ_inj (h0.trans (map_zero _).symm)) ▸ map_zero _))
    have hproper : ∀ P ∈ (Ideal.span {fp}).minimalPrimes, gp ∉ P := by
      intro P hP hgp
      obtain ⟨q, hq_irr, hq_fp, hP_eq⟩ := eq_span_irred_of_minimalPrime hfp_ne hP
      rw [hP_eq, Ideal.mem_span_singleton] at hgp
      rw [show fp = MvPolynomial.map evξ (toPolyMvGen R2) from
            initialJetEquation_eq_map_evξ_gen φ ξ R2] at hq_fp
      rw [show gp = MvPolynomial.map evξ (toPolyMvGen (separant R2 (Fin.last 2))) from
            initialJetEquation_eq_map_evξ_gen φ ξ _] at hgp
      have hevξ_eq : evξ = (algebraMap K E).comp (algebraMap (Polynomial F) K) := by
        apply Polynomial.ringHom_ext
        · intro c; simp only [evξ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            RingHom.comp_apply, φ]
          exact congrArg (algebraMap K E) (IsScalarTower.algebraMap_apply F (Polynomial F) K c)
        · simp [evξ, ξ, φ]
      rw [hevξ_eq, ← MvPolynomial.map_map] at hq_fp hgp
      exact hq_irr.not_isUnit (coprime_pair_map (algebraMap K E)
        (coprime_toPolyMvGen_imp R2 (separant R2 (Fin.last 2)) hcop2) q hq_fp hgp)
    have hbd := StratifiedPolarIncidence.proper_pair_card_le rel
      (PinnedJetCuts.rate_one_le (by omega) hkA hAn v0) sp
      (E := v0)
      (fun i => (totalDegree_initialJetEquation_le ξ _).trans (by
        rw [jetTotalDegree_map_eq φ.injective]
        exact (jetTotalDegree_iterPDeriv_le _ _ R2).trans hR2_deg_le))
      J fp gp hfp_ne hproper
      (fun x hx => by
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
        rw [← hp_jet x hx, ← hpx]
        exact aeval_initialJetEquation_polynomialJet ξ _ _
          (by rw [diffSpec_map, (mem_filter.mp hp0).2.1, Polynomial.map_zero]))
      (fun x hx => by
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
        rw [← hp_jet x hx, ← hpx]
        exact aeval_initialJetEquation_polynomialJet ξ _ _
          (by rw [diffSpec_map, (mem_filter.mp hp0).2.2.1, Polynomial.map_zero]))
      (fun x hx => by
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
        refine ⟨⟨c2 - 2, by omega⟩, ?_⟩
        rw [← hp_jet x hx, ← hpx, aeval_initialJetEquation, ← eval_differentialSpecialization]
        dsimp only [sp, sel]; rw [show c2 - 2 + 2 = c2 by omega, iterPDeriv_top (Fin.last 2) R2,
          diffSpec_map]
        have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
        rw [hval, diffSpec_mul, diffSpec_C]
        exact fun h0 => by
          rcases mul_eq_zero.mp (hevξ_inj (h0.trans (map_zero evξ).symm)) with hc | hl
          · have hfz : (c2.factorial : F) = 0 := by
              simpa [c2, Fin.last] using congrArg (fun r : Polynomial F => r.coeff 0) hc
            have hfac : ∀ m : ℕ, m ≤ v0 → (m.factorial : F) ≠ 0 := fun m => by
              induction m with
              | zero => intro _; simp
              | succ m ihm =>
                intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
                exact mul_ne_zero (hchar _ (by omega) hm) (ihm (by omega))
            exact hfac c2 hc2_le hfz
          · exact (mem_filter.mp hp0).2.2.2 hl)
      (fun x hx => by
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
        refine (hS p0 (mem_filter.mp hp0).1).2.2.trans ?_
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun j hj => by
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
          change (p x).eval (φ (dom j)) = φ (y j)
          rw [← hpx, Polynomial.eval_map_apply, hj]) (Set.toFinite _))
      (fun i Tsub hTsub hst hbig => by
        refine PinnedJetCuts.local_tests ξ (MvPolynomial.map φ (stratQ i))
          (by rw [jetTotalDegree_map_eq φ.injective]
              exact (jetTotalDegree_iterPDeriv_le _ _ R2).trans hR2_deg_le)
          domE yE hoff hkA hAn hbin_E p Tsub ?_
          (by exact_mod_cast (PinnedJetCuts.rate_one_le (by omega) hkA hAn v0).trans_lt hbig)
        intro x hx; have hxJ := hTsub hx
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hxJ)
        have hsol : differentialSpecialization (stratQ i) p0 = 0 := by
          by_cases hz : i.val = 0
          · dsimp only [stratQ]; rw [hz]; exact (mem_filter.mp hp0).2.2.1
          · let j : Fin (c2 - 1) := ⟨i.val - 1, Nat.lt_of_lt_of_le
              (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos) (Nat.le_of_lt i.isLt)⟩
            have hlt : j < i := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
            have heqj : sel j = stratQ i := by
              dsimp only [sel, stratQ, j]; rw [show i.val - 1 + 2 = i.val + 1 by omega]
            have hz' := (hst x hx).1 j hlt
            rw [← hp_jet x hxJ, ← hpx, aeval_initialJetEquation,
              ← eval_differentialSpecialization, diffSpec_map] at hz'
            have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
              induction r using Polynomial.induction_on' with
              | add a b ha hb => simp [map_add, ha, hb]
              | monomial m c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
            rw [hval] at hz'
            rw [← heqj]; exact hevξ_inj (hz'.trans (map_zero evξ).symm)
        refine ⟨hp_jet x hxJ,
          hpx ▸ (Polynomial.degree_map_le).trans_lt (hS p0 (mem_filter.mp hp0).1).1,
          hpx ▸ by rw [diffSpec_map, hsol, Polynomial.map_zero], ?_⟩
        have hsep_eq : separant (MvPolynomial.map φ (stratQ i)) (Fin.last 2) =
            MvPolynomial.map φ (sel i) := by
          rw [← map_separant]; dsimp [stratQ, sel, separant]; rfl
        have h2 := (hst x hx).2
        dsimp only [sp] at h2
        rw [hsep_eq, ← aeval_initialJetEquation]
        exact h2)
    rw [hJ_card, Nat.card_fin, show (3 : ℕ) - 2 = 1 from rfl] at hbd
    have hfp_deg : fp.totalDegree ≤ v0 := (totalDegree_initialJetEquation_le ξ _).trans (by
      rw [jetTotalDegree_map_eq φ.injective]; exact hR2_deg_le)
    have hgp_deg : gp.totalDegree ≤ v0 := (totalDegree_initialJetEquation_le ξ _).trans (by
      rw [jetTotalDegree_map_eq φ.injective]
      exact (weightedTotalDegree_pderiv_le_sub jetDegreeWeight _ R2).trans
        ((Nat.sub_le _ _).trans hR2_deg_le))
    have hpr : StratifiedPolarIncidence.price (PinnedJetCuts.rate n A k v0) v0 1 =
        PinnedJetCuts.rate n A k v0 + v0 := by simp [StratifiedPolarIncidence.price]
    rw [hpr] at hbd
    have hadd : PinnedJetCuts.rate n A k v0 + (v0 : ℚ) ≤ B0 * rho + (v0 : ℚ) := by linarith
    have hfg : (fp.totalDegree : ℚ) * (gp.totalDegree : ℚ) ≤ (v0 : ℚ) * (v0 : ℚ) :=
      mul_le_mul (Nat.cast_le.mpr hfp_deg) (Nat.cast_le.mpr hgp_deg)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (S2sing.card : ℚ)
        ≤ (fp.totalDegree : ℚ) * (gp.totalDegree : ℚ) * (PinnedJetCuts.rate n A k v0 + v0) := hbd
      _ ≤ (v0 : ℚ) * (v0 : ℚ) * (B0 * rho + v0) :=
          mul_le_mul hfg hadd
            (add_nonneg (zero_le_one.trans (PinnedJetCuts.rate_one_le (by omega) hkA hAn v0))
              (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (v0 : ℚ) ^ 2 * (B0 * rho) + (v0 : ℚ) ^ 3 := by ring
  have hS1_le : (S1.card : ℚ) ≤ (v0 : ℚ) * ((v0 : ℚ) + 1) * (B0 * rho) := by
    have hR1_deg0 : jetDegree R1 (Fin.last 2) = 0 := Nat.eq_zero_of_le_zero (by
      calc jetDegree R1 (Fin.last 2)
          ≤ ∑ g ∈ fs1, jetDegree g (Fin.last 2) :=
            jetDegree_prod_le (Fin.last 2) fs1 id
        _ = 0 := sum_eq_zero fun g hg => (mem_filter.mp hg).2)
    have hR1_ne_tot : R1tot ≠ 0 := mul_ne_zero
      (dropTop_ne_zero hR1_ne hR1_deg0)
      (dropTop_ne_zero hlc2_ne (topCoeff_jetDegree_eq_zero (Fin.last 2) R2))
    have hR1_deg_tot : jetTotalDegree R1tot ≤ v0 := by
      calc jetTotalDegree R1tot ≤ jetTotalDegree (dropTop R1) + jetTotalDegree (dropTop lc2) :=
            weightedTotalDegree_mul_le jetDegreeWeight (dropTop R1) (dropTop lc2)
        _ ≤ jetTotalDegree R1 + jetTotalDegree R2 :=
            Nat.add_le_add (jetTotalDegree_dropTop_le R1)
              ((jetTotalDegree_dropTop_le lc2).trans (topCoeff_jetTotalDegree_le _ _))
        _ ≤ v0 := by omega
    obtain ⟨gs, hgs_irr, _, hgs_na, hgs_dvd, _, hgs_rep⟩ := exists_sqfree_radical hR1_ne_tot
    let gs1 := gs.filter fun g => 0 < jetDegree g (Fin.last 1)
    let gs0 := gs.filter fun g => jetDegree g (Fin.last 1) = 0
    let f1 : DifferentialPolynomial F 1 := ∏ g ∈ gs1, g
    let f0 : DifferentialPolynomial F 1 := ∏ g ∈ gs0, g
    have hgdj : Disjoint gs1 gs0 :=
      Finset.disjoint_left.mpr fun g h1 h2 => (mem_filter.mp h1).2.ne' (mem_filter.mp h2).2
    have hgun : gs1 ∪ gs0 = gs := by
      ext g; simp only [mem_union, gs1, gs0, mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1), fun h =>
        if hd : 0 < jetDegree g (Fin.last 1) then Or.inl ⟨h, hd⟩ else Or.inr ⟨h, by omega⟩⟩
    have hf1_ne : f1 ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
      (hgs_irr g (mem_filter.mp hg).1).ne_zero
    have hf0_ne : f0 ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
      (hgs_irr g (mem_filter.mp hg).1).ne_zero
    have hf10_deg : jetTotalDegree f1 + jetTotalDegree f0 ≤ v0 := by
      have htot : (∑ g ∈ gs1, jetTotalDegree g) + (∑ g ∈ gs0, jetTotalDegree g) ≤ v0 := by
        rw [← sum_union hgdj, hgun]
        exact (sum_weightedTotalDegree_le_of_prod_dvd
          jetDegreeWeight gs id hR1_ne_tot hgs_dvd).trans
          hR1_deg_tot
      exact (Nat.add_le_add (weightedTotalDegree_prod_le jetDegreeWeight gs1 id)
        (weightedTotalDegree_prod_le jetDegreeWeight gs0 id)).trans htot
    let lc1 : DifferentialPolynomial F 1 := topCoeff (Fin.last 1) f1
    have hlc1_ne : lc1 ≠ 0 := topCoeff_ne_zero (Fin.last 1) hf1_ne
    let A0 := S1.filter fun P => differentialSpecialization (dropTop f0) P = 0
    let Alc := S1.filter fun P => differentialSpecialization (dropTop lc1) P = 0
    let Areg := S1.filter fun P => differentialSpecialization f1 P = 0 ∧
      differentialSpecialization (separant f1 (Fin.last 1)) P ≠ 0
    let Asing := S1.filter fun P => differentialSpecialization f1 P = 0 ∧
      differentialSpecialization (separant f1 (Fin.last 1)) P = 0 ∧
      differentialSpecialization lc1 P ≠ 0
    have hA_cov : S1 ⊆ A0 ∪ Alc ∪ Areg ∪ Asing := by
      intro P hP
      by_cases h0 : differentialSpecialization (dropTop f0) P = 0
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hP, h0⟩)))
      · by_cases hl : differentialSpecialization (dropTop lc1) P = 0
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hP, hl⟩)))
        · have hf1_z : differentialSpecialization f1 P = 0 := by
            have hf0_nz : differentialSpecialization f0 P ≠ 0 := fun hz => h0 (by
              rw [dropTop_spec (Nat.eq_zero_of_le_zero (by
                calc jetDegree f0 (Fin.last 1) ≤ ∑ g ∈ gs0, jetDegree g (Fin.last 1) :=
                      jetDegree_prod_le (Fin.last 1) gs0 id
                  _ = 0 := sum_eq_zero fun g hg => (mem_filter.mp hg).2)) P, hz])
            obtain ⟨uu, huu⟩ := UniqueFactorizationMonoid.factors_prod hR1_ne_tot
            have hpr :
                differentialSpecialization (UniqueFactorizationMonoid.factors R1tot).prod P =
                  0 := by
              have hz1 := (mem_filter.mp hP).2; rw [← huu, diffSpec_mul] at hz1
              exact (mul_eq_zero.mp hz1).resolve_right fun h =>
                (uu.isUnit.map (differentialSpecializationHom P)).ne_zero h
            have hgo : ∀ m : Multiset (DifferentialPolynomial F 1),
                differentialSpecialization m.prod P = 0 →
                ∃ p ∈ m, differentialSpecialization p P = 0 := fun m => by
              induction m using Multiset.induction_on with
              | empty =>
                intro h; rw [Multiset.prod_zero, diffSpec_one] at h; exact absurd h one_ne_zero
              | cons a s ih => intro h; rw [Multiset.prod_cons, diffSpec_mul] at h
                               rcases mul_eq_zero.mp h with ha | hs
                               · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
                               · obtain ⟨p, hp, hpp⟩ := ih hs
                                 exact ⟨p, Multiset.mem_cons_of_mem hp, hpp⟩
            obtain ⟨q, hq, hqp⟩ := hgo _ hpr
            obtain ⟨g, hg, v', hv'⟩ :=
              hgs_rep q (UniqueFactorizationMonoid.irreducible_of_factor q hq)
              (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
            have hgp : differentialSpecialization g P = 0 := by
              rw [← hv', diffSpec_mul, hqp, zero_mul]
            rw [← hgun] at hg
            rcases mem_union.mp hg with hg1 | hg0
            · obtain ⟨w, hw⟩ := dvd_prod_of_mem id hg1
              change differentialSpecialization (∏ i ∈ gs1, id i) P = 0
              rw [hw, diffSpec_mul]; dsimp only [id]; rw [hgp, zero_mul]
            · exfalso; apply hf0_nz; obtain ⟨w, hw⟩ := dvd_prod_of_mem id hg0
              change differentialSpecialization (∏ i ∈ gs0, id i) P = 0
              rw [hw, diffSpec_mul]; dsimp only [id]; rw [hgp, zero_mul]
          by_cases hsp : differentialSpecialization (separant f1 (Fin.last 1)) P = 0
          · have hl' : differentialSpecialization lc1 P ≠ 0 := fun hz => hl (by
              rw [dropTop_spec (topCoeff_jetDegree_eq_zero (Fin.last 1) f1) P, hz])
            exact mem_union_right _ (mem_filter.mpr ⟨hP, hf1_z, hsp, hl'⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hP, hf1_z, hsp⟩))
    have hA0 : (A0.card : ℚ) ≤ (jetTotalDegree f0 : ℚ) := by
      have hf0_d : jetDegree f0 (Fin.last 1) = 0 := Nat.eq_zero_of_le_zero (by
        calc jetDegree f0 (Fin.last 1) ≤ ∑ g ∈ gs0, jetDegree g (Fin.last 1) :=
              jetDegree_prod_le (Fin.last 1) gs0 id
          _ = 0 := sum_eq_zero fun g hg => (mem_filter.mp hg).2)
      have h := RecursiveResultantLists.order_zero_card (dropTop f0) (dropTop_ne_zero hf0_ne hf0_d)
        A0 (fun P hP => (mem_filter.mp hP).2)
      exact_mod_cast h.trans (jetTotalDegree_dropTop_le f0)
    have hAlc : (Alc.card : ℚ) ≤ (jetTotalDegree f1 : ℚ) := by
      have h := RecursiveResultantLists.order_zero_card (dropTop lc1)
        (dropTop_ne_zero hlc1_ne (topCoeff_jetDegree_eq_zero (Fin.last 1) f1))
        Alc (fun P hP => (mem_filter.mp hP).2)
      exact_mod_cast
        h.trans ((jetTotalDegree_dropTop_le lc1).trans (topCoeff_jetTotalDegree_le _ _))
    have hAreg : (Areg.card : ℚ) ≤ (jetTotalDegree f1 : ℚ) * (B0 * rho) := by
      have h := PinnedJetCuts.regular f1 (by omega : jetTotalDegree f1 ≤ v0) dom y
        (by omega) hkA hAn (fun i h1 hik => (hbin i (by omega) hik).1) Areg
        (fun P hP => (mem_filter.mp hP).2.2)
        (fun P hP => ⟨(mem_filter.mp hP).2.1, (hS P (mem_filter.mp (mem_filter.mp hP).1).1).1,
          (hS P (mem_filter.mp (mem_filter.mp hP).1).1).2.2⟩)
      rw [pow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left hB0_rate (Nat.cast_nonneg _))
    have hAsing : (Asing.card : ℚ) ≤ (jetTotalDegree f1 : ℚ) * (jetTotalDegree f1 : ℚ) := by
      by_cases hAe : Asing = ∅
      · rw [hAe, card_empty]; simp; positivity
      have hf1_sq : Squarefree f1 :=
        squarefree_prod_toFinset_factors
          (fun g hg => hgs_irr g (mem_filter.mp hg).1)
          (fun g1 h1 g2 h2 hne hd => hne (hgs_na g1 (mem_filter.mp h1).1 g2 (mem_filter.mp h2).1
            ((hgs_irr g1 (mem_filter.mp h1).1).associated_of_dvd
              (hgs_irr g2 (mem_filter.mp h2).1) hd)))
      have hcop1 : ∀ q : DifferentialPolynomial F 1,
          q ∣ f1 → q ∣ separant f1 (Fin.last 1) → IsUnit q :=
        coprime_pderiv_of_squarefree (some (Fin.last 1)) hf1_sq
          (fun g hgi hgf => by
            have hdvdR : g ∣ R1tot := hgf.trans (by
              have : f1 * f0 ∣ R1tot := by
                rw [show f1 * f0 = ∏ g ∈ gs, g by rw [← hgun, prod_union hgdj]]; exact hgs_dvd
              exact (dvd_mul_right f1 f0).trans this)
            obtain ⟨g', hg', hass⟩ := hgs_rep g hgi hdvdR
            have hg1 : g' ∈ gs1 := by
              by_contra hng
              have hg0 : g' ∈ gs0 := by
                rw [← hgun] at hg'; exact (mem_union.mp hg').resolve_left hng
              have hgd : g' ∣ f1 := by
                obtain ⟨u, hu⟩ := hass
                exact dvd_trans ⟨((u⁻¹ : (DifferentialPolynomial F 1)ˣ) :
                  DifferentialPolynomial F 1),
                  by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hgf
              have hgi' := hgs_irr g' (mem_filter.mp hg0).1
              obtain ⟨h', hh', hgh'⟩ := hgi'.prime.exists_mem_finset_dvd hgd
              exact hng (hgs_na g' (mem_filter.mp hg0).1 h' (mem_filter.mp hh').1
                (hgi'.associated_of_dvd (hgs_irr h' (mem_filter.mp hh').1) hgh') ▸ hh')
            have hdg : jetDegree g (Fin.last 1) = jetDegree g' (Fin.last 1) := by
              obtain ⟨u, hu⟩ := hass
              change degreeOf (some (Fin.last 1)) g = degreeOf (some (Fin.last 1)) g'
              rw [← hu, degreeOf_mul_eq_of_ne_zero (some (Fin.last 1)) hgi.ne_zero u.isUnit.ne_zero,
                show degreeOf (some (Fin.last 1)) (u : DifferentialPolynomial F 1) = 0 from
                  Nat.eq_zero_of_le_zero (by
                    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u.isUnit
                    have hv0 : v ≠ 0 := fun h0 => by
                      rw [h0, mul_zero] at hv; exact one_ne_zero hv.symm
                    have hmul := degreeOf_mul_eq_of_ne_zero (some (Fin.last 1))
                      (u.isUnit.ne_zero : (u : DifferentialPolynomial F 1) ≠ 0) hv0
                    rw [hv] at hmul
                    have h1 : degreeOf (some (Fin.last 1)) (1 : DifferentialPolynomial F 1) = 0 :=
                      by simp [degreeOf_eq_sup]
                    omega), add_zero]
            change 0 < jetDegree g (Fin.last 1); rw [hdg]; exact (mem_filter.mp hg1).2)
          (fun g hgf hpos => hchar _ hpos ((jetDegree_le_total g _).trans
            ((weightedTotalDegree_le_of_dvd jetDegreeWeight hgf hf1_ne).trans
              (show jetTotalDegree f1 ≤ v0 by omega))))
      let K := RatFunc F; let E := AlgebraicClosure K
      let φ : F →+* E := (algebraMap K E).comp (algebraMap F K)
      let ξ : E := algebraMap K E (algebraMap (Polynomial F) K Polynomial.X)
      let evξ : Polynomial F →+* E := Polynomial.eval₂RingHom φ ξ
      have hevξ_inj : Function.Injective evξ := fun p q hpq => by
        have hval : ∀ r : Polynomial F, evξ r = algebraMap K E (algebraMap (Polynomial F) K r) := by
          intro r; induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [evξ, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, Polynomial.eval₂_X, ξ, φ, RingHom.comp_apply]
          rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F (Polynomial F) K c]

        exact IsFractionRing.injective (Polynomial F) K
          ((algebraMap K E).injective (by rw [← hval p, ← hval q, hpq]))
      let c1 := jetDegree f1 (Fin.last 1)
      have hc1_ge2 : 2 ≤ c1 := by
        by_contra hlt; push Not at hlt
        obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
        by_cases hc0 : c1 = 0
        · have hne : gs1.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => by
            have h1 : f1 = 1 := by simp [f1, h0]
            have hz := (mem_filter.mp hP).2.1
            rw [h1] at hz; simp only [differentialSpecialization, map_one] at hz
            exact one_ne_zero hz
          obtain ⟨g, hg⟩ := hne
          have hpos := (mem_filter.mp hg).2
          have hle := degreeOf_le_of_dvd (some (Fin.last 1)) (dvd_prod_of_mem id hg) hf1_ne
          change jetDegree g (Fin.last 1) ≤ c1 at hle
          omega
        · have hc1 : c1 = 1 := by omega
          have heq := iterPDeriv_top (Fin.last 1) f1
          change iterPDeriv (some (Fin.last 1)) c1 f1 = C (c1.factorial : F) * lc1 at heq
          rw [hc1] at heq
          have hsep_eq : separant f1 (Fin.last 1) = lc1 := by
            simpa [iterPDeriv, separant] using heq
          exact (mem_filter.mp hP).2.2.2 (hsep_eq ▸ (mem_filter.mp hP).2.2.1)
      have hc1_le : c1 ≤ v0 := (jetDegree_le_total f1 _).trans (by omega)
      let T := Asing.image (Polynomial.map φ)
      let J := T.image (polynomialJet (d := 1) ξ)
      have hJ_card : J.card = Asing.card := by
        rw [← card_image_of_injective Asing (Polynomial.map_injective φ φ.injective)]
        refine card_image_of_injOn fun P1 hP1 P2 hP2 heq => ?_
        obtain ⟨p1, hp1, rfl⟩ := mem_image.mp hP1
        obtain ⟨p2, hp2, rfl⟩ := mem_image.mp hP2
        let stratQ : Fin (c1 - 1) → DifferentialPolynomial F 1 :=
          fun i => iterPDeriv (some (Fin.last 1)) (i.val + 1) f1
        let sel : Fin (c1 - 1) → DifferentialPolynomial F 1 :=
          fun i => iterPDeriv (some (Fin.last 1)) (i.val + 2) f1
        have hbin_E : ∀ i : ℕ, 1 < i → i < k → (i.choose 1 : E) ≠ 0 := fun i h1 h2 h0 =>
          (hbin i (by omega) h2).1 (φ.injective (by simpa using h0))
        have hval : ∀ r : Polynomial F, (r.map φ).eval ξ = evξ r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial m c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [evξ, map_mul, map_pow]
        have hex_i : ∃ i : Fin (c1 - 1), differentialSpecialization (sel i) p1 ≠ 0 := by
          refine ⟨⟨c1 - 2, by omega⟩, ?_⟩
          dsimp only [sel]; rw [show c1 - 2 + 2 = c1 by omega, iterPDeriv_top (Fin.last 1) f1]
          change differentialSpecializationHom p1
            (C (c1.factorial : F) * topCoeff (Fin.last 1) f1) ≠ 0
          rw [map_mul, show differentialSpecializationHom p1 (C (c1.factorial : F)) =
            Polynomial.C (c1.factorial : F) from aeval_C _ _]
          exact mul_ne_zero (by
            intro h0
            have : (c1.factorial : F) = 0 := by
              simpa using congrArg (fun r : Polynomial F => r.coeff 0) h0
            have hfac : ∀ m : ℕ, m ≤ v0 → (m.factorial : F) ≠ 0 := fun m => by
              induction m with
              | zero => intro _; simp
              | succ m ihm => intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
                              exact mul_ne_zero (hchar _ (by omega) hm) (ihm (by omega))
            exact hfac c1 hc1_le this) (mem_filter.mp hp1).2.2.2
        let cands := univ.filter fun i : Fin (c1 - 1) => differentialSpecialization (sel i) p1 ≠ 0
        let i0 := cands.min'
          (by obtain ⟨i, hi⟩ := hex_i; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
        have hi0_nz : differentialSpecialization (sel i0) p1 ≠ 0 :=
          (mem_filter.mp (min'_mem cands _)).2
        have hsol1 : differentialSpecialization (stratQ i0) p1 = 0 := by
          by_cases hz : i0.val = 0
          · dsimp only [stratQ]; rw [hz]; exact (mem_filter.mp hp1).2.2.1
          · let j : Fin (c1 - 1) :=
              ⟨i0.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
                (Nat.le_of_lt i0.isLt)⟩
            have hlt : j < i0 := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
            have heqj : sel j = stratQ i0 := by
              dsimp only [sel, stratQ, j]; rw [show i0.val - 1 + 2 = i0.val + 1 by omega]
            by_contra hne; rw [← heqj] at hne
            exact not_le_of_gt hlt (min'_le cands j (mem_filter.mpr ⟨mem_univ _, hne⟩))
        have hsol2 : differentialSpecialization (stratQ i0) p2 = 0 := by
          by_cases hz : i0.val = 0
          · dsimp only [stratQ]; rw [hz]; exact (mem_filter.mp hp2).2.2.1
          · let j : Fin (c1 - 1) :=
              ⟨i0.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
                (Nat.le_of_lt i0.isLt)⟩
            have hlt : j < i0 := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
            have heqj : sel j = stratQ i0 := by
              dsimp only [sel, stratQ, j]; rw [show i0.val - 1 + 2 = i0.val + 1 by omega]
            have hj1 : differentialSpecialization (sel j) p1 = 0 := by
              by_contra hne
              exact not_le_of_gt hlt (min'_le cands j (mem_filter.mpr ⟨mem_univ _, hne⟩))
            have h1 : jetEvaluation (MvPolynomial.map φ (sel j)) ξ
                (polynomialJet ξ (p1.map φ)) = 0 := by
              rw [← eval_differentialSpecialization, ← map_differentialSpecialization, hj1,
                Polynomial.map_zero, Polynomial.eval_zero]
            rw [heq, ← eval_differentialSpecialization,
              ← map_differentialSpecialization, hval] at h1
            rw [← heqj]; exact hevξ_inj (h1.trans (map_zero evξ).symm)
        have hsep1 : jetEvaluation (separant (MvPolynomial.map φ (stratQ i0)) (Fin.last 1)) ξ
            (polynomialJet ξ (p1.map φ)) ≠ 0 := by
          rw [show separant (MvPolynomial.map φ (stratQ i0)) (Fin.last 1) =
            MvPolynomial.map φ (sel i0) by
              rw [← map_separant]; dsimp only [stratQ, sel, separant]; rfl,
            ← eval_differentialSpecialization, ← map_differentialSpecialization, hval]
          exact fun h0 => hi0_nz (hevξ_inj (h0.trans (map_zero evξ).symm))
        exact congrArg (Polynomial.map φ) (Polynomial.map_injective φ φ.injective
          (eq_of_jet_eq_regular ξ (MvPolynomial.map φ (stratQ i0)) k hbin_E
            ((Polynomial.degree_map_le).trans_lt (hS p1 (mem_filter.mp (mem_filter.mp hp1).1).1).1)
            ((Polynomial.degree_map_le).trans_lt (hS p2 (mem_filter.mp (mem_filter.mp hp2).1).1).1)
            (by rw [← map_differentialSpecialization, hsol1, Polynomial.map_zero])
            (by rw [← map_differentialSpecialization, hsol2, Polynomial.map_zero])
            hsep1 heq))
      let fp := initialJetEquation ξ (MvPolynomial.map φ f1)
      let gp := initialJetEquation ξ (MvPolynomial.map φ (separant f1 (Fin.last 1)))
      have hfp_ne : fp ≠ 0 := fun h0 => by
        rw [show fp = MvPolynomial.map evξ (toPolyMvGen f1) from
          initialJetEquation_eq_map_evξ_gen φ ξ f1] at h0
        exact hf1_ne (fromPolyMv_toPolyMvGen f1 ▸
          ((MvPolynomial.map_injective evξ hevξ_inj (h0.trans (map_zero _).symm)) ▸ map_zero _))
      have hproper : ∀ P ∈ (Ideal.span {fp}).minimalPrimes, gp ∉ P := fun P hP hgp => by
        obtain ⟨q, hq_irr, hq_fp, hP_eq⟩ := eq_span_irred_of_minimalPrime hfp_ne hP
        rw [hP_eq, Ideal.mem_span_singleton] at hgp
        rw [show fp = MvPolynomial.map evξ (toPolyMvGen f1) from
              initialJetEquation_eq_map_evξ_gen φ ξ f1] at hq_fp
        rw [show gp = MvPolynomial.map evξ (toPolyMvGen (separant f1 (Fin.last 1))) from
              initialJetEquation_eq_map_evξ_gen φ ξ _] at hgp
        have hevξ_eq : evξ = (algebraMap K E).comp (algebraMap (Polynomial F) K) := by
          apply Polynomial.ringHom_ext
          · intro c; simp only [evξ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
              RingHom.comp_apply, φ]
            exact congrArg (algebraMap K E) (IsScalarTower.algebraMap_apply F (Polynomial F) K c)
          · simp [evξ, ξ, φ]
        rw [hevξ_eq, ← MvPolynomial.map_map] at hq_fp hgp
        exact hq_irr.not_isUnit (coprime_pair_map (algebraMap K E)
          (coprime_toPolyMvGen_imp f1 (separant f1 (Fin.last 1)) hcop1) q hq_fp hgp)
      let hex_p : ∀ x ∈ J, ∃ p ∈ T, polynomialJet (d := 1) ξ p = x := fun _ h => mem_image.mp h
      choose! p hp_mem hp_jet using hex_p
      have hfpS : ∀ x ∈ J, aeval x fp = 0 := fun x hx => by
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
        rw [← hp_jet x hx, ← hpx]
        exact aeval_initialJetEquation_polynomialJet ξ _ _
          (by rw [← map_differentialSpecialization, (mem_filter.mp hp0).2.1, Polynomial.map_zero])
      have hgpS : ∀ x ∈ J, aeval x gp = 0 := fun x hx => by
        obtain ⟨p0, hp0, hpx⟩ := mem_image.mp (hp_mem x hx)
        rw [← hp_jet x hx, ← hpx]
        exact aeval_initialJetEquation_polynomialJet ξ _ _
          (by rw [← map_differentialSpecialization, (mem_filter.mp hp0).2.2.1, Polynomial.map_zero])
      have hbd : (J.card : ℚ) ≤ (fp.totalDegree : ℚ) * (gp.totalDegree : ℚ) := by
        have hb := ncard_inter_cut_le_of_retained_le (P := (⊥ : Ideal (MvPolynomial (Fin 2) E)))
          (1 : MvPolynomial (Fin 2) E) (f := fp) (by simpa only [Ideal.mem_bot] using hfp_ne)
          (le_refl fp.totalDegree) J (fun x _ => ⟨by simp, by simp⟩)
          (Nat.cast_nonneg gp.totalDegree)
          (fun P hP => by
            have hmin : P ∈ (Ideal.span {fp}).minimalPrimes := by
              simpa only [bot_sup_eq] using (Ideal.mem_retainedMinimalPrimes.mp hP).1
            have : P.IsPrime := hmin.isPrime
            have hd : (affineHilbertPolynomial P).natDegree = 1 := by
              have hdeg :=
                natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
                hfp_ne hmin
              rw [Nat.card_fin] at hdeg; omega
            have hb2 := ncard_inter_cut_le_of_retained_le (P := P)
              (1 : MvPolynomial (Fin 2) E) (f := gp) (hproper P hmin)
              (le_refl gp.totalDegree) (J.filter (· ∈ zeroLocus E P))
              (fun x hx => ⟨(mem_filter.mp hx).2, by simp⟩)
              (by norm_num : (0 : ℚ) ≤ 1)
              (fun Q hQ => by
                have hQmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
                have : Q.IsPrime := hQmin.isPrime
                have hdQ : (affineHilbertPolynomial Q).natDegree = 0 := by
                  have := principalCut_natDegree_affineHilbertPolynomial_add_one
                    (hproper P hmin) hQmin
                  omega
                have hfQ := finite_zeroLocus_and_ncard_le_affineDegree (K := E) Q hdQ
                have hc := Set.ncard_le_ncard
                  (show (↑(J.filter (· ∈ zeroLocus E P)) : Set (Fin 2 → E)) ∩ zeroLocus E Q ⊆
                    zeroLocus E Q from Set.inter_subset_right) hfQ.1
                simpa only [mul_one] using (Nat.cast_le.mpr hc).trans hfQ.2)
            have he2 : (↑(J.filter (· ∈ zeroLocus E P)) : Set (Fin 2 → E)) ∩
                {x | aeval x gp = 0} = (J : Set (Fin 2 → E)) ∩ zeroLocus E P := by
              ext x; simp only [Set.mem_inter_iff, mem_coe, mem_filter, Set.mem_ofPred_eq]
              exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, hgpS x h1⟩⟩
            simpa only [he2, mul_one, mul_comm (affineDegree P) (gp.totalDegree : ℚ)] using hb2)
        have he1 : (J : Set (Fin 2 → E)) ∩ {x | aeval x fp = 0} = (J : Set (Fin 2 → E)) :=
          Set.inter_eq_left.mpr (fun x hx => hfpS x hx)
        simpa only [he1, Set.ncard_coe_finset, affineDegree_bot, mul_one] using hb
      rw [hJ_card] at hbd
      have hfp_d : fp.totalDegree ≤ jetTotalDegree f1 :=
        (totalDegree_initialJetEquation_le ξ _).trans (by
        rw [jetTotalDegree_map_eq φ.injective])
      have hgp_d : gp.totalDegree ≤ jetTotalDegree f1 :=
        (totalDegree_initialJetEquation_le ξ _).trans (by
        rw [jetTotalDegree_map_eq φ.injective]
        exact (weightedTotalDegree_pderiv_le_sub jetDegreeWeight _ f1).trans (Nat.sub_le _ _))
      exact hbd.trans (mul_le_mul (Nat.cast_le.mpr hfp_d) (Nat.cast_le.mpr hgp_d)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hB0_ge2 : (2 : ℚ) ≤ B0 * rho := by
      have hrho : (1 : ℚ) ≤ rho := by
        dsimp [rho]
        exact (one_le_div (by exact_mod_cast (by omega : 0 < A) : (0 : ℚ) < A)).mpr
          (by exact_mod_cast hAn)
      have hb2 : (2 : ℚ) ≤ B0 := by
        dsimp [B0]
        have hpos : 0 < 2 * k * (v0 - 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact_mod_cast (by omega : 2 ≤ 1 + 2 * k * (v0 - 1))
      nlinarith
    calc (S1.card : ℚ)
        ≤ (A0.card : ℚ) + (Alc.card : ℚ) + (Areg.card : ℚ) + (Asing.card : ℚ) := by
            exact_mod_cast (card_le_card hA_cov).trans
              ((card_union_le _ _).trans (Nat.add_le_add_right
                ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      _ ≤ (jetTotalDegree f0 : ℚ) + (jetTotalDegree f1 : ℚ) +
          (jetTotalDegree f1 : ℚ) * (B0 * rho) +
          (jetTotalDegree f1 : ℚ) * (jetTotalDegree f1 : ℚ) := by linarith
      _ ≤ (v0 : ℚ) + (v0 : ℚ) * (B0 * rho) + (v0 : ℚ) * (v0 : ℚ) := by
          have hd : (jetTotalDegree f0 : ℚ) + (jetTotalDegree f1 : ℚ) ≤ v0 := by
            exact_mod_cast (by omega : jetTotalDegree f0 + jetTotalDegree f1 ≤ v0)
          have h1 : (jetTotalDegree f1 : ℚ) ≤ v0 :=
            by exact_mod_cast (by omega : jetTotalDegree f1 ≤ v0)
          nlinarith
      _ ≤ (v0 : ℚ) * ((v0 : ℚ) + 1) * (B0 * rho) := by
          have hv2 : (2 : ℚ) ≤ v0 := by exact_mod_cast hv0
          nlinarith
  calc (S.card : ℚ)
      ≤ ((S2reg ∪ S2sing ∪ S1).card : ℚ) := Nat.cast_le.mpr (card_le_card hS_cover)
    _ ≤ (S2reg.card : ℚ) + (S2sing.card : ℚ) + (S1.card : ℚ) := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (v0 : ℚ) * B0 ^ 2 * rho ^ 2 +
        ((v0 : ℚ) ^ 2 + (v0 : ℚ) * ((v0 : ℚ) + 1)) * B0 * rho +
        (v0 : ℚ) ^ 3 := by
        have hdeg2 : (jetTotalDegree R2 : ℚ) ≤ v0 :=
          by exact_mod_cast (by omega : jetTotalDegree R2 ≤ v0)
        have hreg' : (jetTotalDegree R2 : ℚ) * (B0 * rho) ^ 2 ≤ (v0 : ℚ) * B0 ^ 2 * rho ^ 2 := by
          calc (jetTotalDegree R2 : ℚ) * (B0 * rho) ^ 2
              ≤ (v0 : ℚ) * (B0 * rho) ^ 2 := mul_le_mul_of_nonneg_right hdeg2 (sq_nonneg _)
            _ = (v0 : ℚ) * B0 ^ 2 * rho ^ 2 := by ring
        linarith

private lemma exists_max_pow_factor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {Q G : R} {l : ℕ}
    (hQ_ne : Q ≠ 0) (hGirr : Irreducible G) (hnl : ¬ G ^ l ∣ Q) :
    ∃ r < l, ∃ QG : R, Q = G ^ r * QG ∧ ¬ G ∣ QG := by
  classical
  let cntG : R → ℕ :=
    fun X => ((UniqueFactorizationMonoid.factors X).filter fun x => Associated x G).card
  have hpow_of_le : ∀ (m : ℕ) (s : Multiset R),
      m ≤ (s.filter fun x => Associated x G).card → G ^ m ∣ s.prod := by
    intro m s; induction s using Multiset.induction_on generalizing m with
    | empty => intro hm; simp at hm; subst hm; simp
    | cons a s ih =>
      intro hm; rw [Multiset.prod_cons]
      by_cases ha : Associated a G
      · rw [Multiset.filter_cons_of_pos (p := fun x => Associated x G) s ha,
          Multiset.card_cons] at hm
        cases m with
        | zero => simp
        | succ m =>
          rw [pow_succ']
          exact mul_dvd_mul ha.symm.dvd (ih m (by omega))
      · rw [Multiset.filter_cons_of_neg (p := fun x => Associated x G) s ha] at hm
        exact dvd_trans (ih m hm) (dvd_mul_left _ _)
  have hrel_cnt : ∀ s t : Multiset R,
      Multiset.Rel Associated s t →
      (s.filter fun x => Associated x G).card = (t.filter fun x => Associated x G).card := by
    intro s t hr; induction hr with
    | zero => rfl
    | @cons a b sa tb hab _ ih =>
      by_cases ha : Associated a G
      · have hb : Associated b G := hab.symm.trans ha
        rw [Multiset.filter_cons_of_pos (p := fun x => Associated x G) sa ha,
          Multiset.filter_cons_of_pos (p := fun x => Associated x G) tb hb,
          Multiset.card_cons, Multiset.card_cons, ih]
      · have hb : ¬ Associated b G := fun h => ha (hab.trans h)
        rw [Multiset.filter_cons_of_neg (p := fun x => Associated x G) sa ha,
          Multiset.filter_cons_of_neg (p := fun x => Associated x G) tb hb, ih]
  have hG1 : 1 ≤ cntG G := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hGirr.ne_zero
    have hne : UniqueFactorizationMonoid.factors G ≠ 0 := by
      intro he; rw [he, Multiset.prod_zero, one_mul] at hu
      exact hGirr.not_isUnit (hu ▸ u.isUnit)
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne
    have hqi := UniqueFactorizationMonoid.irreducible_of_factor q hq
    have hqg : Associated q G := hqi.associated_of_dvd hGirr
      (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have hmemf : q ∈ (UniqueFactorizationMonoid.factors G).filter
        fun x => Associated x G := Multiset.mem_filter.mpr ⟨hq, hqg⟩
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [Multiset.card_eq_zero.mp h0] at hmemf; exact absurd hmemf (by simp)
  have hcnt_le : ∀ (m : ℕ) (X : R), X ≠ 0 → G ^ m ∣ X → m ≤ cntG X := by
    intro m; induction m with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ m ihm =>
      intro X hX hd
      obtain ⟨Y, hY⟩ := hd
      rw [pow_succ'] at hY
      have hX' : X = G * (G ^ m * Y) := by rw [hY]; ring
      have hY0 : G ^ m * Y ≠ 0 := fun h0 => hX (by rw [hX', h0, mul_zero])
      have hrel := UniqueFactorizationMonoid.factors_mul hGirr.ne_zero hY0
      rw [← hX'] at hrel
      have hcnt_eq : cntG X = cntG G + cntG (G ^ m * Y) := by
        dsimp only [cntG]
        rw [hrel_cnt _ _ hrel, Multiset.filter_add, Multiset.card_add]
      have hmY := ihm (G ^ m * Y) hY0 ⟨Y, rfl⟩
      omega
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ_ne
  have hpr : (UniqueFactorizationMonoid.factors Q).prod ∣ Q := ⟨u, hu.symm⟩
  set r := cntG Q with hr_def
  have hr_lt : r < l := by
    by_contra hge; push Not at hge; apply hnl
    exact (pow_dvd_pow G hge).trans
      ((hpow_of_le r (UniqueFactorizationMonoid.factors Q) le_rfl).trans hpr)
  obtain ⟨QG, hQG⟩ := hpow_of_le r (UniqueFactorizationMonoid.factors Q) le_rfl |>.trans hpr
  refine ⟨r, hr_lt, QG, hQG, fun hGG => ?_⟩
  have hpow1 : G ^ (r + 1) ∣ Q := by
    rw [show G ^ (r + 1) = G ^ r * G from pow_succ G r]
    conv_rhs => rw [hQG]
    exact mul_dvd_mul_left (G ^ r) hGG
  have := hcnt_le (r + 1) Q hQ_ne hpow1
  omega

/-- Certified Frobenius jet compression profile matching `CompressedListCertificate.fits`. -/
structure OutputSound (den m W v h b c B' A L R N tT tEnd : ℕ)
    (segs : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ)) (budget : ℕ) : Prop where
  hd_pos : 0 < den
  hdiv : den ∣ 2 ^ 30
  hm_pos : 0 < m
  hB_le : B' ≤ 3 * W + 3
  htT_le : tT ≤ m
  hEnd_le : min (v + 1) (m + W) ≤ tEnd
  hM_le_k : 10 * (10 + b) * (10 + 2 * b) * (10 + 3 * b) ≤ 2 ^ 30 / den
  hbud_pos : 0 < budget
  hv_pos : 1 ≤ v
  hb_ge : 10 ≤ b
  hvalid : segsValid m W c B' tT tEnd segs = true
  hfits : fits budget den m W v h b A L R N true = true
  hsurp : (2 ^ 30 : ℤ) * (sumPreEM m W c B' tT + (segs.map fun s =>
      sumLayerSegEM m W c B' s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2).sum) <
      (L : ℤ) * (sumSourceEM W v c B').1 -
        ((2 ^ 30 / den - 1 : ℕ) : ℤ) * (sumSourceEM W v c B').2

set_option maxHeartbeats 800000 in
/-- Scalar-field list bound at the exact closed radius `1 - A / 2^30` over prime
fields with `budget ≤ p / 2^128`. -/
theorem OutputSound.scalar {den m W v h b c B' A L R N tT tEnd budget : ℕ}
    {segs : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ)}
    (hs : OutputSound den m W v h b c B' A L R N tT tEnd segs budget)
    {p : ℕ} [Fact p.Prime] (hp : budget ≤ p / 2 ^ 128)
    {F : Type} [Field F] (hch : ringChar F = p)
    (dom : Fin (2 ^ 30) ↪ F) :
    Code.Lambda (ReedSolomon.code dom (2 ^ 30 / den) : Set (Fin (2 ^ 30) → F))
      (1 - (A : ℝ) / 2 ^ 30) ≤ ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  classical
  let n : ℕ := 2 ^ 30
  let k : ℕ := n / den
  let l : ℕ := h + 1
  let w : ℕ := 10 + 3 * b
  let M : ℕ := 10 * (10 + b) * (10 + 2 * b) * w
  let J : ℕ := 10 * v + b * W
  let Jr : ℕ := 10 * (v / l) + b * (W / l)
  let v0 : ℕ := 4 * v / l
  let U : ℕ := 10 * v0 + b * (4 * W / l)
  let E := w + k * (b + Jr - w)
  let B := w + k * (b + 2 * (U - w))
  let B0 := 1 + 2 * k * (v0 - 1)
  have hfits := hs.hfits
  simp only [fits, decide_eq_true_eq, ↓reduceIte] at hfits
  obtain ⟨hpin, hk5, hkA, hAn, hh_pos, hh_lt_m, hw_Jr, hJr_U, hv0_pos, hkv_L, hcut,
    _, hguard_max, hbudget_ineq⟩ := hfits
  obtain ⟨hb10, hv0_2⟩ := hpin trivial
  have hp_gt : max (max n (2 * W + v + 1)) (max (l * max v W) (max v0 w)) < p := by
    have : budget * 2 ^ 128 ≤ p :=
      (Nat.mul_le_mul_right (2 ^ 128) hp).trans (Nat.div_mul_le_self p (2 ^ 128))
    exact hguard_max.trans_le this
  have h2Wv_p : 2 * W + v + 1 < p :=
    ((le_max_right n _).trans (le_max_left _ _)).trans_lt hp_gt
  have hl_v_p : l * v < p :=
    (Nat.mul_le_mul_left l (le_max_left v W)).trans_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp_gt)
  have hl_W_p : l * W < p :=
    (Nat.mul_le_mul_left l (le_max_right v W)).trans_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp_gt)
  have hv0_p : v0 < p :=
    (((le_max_left v0 w).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hp_gt
  have hw_p : w < p :=
    (((le_max_right v0 w).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hp_gt
  have hn_p : n < p :=
    ((le_max_left n _).trans (le_max_left _ _)).trans_lt hp_gt
  let g_rad : ℝ := ((A - k : ℕ) : ℝ) / n
  have hthreshold : ReedSolomon.capacityAgreementThreshold g_rad n k = A := by
    have hn0 : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
    have he : g_rad * (n : ℝ) = ((A - k : ℕ) : ℝ) := by
      dsimp [g_rad]; exact div_mul_cancel₀ _ hn0
    rw [ReedSolomon.capacityAgreementThreshold, he,
      Nat.ceil_natCast, Nat.add_sub_of_le hkA]
  have hrad : ReedSolomon.capacityRadius g_rad n k = 1 - (A : ℝ) / (2 ^ 30 : ℕ) := by
    dsimp [ReedSolomon.capacityRadius, g_rad, n]
    rw [Nat.cast_sub hkA]; ring
  rw [show (1 - (A : ℝ) / 2 ^ 30) = 1 - (A : ℝ) / (2 ^ 30 : ℕ) by norm_num, ← hrad]
  have hceil : (Nat.ceil ((p / 2 ^ 128 : ℕ) : ℝ) : ℕ∞) = ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
    rw [Nat.ceil_natCast]
  rw [← hceil]
  apply ReedSolomon.lambda_le_ceil_of_closePolynomialSet_bound
    (by dsimp [g_rad]; positivity) (by positivity)
  intro y
  rw [hthreshold]
  -- Step 1: Produce nonzero tilted interpolant `Q : DifferentialPolynomial F 3`.
  have hD_pos : 0 < k - 1 := by change 0 < 2 ^ 30 / den - 1; omega
  obtain ⟨Q, hQ_ne, hQ_supp, hQ_loc⟩ := exists_tilted_interpolant_of_EM
    (F := F) (n := n) (kD := k - 1) (W := W) (m := m) (c := c) (B := B') (v := v) (L := L)
    (tT := tT) (tEnd := tEnd) (segs := segs)
    hD_pos hs.hm_pos hs.hB_le hkv_L hs.htT_le hs.hEnd_le (Or.inr (hch ▸ h2Wv_p))
    hs.hvalid hs.hsurp dom y
  -- Step 2: Compress `Qmv = toPolyMv Q` via `CompressedListCertificate.common_equation`.
  let Qmv := toPolyMv Q
  obtain ⟨hdegQ, hwtQ, hvQ, hcQ, hBQ⟩ := toPolyMv_bound hQ_supp
  let K := RatFunc F
  let θ : Polynomial F →+* K := algebraMap (Polynomial F) K
  have hθ_inj : Function.Injective θ := IsFractionRing.injective (Polynomial F) K
  let a : ℕ := 4 * (p - 1) / l + 1
  have : CharP F p := by rw [← hch]; exact ringChar.charP F
  have hchar_h : ∀ t : ℕ, 0 < t → t ≤ h → (t : K) ≠ 0 := fun t ht0 hth ht_z => by
    have hp_dvd : p ∣ t := by
      have h1 : (t : F) = 0 :=
        (algebraMap F K).injective (by rw [map_natCast, map_zero]; exact ht_z)
      exact (CharP.cast_eq_zero_iff F p t).mp h1
    have hlt_p : h < p := by
      have hmv : 1 ≤ max v W := le_trans hs.hv_pos (le_max_left v W)
      have h1 : h ≤ l * max v W := calc h ≤ h + 1 := Nat.le_succ h
        _ = l * 1 := (mul_one l).symm
        _ ≤ l * max v W := Nat.mul_le_mul_left l hmv
      have hlw : l * max v W < p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp_gt
      omega
    have := Nat.le_of_dvd ht0 hp_dvd; omega
  have : CharP K p := charP_of_injective_ringHom (algebraMap F K).injective p
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_ringHom (algebraMap K (AlgebraicClosure K)).injective p
  have : ExpChar (AlgebraicClosure K) p := ExpChar.prime (Fact.out : p.Prime)
  let yF : F → F := fun x =>
    if hx : ∃ i : Fin n, dom i = x then y hx.choose else 0
  obtain ⟨H, hH_ne, hH_supp, hH_zero⟩ := common_equation (p := p) (d := 3) (m := m) (h := h)
    (D := k - 1) (L := L) (a := a) (A := A) (AlgebraicClosure K) θ hθ_inj hchar_h
    (univ.image dom) yF Qmv (toPolyMv_ne_zero hQ_ne) hdegQ
    (fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      have hy : yF (dom i) = y i := by
        dsimp only [yF]
        have hex : ∃ j : Fin n, dom j = dom i := ⟨i, rfl⟩
        rw [dite_eq_left hex, dom.injective hex.choose_spec]
      rw [hy]
      exact contact_taylorChart_of_local (hQ_loc i))
    hh_lt_m.le hcut (by simpa [l] using frob_power_guard (p := p) (l := l) (by omega))
  -- Step 3: Clear denominators of `H` to `H_F` and lift to `DifferentialPolynomial F 3`.
  obtain ⟨H_Fmv, hHFmv_ne, hHFmv_supp, dH_clr, _, hH_Fmv_map⟩ := clear_ratFunc_denom H hH_ne
  let H_F : DifferentialPolynomial F 3 := fromPolyMv H_Fmv
  have hHF_ne : H_F ≠ 0 := fun h0 =>
    hHFmv_ne (fromPolyMv_injective (h0.trans (map_zero _).symm))
  have hHF_deg : jetTotalDegree H_F ≤ v0 :=
    jetTotalDegree_fromPolyMv_le fun e he =>
      frob_deg_bound (by omega) hl_v_p
        (by simpa [one_mul, a] using
          hH_supp (fun _ => 1) v (fun e' he' => by simpa using hvQ e' he') e (hHFmv_supp he))
  have hHF_idx : H_F.weightedTotalDegree (indexWeight 4) ≤ 4 * W / l :=
    indexWeight_fromPolyMv_le fun e he =>
      frob_deg_bound (by omega) hl_W_p
        (by simpa [a] using
          hH_supp (fun i => i.val) W (fun e' he' => by simpa using hwtQ e' he') e (hHFmv_supp he))
  have hHF_wt : H_F.weightedTotalDegree (jetWeight 10 b) ≤ U := by
    have := WeightedPinnedTaylor.degree H_F hHF_deg hHF_idx 10 b
    simpa [U] using this
  -- Step 4: Bound every finite subset `S ⊆ closePolynomialSet dom y k A` by
  -- factoring `H_F` into `R_hi`, `R_lo`, `R_ord2` and summing the 4 bounds (`z3, z2, z1, z0`).
  have hS_bound : ∀ S : Finset (Polynomial F),
      (S : Set (Polynomial F)) ⊆ ReedSolomon.closePolynomialSet dom y k A →
      (S.card : ℚ) ≤ (budget : ℚ) := by
    intro S hS_sub
    have hS_mem : ∀ P ∈ S, P.degree < k ∧
        differentialSpecialization H_F P = 0 ∧
        A ≤ (univ.filter fun i => P.eval (dom i) = y i).card := by
      intro P hP
      have hm := hS_sub hP
      have hdegP : P.degree < k := hm.1
      have hndP : P.natDegree ≤ k - 1 := by
        by_cases h0 : P = 0
        · simp [h0]
        · have := Polynomial.degree_eq_natDegree h0
          rw [this] at hdegP; have : P.natDegree < k := WithBot.coe_lt_coe.mp hdegP; omega
      have hA_card : A ≤ (univ.filter fun i => P.eval (dom i) = y i).card := by
        simpa [ReedSolomon.closePolynomialSet, ReedSolomon.polynomialAgreementSet] using hm.2
      obtain ⟨sA, hsA_sub, hsA_card⟩ := Finset.exists_subset_card_eq hA_card
      have hHz := hH_zero P hndP ⟨sA.image dom,
        fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_image_of_mem _ (mem_univ i),
        by rw [card_image_of_injective _ dom.injective, hsA_card],
        fun x hx => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          have hy : yF (dom i) = y i := by
            dsimp only [yF]
            have hex : ∃ j : Fin n, dom j = dom i := ⟨i, rfl⟩
            rw [dite_eq_left hex, dom.injective hex.choose_spec]
          rw [hy]; exact (mem_filter.mp (hsA_sub hi)).2⟩
      have hspec_z : differentialSpecialization H_F P = 0 := by
        have := eval_jetPoint_eq_spec H_Fmv P
        rw [hH_Fmv_map, map_mul, eval_C, hHz, mul_zero] at this
        exact hθ_inj (this.symm.trans (map_zero θ).symm)
      exact ⟨hdegP, hspec_z, hA_card⟩
    -- Factor `H_F` into pairwise non-associated irreducibles `fs`.
    obtain ⟨fs, hfs_irr, _, hfs_na, hfs_dvd, _, hfs_rep⟩ := exists_sqfree_radical hHF_ne
    let fs3 := fs.filter fun g => 0 < jetDegree g (Fin.last 3)
    let fs2 := fs.filter fun g => jetDegree g (Fin.last 3) = 0
    let fs_hi := fs3.filter fun g => g ^ l ∣ Q
    let fs_lo := fs3.filter fun g => ¬ g ^ l ∣ Q
    let R : DifferentialPolynomial F 3 := ∏ g ∈ fs3, g
    let R_hi : DifferentialPolynomial F 3 := ∏ g ∈ fs_hi, g
    let R_lo : DifferentialPolynomial F 3 := ∏ g ∈ fs_lo, g
    let R_f2 : DifferentialPolynomial F 3 := ∏ g ∈ fs2, g
    have hR_ne : R ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
      (hfs_irr g (mem_filter.mp hg).1).ne_zero
    have hRf2_ne : R_f2 ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
      (hfs_irr g (mem_filter.mp hg).1).ne_zero
    have hRhi_ne : R_hi ≠ 0 := prod_ne_zero_iff.mpr fun g hg =>
      (hfs_irr g (mem_filter.mp (mem_filter.mp hg).1).1).ne_zero
    have hR_wt : R.weightedTotalDegree (jetWeight 10 b) ≤ U :=
      (weightedTotalDegree_le_of_dvd (jetWeight 10 b) (by
        have hdj : Disjoint fs3 fs2 := Finset.disjoint_left.mpr fun g a b =>
          (mem_filter.mp a).2.ne' (mem_filter.mp b).2
        have hun : fs3 ∪ fs2 = fs := by
          ext g; simp only [mem_union, fs3, fs2, mem_filter]
          exact ⟨fun h => h.elim (·.1) (·.1), fun h =>
            if hd : 0 < jetDegree g (Fin.last 3) then Or.inl ⟨h, hd⟩ else Or.inr ⟨h, by omega⟩⟩
        exact (show R ∣ ∏ g ∈ fs, g by rw [← hun, prod_union hdj]; exact dvd_mul_right _ _).trans
          hfs_dvd) hHF_ne).trans hHF_wt
    let lc3 : DifferentialPolynomial F 3 := topCoeff (Fin.last 3) R
    have hlc3_ne : lc3 ≠ 0 := topCoeff_ne_zero (Fin.last 3) hR_ne
    let R_ord2 : DifferentialPolynomial F 2 := dropTop R_f2 * dropTop lc3
    have hRf2_d0 : jetDegree R_f2 (Fin.last 3) = 0 := Nat.eq_zero_of_le_zero (by
      calc jetDegree R_f2 (Fin.last 3) ≤ ∑ g ∈ fs2, jetDegree g (Fin.last 3) :=
            jetDegree_prod_le (Fin.last 3) fs2 id
        _ = 0 := sum_eq_zero fun g hg => (mem_filter.mp hg).2)
    have hRord2_ne : R_ord2 ≠ 0 := mul_ne_zero
      (dropTop_ne_zero hRf2_ne hRf2_d0)
      (dropTop_ne_zero hlc3_ne (topCoeff_jetDegree_eq_zero (Fin.last 3) R))
    have hRord2_deg : jetTotalDegree R_ord2 ≤ v0 := by
      have hdj : Disjoint fs3 fs2 := Finset.disjoint_left.mpr fun g a b =>
        (mem_filter.mp a).2.ne' (mem_filter.mp b).2
      have hun : fs3 ∪ fs2 = fs := by
        ext g; simp only [mem_union, fs3, fs2, mem_filter]
        exact ⟨fun h => h.elim (·.1) (·.1), fun h =>
          if hd : 0 < jetDegree g (Fin.last 3) then Or.inl ⟨h, hd⟩ else Or.inr ⟨h, by omega⟩⟩
      have hsum : jetTotalDegree R + jetTotalDegree R_f2 ≤ v0 := by
        have htot : (∑ g ∈ fs3, jetTotalDegree g) + (∑ g ∈ fs2, jetTotalDegree g) ≤ v0 := by
          rw [← sum_union hdj, hun]
          exact (sum_weightedTotalDegree_le_of_prod_dvd
            jetDegreeWeight fs id hHF_ne hfs_dvd).trans hHF_deg
        exact (Nat.add_le_add (weightedTotalDegree_prod_le jetDegreeWeight fs3 id)
          (weightedTotalDegree_prod_le jetDegreeWeight fs2 id)).trans htot
      calc jetTotalDegree R_ord2
          ≤ jetTotalDegree (dropTop R_f2) + jetTotalDegree (dropTop lc3) :=
            weightedTotalDegree_mul_le jetDegreeWeight (dropTop R_f2) (dropTop lc3)
        _ ≤ jetTotalDegree R_f2 + jetTotalDegree R :=
            Nat.add_le_add (jetTotalDegree_dropTop_le R_f2)
              ((jetTotalDegree_dropTop_le lc3).trans (topCoeff_jetTotalDegree_le (Fin.last 3) R))
        _ ≤ v0 := by omega
    have hchar_w : ∀ i : Fin 4, ((10 + b * i.val : ℕ) : F) ≠ 0 := fun i h0 => by
      have hdvd := (CharP.cast_eq_zero_iff F p _).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hi3 : i.val ≤ 3 := Nat.le_of_lt_succ i.isLt
      have : 10 + b * i.val ≤ w :=
        (Nat.add_le_add_left (Nat.mul_le_mul_left b hi3) 10).trans (by dsimp [w]; omega)
      omega
    have hk_p : k < p := (Nat.div_le_self n den).trans_lt hn_p
    have hbin3 : ∀ i : ℕ, 3 < i → i < k → (i.choose 3 : F) ≠ 0 := fun i h1 h2 h0 => by
      have hp_dvd : p ∣ i.choose 3 := (CharP.cast_eq_zero_iff F p _).mp h0
      have hdvd : i.choose 3 ∣ i.descFactorial 3 :=
        ⟨(3 : ℕ).factorial, by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring⟩
      have hdesc : p ∣ (i - 2) * ((i - 1) * i) := by
        have := hp_dvd.trans hdvd
        simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc] using this
      have hp_pr : p.Prime := Fact.out
      have hcase : p ∣ i ∨ p ∣ i - 1 ∨ p ∣ i - 2 := by
        rcases hp_pr.dvd_mul.mp hdesc with h | h
        · exact Or.inr (Or.inr h)
        · rcases hp_pr.dvd_mul.mp h with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inl h'
      rcases hcase with h | h | h
      · have := Nat.le_of_dvd (by omega) h; omega
      · have := Nat.le_of_dvd (by omega) h; omega
      · have := Nat.le_of_dvd (by omega) h; omega
    have hvQ_diff : jetTotalDegree Q ≤ v := by
      rw [← fromPolyMv_toPolyMv Q]
      exact jetTotalDegree_fromPolyMv_le fun e he => by simpa using hvQ e he
    have hwtQ_diff : Q.weightedTotalDegree (indexWeight 4) ≤ W := by
      rw [← fromPolyMv_toPolyMv Q]
      exact indexWeight_fromPolyMv_le fun e he => by simpa using hwtQ e he
    have hfac_lt_p : ∀ m : ℕ, m < p → (m.factorial : F) ≠ 0 := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
        refine mul_ne_zero (fun h0 => ?_) (ihm (by omega))
        have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff F p (m + 1)).mp h0)
        omega
    have hh_lt_p : h < p := by
      have h1 : h ≤ l * max v W := calc h ≤ h + 1 := Nat.le_succ h
        _ = l * 1 := (mul_one l).symm
        _ ≤ l * max v W := Nat.mul_le_mul_left l (le_trans hs.hv_pos (le_max_left v W))
      have hlw : l * max v W < p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp_gt
      omega
    have hRhi_wt : R_hi.weightedTotalDegree (jetWeight 10 b) ≤ Jr := by
      have hpow : R_hi ^ l ∣ Q := prod_pow_dvd_of_forall_pow_dvd fs_hi
        (fun g hg => hfs_irr g (mem_filter.mp (mem_filter.mp hg).1).1)
        (fun g hg h hh => hfs_na g (mem_filter.mp (mem_filter.mp hg).1).1 h
          (mem_filter.mp (mem_filter.mp hh).1).1)
        (fun g hg => (mem_filter.mp hg).2)
      have hl_pos : 0 < l := Nat.succ_pos h
      have hdeg_hi : jetTotalDegree R_hi ≤ v / l := by
        have h1 := weightedTotalDegree_le_of_dvd jetDegreeWeight hpow hQ_ne
        rw [weightedTotalDegree_pow _ _ _ hRhi_ne] at h1
        exact (Nat.le_div_iff_mul_le hl_pos).mpr (by rw [mul_comm]; exact h1.trans hvQ_diff)
      have hidx_hi : R_hi.weightedTotalDegree (indexWeight 4) ≤ W / l := by
        have h1 := weightedTotalDegree_le_of_dvd (indexWeight 4) hpow hQ_ne
        rw [weightedTotalDegree_pow _ _ _ hRhi_ne] at h1
        exact (Nat.le_div_iff_mul_le hl_pos).mpr (by rw [mul_comm]; exact h1.trans hwtQ_diff)
      exact WeightedPinnedTaylor.degree R_hi hdeg_hi hidx_hi 10 b
    have hA_pos : 0 < A := by omega
    have hrho_pos : (0 : ℚ) < (n : ℚ) / A := by
      exact div_pos (by dsimp [n]; positivity) (Nat.cast_pos.mpr hA_pos)
    let rho : ℚ := (n : ℚ) / A
    let S_ord2 := S.filter fun P => differentialSpecialization R_ord2 P = 0
    let S_sing := S.filter fun P => differentialSpecialization R P = 0 ∧
      differentialSpecialization (separant R (Fin.last 3)) P = 0 ∧
      differentialSpecialization lc3 P ≠ 0
    let S_hi := S.filter fun P => differentialSpecialization R_hi P = 0 ∧
      differentialSpecialization (separant R_hi (Fin.last 3)) P ≠ 0
    let S_G (G : DifferentialPolynomial F 3) := S.filter fun P =>
      differentialSpecialization G P = 0 ∧
      differentialSpecialization (separant G (Fin.last 3)) P ≠ 0
    have hcov : S ⊆ S_ord2 ∪ S_sing ∪ S_hi ∪ fs_lo.biUnion S_G := by
      intro P hP
      by_cases ho2 : differentialSpecialization R_ord2 P = 0
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hP, ho2⟩)))
      · have hRf2_nz : differentialSpecialization R_f2 P ≠ 0 := fun h0 => ho2 (by
          rw [show R_ord2 = dropTop R_f2 * dropTop lc3 from rfl, diffSpec_mul,
            dropTop_spec hRf2_d0 P, h0, zero_mul])
        have hlc_nz : differentialSpecialization lc3 P ≠ 0 := fun h0 => ho2 (by
          rw [show R_ord2 = dropTop R_f2 * dropTop lc3 from rfl, diffSpec_mul,
            dropTop_spec (topCoeff_jetDegree_eq_zero (Fin.last 3) R) P, h0, mul_zero])
        have hexG : ∃ G ∈ fs3, differentialSpecialization G P = 0 := by
          obtain ⟨uu, huu⟩ := UniqueFactorizationMonoid.factors_prod hHF_ne
          have hpr :
              differentialSpecialization (UniqueFactorizationMonoid.factors H_F).prod P = 0 := by
            have hz := (hS_mem P hP).2.1; rw [← huu, diffSpec_mul] at hz
            exact (mul_eq_zero.mp hz).resolve_right fun h =>
              (uu.isUnit.map (differentialSpecializationHom P)).ne_zero h
          have hgo : ∀ m : Multiset (DifferentialPolynomial F 3),
              differentialSpecialization m.prod P = 0 →
              ∃ q ∈ m, differentialSpecialization q P = 0 := fun m => by
            induction m using Multiset.induction_on with
            | empty =>
              intro h; rw [Multiset.prod_zero, diffSpec_one] at h; exact absurd h one_ne_zero
            | cons a s ih => intro h; rw [Multiset.prod_cons, diffSpec_mul] at h
                             rcases mul_eq_zero.mp h with ha | hs
                             · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
                             · obtain ⟨q, hq, hqp⟩ := ih hs
                               exact ⟨q, Multiset.mem_cons_of_mem hq, hqp⟩
          obtain ⟨q, hq, hqp⟩ := hgo _ hpr
          obtain ⟨G, hG, v', hv'⟩ :=
            hfs_rep q (UniqueFactorizationMonoid.irreducible_of_factor q hq)
            (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
          have hGp : differentialSpecialization G P = 0 := by
            rw [← hv', diffSpec_mul, hqp, zero_mul]
          by_cases hG3 : 0 < jetDegree G (Fin.last 3)
          · exact ⟨G, mem_filter.mpr ⟨hG, hG3⟩, hGp⟩
          · exfalso; apply hRf2_nz
            obtain ⟨q', hq'⟩ := dvd_prod_of_mem id (mem_filter.mpr ⟨hG, by omega⟩ : G ∈ fs2)
            change differentialSpecialization (∏ i ∈ fs2, id i) P = 0
            rw [hq', diffSpec_mul]; dsimp only [id]; rw [hGp, zero_mul]
        obtain ⟨G, hG3, hGP⟩ := hexG
        have hRP : differentialSpecialization R P = 0 := by
          obtain ⟨q', hq'⟩ := dvd_prod_of_mem id hG3
          change differentialSpecialization (∏ i ∈ fs3, id i) P = 0
          rw [hq', diffSpec_mul]; dsimp only [id]; rw [hGP, zero_mul]
        by_cases hsep : differentialSpecialization (separant R (Fin.last 3)) P = 0
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hP, hRP, hsep, hlc_nz⟩)))
        · have hG_sep : differentialSpecialization (separant G (Fin.last 3)) P ≠ 0 := fun h0 => by
            apply hsep
            have hfac := (Finset.mul_prod_erase fs3 id hG3).symm
            rw [show R = G * ∏ g ∈ fs3.erase G, g from hfac, separant, pderiv_mul,
              diffSpec_add, diffSpec_mul, diffSpec_mul, hGP,
              show differentialSpecialization (pderiv (some (Fin.last 3)) G) P = 0 from h0,
              zero_mul, zero_mul, add_zero]
          by_cases hhi : G ^ l ∣ Q
          · have hGhi : G ∈ fs_hi := mem_filter.mpr ⟨hG3, hhi⟩
            have hRhi_z : differentialSpecialization R_hi P = 0 := by
              obtain ⟨q', hq'⟩ := dvd_prod_of_mem id hGhi
              change differentialSpecialization (∏ i ∈ fs_hi, id i) P = 0
              rw [hq', diffSpec_mul]; dsimp only [id]; rw [hGP, zero_mul]
            have hRhi_sep :
                differentialSpecialization (separant R_hi (Fin.last 3)) P ≠ 0 := fun h0 => by
              apply hsep
              have hdj : Disjoint fs_hi fs_lo := Finset.disjoint_left.mpr fun g a b =>
                (mem_filter.mp b).2 (mem_filter.mp a).2
              have hun : fs_hi ∪ fs_lo = fs3 := by
                ext g; simp only [mem_union, fs_hi, fs_lo, mem_filter]
                exact ⟨fun h => h.elim (·.1) (·.1), fun h =>
                  if hd : g ^ l ∣ Q then Or.inl ⟨h, hd⟩ else Or.inr ⟨h, hd⟩⟩
              have hReq : R = R_hi * R_lo := by
                rw [show R = ∏ g ∈ fs3, g from rfl, ← hun, prod_union hdj]
              rw [hReq, separant, pderiv_mul, diffSpec_add, diffSpec_mul, diffSpec_mul, hRhi_z,
                show differentialSpecialization (pderiv (some (Fin.last 3)) R_hi) P = 0 from h0,
                zero_mul, zero_mul, add_zero]
            exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hP, hRhi_z, hRhi_sep⟩))
          · exact mem_union_right _ (mem_biUnion.mpr ⟨G, mem_filter.mpr ⟨hG3, hhi⟩,
              mem_filter.mpr ⟨hP, hGP, hG_sep⟩⟩)
    -- Bound 1: `S_hi` via `ExtendedTaylorList.extended_regular_card_le` over `K = RatFunc F`.
    have h1_le : (M : ℚ) * (S_hi.card : ℚ) ≤
        (Jr : ℚ) * (E : ℚ) ^ 2 * ((E : ℚ) + 3 * k * ((Jr : ℚ) + b)) * rho ^ 3 := by
      by_cases hhe : fs_hi = ∅
      · have hR1 : R_hi = 1 := by simp [R_hi, hhe]
        have hSe : S_hi = ∅ := Finset.eq_empty_of_forall_notMem fun P hP => by
          have hz := (mem_filter.mp hP).2.1; rw [hR1, diffSpec_one] at hz; exact one_ne_zero hz
        rw [hSe, card_empty]; simp; positivity
      obtain ⟨G0, hG0⟩ := Finset.nonempty_iff_ne_empty.mpr hhe
      have hw_Jr' : 10 + 3 * b ≤ Jr := by
        have hpos3 := (mem_filter.mp (mem_filter.mp hG0).1).2
        have hd3 : 10 + 3 * b ≤ G0.weightedTotalDegree (jetWeight 10 b) := by
          obtain ⟨e, he, hd⟩ := exists_mem_support_degreeOf_eq
            (hfs_irr G0 (mem_filter.mp (mem_filter.mp hG0).1).1).ne_zero (some (Fin.last 3))
          calc 10 + 3 * b ≤ (10 + 3 * b) * e (some (Fin.last 3)) :=
                Nat.le_mul_of_pos_right _ (hd.symm ▸ hpos3)
            _ ≤ Finsupp.weight (jetWeight 10 b) e := by
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
                have hs := Finset.single_le_sum
                  (f := fun v : JetVariable 3 => e v • jetWeight 10 b v)
                  (fun _ _ => Nat.zero_le _) (mem_univ (some (Fin.last 3)))
                refine (le_of_eq ?_).trans hs
                simp only [jetWeight, jetDegreeWeight, indexWeight, smul_eq_mul,
                  Option.elim_some, Fin.val_last]; ring
            _ ≤ G0.weightedTotalDegree (jetWeight 10 b) := Finset.le_sup he
        exact hd3.trans ((weightedTotalDegree_le_of_dvd (jetWeight 10 b)
          (dvd_prod_of_mem id hG0) hRhi_ne).trans hRhi_wt)
      let φK : F →+* K := algebraMap F K
      let ξK : K := algebraMap (Polynomial F) K Polynomial.X
      have hoffK : ∀ i : Fin n, φK (dom i) ≠ ξK := fun i heq => by
        have hP : Polynomial.C (dom i) = Polynomial.X :=
          IsFractionRing.injective (Polynomial F) K heq
        have hd := congrArg Polynomial.natDegree hP
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at hd
        exact absurd hd (by omega)
      have hM_prod : (∏ i : Fin 4, (10 + b * i.val)) ≤ k := by
        rw [Fin.prod_univ_four]
        dsimp only [k, n]
        have h1 : (10 + b * (0 : Fin 4).val) * (10 + b * (1 : Fin 4).val) *
            (10 + b * (2 : Fin 4).val) * (10 + b * (3 : Fin 4).val) =
            10 * (10 + b) * (10 + 2 * b) * (10 + 3 * b) := by
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 from rfl]; ring
        rw [h1]; exact hs.hM_le_k
      have hres := ExtendedTaylorList.extended_regular_card_le (F := K)
        (k := k) (n := n) (A := A) (u := 10) (b := b) (Jr := Jr)
        hk5 hkA hAn (by omega) (by omega) hw_Jr' hM_prod
        (fun i h0 => hchar_w i (φK.injective (by
          rw [map_zero, map_natCast]; exact_mod_cast h0)))
        (fun i h1 h2 h0 => hbin3 i h1 h2 (φK.injective (by
          rw [map_zero, map_natCast]; exact h0)))
        ξK (dom.trans ⟨φK, φK.injective⟩) (fun i => φK (y i)) hoffK
        (MvPolynomial.map φK R_hi)
        (fun h0 =>
          hRhi_ne (MvPolynomial.map_injective φK φK.injective (h0.trans (map_zero _).symm)))
        (by unfold weightedTotalDegree; rw [MvPolynomial.support_map_of_injective _ φK.injective]
            exact hRhi_wt)
        (S_hi.image (Polynomial.map φK))
        (fun P hP => by
          obtain ⟨p0, hp0, rfl⟩ := mem_image.mp hP
          refine ⟨(Polynomial.degree_map_le).trans_lt (hS_mem p0 (mem_filter.mp hp0).1).1,
            by rw [diffSpec_map, (mem_filter.mp hp0).2.1, Polynomial.map_zero], ?_, ?_⟩
          · rw [show separant (MvPolynomial.map φK R_hi) (Fin.last 3) =
              MvPolynomial.map φK (separant R_hi (Fin.last 3)) from (map_separant φK _ _).symm,
              ← eval_differentialSpecialization, diffSpec_map]
            have hval : ∀ r : Polynomial F, (r.map φK).eval ξK = θ r := fun r => by
              induction r using Polynomial.induction_on' with
              | add a b ha hb => simp [map_add, ha, hb]
              | monomial m c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial]
                simp only [ξK, φK, θ, map_mul, map_pow, Polynomial.eval_map,
                  Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                  Polynomial.eval₂_C]
                rw [← Polynomial.algebraMap_eq,
                  ← IsScalarTower.algebraMap_apply F (Polynomial F) K c]
            rw [hval]
            exact fun h0 => (mem_filter.mp hp0).2.2 (hθ_inj (h0.trans (map_zero θ).symm))
          · refine (hS_mem p0 (mem_filter.mp hp0).1).2.2.trans (card_le_card fun i hi => ?_)
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            change (p0.map φK).eval (φK (dom i)) = φK (y i)
            rw [Polynomial.eval_map_apply, hi])
      rw [card_image_of_injective _ (Polynomial.map_injective φK φK.injective)] at hres
      have hM_eq : (∏ i : Fin 4, (10 + b * i.val)) = M := by
        rw [Fin.prod_univ_four]; simp [M, w]; ring
      have he_le : k * max 10 (b + (Jr - (10 + 3 * b))) ≤ E := by
        have h1 : max 10 (b + (Jr - (10 + 3 * b))) = b + Jr - w := by dsimp [w]; omega
        rw [h1]; dsimp [E]; omega
      rw [hM_eq] at hres
      calc (M : ℚ) * (S_hi.card : ℚ)
          ≤ (Jr : ℚ) * (((k * max 10 (b + (Jr - (10 + 3 * b)))) ^ 3 +
              3 * k * (Jr + b) * (k * max 10 (b + (Jr - (10 + 3 * b)))) ^ 2 : ℕ) : ℚ) *
              rho ^ 3 := by simpa [rho] using hres
        _ ≤ (Jr : ℚ) * (E : ℚ) ^ 2 * ((E : ℚ) + 3 * k * ((Jr : ℚ) + b)) * rho ^ 3 := by
            let e0 : ℚ := ((k * max 10 (b + (Jr - (10 + 3 * b))) : ℕ) : ℚ)
            have he0_nn : 0 ≤ e0 := Nat.cast_nonneg _
            have heQ : e0 ≤ (E : ℚ) := Nat.cast_le.mpr he_le
            have hpoly : e0 ^ 3 + 3 * (k : ℚ) * ((Jr : ℚ) + (b : ℚ)) * e0 ^ 2 ≤
                (E : ℚ) ^ 2 * ((E : ℚ) + 3 * (k : ℚ) * ((Jr : ℚ) + (b : ℚ))) := by
              rw [show e0 ^ 3 + 3 * (k : ℚ) * ((Jr : ℚ) + (b : ℚ)) * e0 ^ 2 =
                e0 ^ 2 * (e0 + 3 * (k : ℚ) * ((Jr : ℚ) + (b : ℚ))) by ring]
              exact mul_le_mul (pow_le_pow_left₀ he0_nn heQ 2) (by linarith)
                (by positivity) (sq_nonneg _)
            have hcast : (((k * max 10 (b + (Jr - (10 + 3 * b)))) ^ 3 +
                3 * k * (Jr + b) * (k * max 10 (b + (Jr - (10 + 3 * b)))) ^ 2 : ℕ) : ℚ) =
                e0 ^ 3 + 3 * (k : ℚ) * ((Jr : ℚ) + (b : ℚ)) * e0 ^ 2 := by
              dsimp only [e0]; push_cast; ring
            rw [hcast, mul_assoc (Jr : ℚ) ((E : ℚ) ^ 2)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg _))
              (pow_nonneg hrho_pos.le 3)
    -- Bound 2: `fs_lo.biUnion S_G` via `order3_proper_pair_no_cut` on `(G, Q_G)`.
    have h2_le : (M : ℚ) * ((fs_lo.biUnion S_G).card : ℚ) ≤
        (U : ℚ) * (J : ℚ) * (B : ℚ) ^ 2 * rho ^ 2 := by
      have hM_eq : WeightedPinnedTaylor.multiplicity 3 10 b = M := by
        simp [WeightedPinnedTaylor.multiplicity, WeightedPinnedTaylor.weight,
          Fin.prod_univ_four, M, w]; ring
      have hB_rate :
          (rate n A k (max 10 (b + 2 * (10 * v0 + b * (4 * W / l) - (10 + 3 * b)))) : ℚ) ≤
          (B : ℚ) * rho := by
        have hcost : max 10 (b + 2 * (10 * v0 + b * (4 * W / l) - (10 + 3 * b))) =
            b + 2 * (U - w) := by dsimp [U, w]; exact max_eq_right (by omega)
        rw [hcost]; unfold rate
        rw [show (B : ℚ) * rho = ((B * n : ℕ) : ℚ) / A by dsimp [rho]; push_cast; ring]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : k * (b + 2 * (U - w)) ≤ B := by dsimp [B]; omega
        exact_mod_cast (by
          calc k * n * (b + 2 * (U - w)) = k * (b + 2 * (U - w)) * n := by ring
            _ ≤ B * n := Nat.mul_le_mul_right n h1)
      have heach : ∀ G ∈ fs_lo, (M : ℚ) * ((S_G G).card : ℚ) ≤
          ((G.weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ) * (J : ℚ) * ((B : ℚ) * rho) ^ 2 := by
        intro G hG
        have hG3 := (mem_filter.mp hG).1
        have hGirr := hfs_irr G (mem_filter.mp hG3).1
        have hnl : ¬ G ^ l ∣ Q := (mem_filter.mp hG).2
        obtain ⟨r, hr_lt, QG, hQG_eq, hG_ndvd⟩ := exists_max_pow_factor hQ_ne hGirr hnl
        have hQG_wt : QG.weightedTotalDegree (jetWeight 10 b) ≤ J := by
          have hQ_wt : Q.weightedTotalDegree (jetWeight 10 b) ≤ J :=
            WeightedPinnedTaylor.degree Q hvQ_diff hwtQ_diff 10 b
          exact (weightedTotalDegree_le_of_dvd
            (jetWeight 10 b) ⟨G ^ r, by rw [hQG_eq]; ring⟩ hQ_ne).trans
            hQ_wt
        have hG_dvd_H : G ∣ H_F := (dvd_prod_of_mem id (mem_filter.mp hG3).1).trans hfs_dvd
        have hG_wt : G.weightedTotalDegree (jetWeight 10 b) ≤ U :=
          (weightedTotalDegree_le_of_dvd (jetWeight 10 b) hG_dvd_H hHF_ne).trans hHF_wt
        have hcop_G : ∀ q : DifferentialPolynomial F 3, q ∣ G → q ∣ QG → IsUnit q := by
          intro q hqG hqQG
          obtain ⟨u, hu⟩ := hqG
          rcases hGirr.isUnit_or_isUnit hu with h1 | h2
          · exact h1
          · exfalso; apply hG_ndvd
            obtain ⟨v', hv'⟩ := isUnit_iff_exists_inv.mp h2
            have hGq : G ∣ q := ⟨v', by rw [hu, mul_assoc, hv', mul_one]⟩
            exact hGq.trans hqQG
        have hbd := order3_proper_pair_no_cut hk5 hkA hAn (by omega) (by omega) (hw_Jr.trans hJr_U)
          (by rw [hM_eq]; exact hs.hM_le_k) hchar_w hbin3 dom y G QG hGirr.ne_zero
          ((weightedTotalDegree_le_of_dvd jetDegreeWeight hG_dvd_H hHF_ne).trans hHF_deg)
          ((weightedTotalDegree_le_of_dvd (indexWeight 4) hG_dvd_H hHF_ne).trans hHF_idx)
          hG_wt hQG_wt hcop_G (S_G G)
          (fun P hP => by
            have hPS := (mem_filter.mp hP).1
            have hGP := (mem_filter.mp hP).2.1
            have hGs := (mem_filter.mp hP).2.2
            have hQr_z : differentialSpecialization (iterPDeriv (some (Fin.last 3)) r Q) P = 0 := by
              have hPS_m := hS_mem P hPS
              have hndP : P.natDegree ≤ k - 1 := by
                by_cases h0 : P = 0
                · simp [h0]
                · have := Polynomial.degree_eq_natDegree h0
                  have hlt := hPS_m.1; rw [this] at hlt
                  have : P.natDegree < k := WithBot.coe_lt_coe.mp hlt; omega
              obtain ⟨sA, hsA_sub, hsA_card⟩ := Finset.exists_subset_card_eq hPS_m.2.2
              have hmv := MixedJetDescent.all_mixed_vanish
                (s := sA.image dom) (y := yF) (p := P) (Q := rename Fin.val Qmv)
                (fun x hx => by
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
                  have hy : yF (dom i) = y i := by
                    dsimp only [yF]
                    have hex : ∃ j : Fin n, dom j = dom i := ⟨i, rfl⟩
                    rw [dite_eq_left hex, dom.injective hex.choose_spec]
                  rw [hy]; exact contact_taylorChart_of_local (hQ_loc i))
                (fun x hx => by
                  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
                  have hy : yF (dom i) = y i := by
                    dsimp only [yF]
                    have hex : ∃ j : Fin n, dom j = dom i := ⟨i, rfl⟩
                    rw [dite_eq_left hex, dom.injective hex.choose_spec]
                  rw [hy]; exact (mem_filter.mp (hsA_sub hi)).2)
                hndP (MixedJetDescent.Below.of_support hdegQ) hh_lt_m.le
                (by rw [card_image_of_injective _ dom.injective, hsA_card]; exact hcut)
                (List.replicate r 3)
                (fun a ha => by rw [List.mem_replicate] at ha; omega)
                (by simp; omega)
              have hspec := spec_zero_of_mixed_zero Qmv P r hmv
              rwa [fromPolyMv_toPolyMv] at hspec
            rw [hQG_eq, leibniz_spec_zero (some (Fin.last 3)) G P hGP r QG] at hQr_z
            have hfac_nz : (r.factorial : Polynomial F) ≠ 0 := fun h0 =>
              hfac_lt_p r (by dsimp [l] at hr_lt; omega)
                (by simpa using congrArg (fun r : Polynomial F => r.coeff 0) h0)
            have hQGP : differentialSpecialization QG P = 0 :=
              (mul_eq_zero.mp hQr_z).resolve_left
                (mul_ne_zero hfac_nz (pow_ne_zero r hGs))
            exact ⟨(hS_mem P hPS).1, hGP, hQGP, hGs, (hS_mem P hPS).2.2⟩)
          hB_rate
        rw [hM_eq] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQG_wt) (Nat.cast_nonneg _))
          (sq_nonneg _))
      have hsum_wt : ∑ G ∈ fs_lo, G.weightedTotalDegree (jetWeight 10 b) ≤ U := by
        have hsub_dvd : (∏ G ∈ fs_lo, G) ∣ H_F := by
          have : (∏ G ∈ fs_lo, G) ∣ ∏ G ∈ fs, G :=
            prod_dvd_prod_of_subset _ _ _ fun G hG => (mem_filter.mp (mem_filter.mp hG).1).1
          exact this.trans hfs_dvd
        exact (sum_jetWeight_factors_le hHF_ne fs_lo hsub_dvd).trans hHF_wt
      calc (M : ℚ) * ((fs_lo.biUnion S_G).card : ℚ)
          ≤ (M : ℚ) * ∑ G ∈ fs_lo, ((S_G G).card : ℚ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast card_biUnion_le) (Nat.cast_nonneg _)
        _ = ∑ G ∈ fs_lo, (M : ℚ) * ((S_G G).card : ℚ) := mul_sum _ _ _
        _ ≤ ∑ G ∈ fs_lo, ((G.weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ) * (J : ℚ) *
              ((B : ℚ) * rho) ^ 2 := sum_le_sum heach
        _ = (∑ G ∈ fs_lo, ((G.weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ)) * (J : ℚ) *
              ((B : ℚ) * rho) ^ 2 := by rw [sum_mul, sum_mul]
        _ ≤ (U : ℚ) * (J : ℚ) * ((B : ℚ) * rho) ^ 2 := by
            have hsQ : (∑ G ∈ fs_lo, ((G.weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ)) ≤
                (U : ℚ) := by exact_mod_cast hsum_wt
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsQ (Nat.cast_nonneg J)) (sq_nonneg _)
        _ = (U : ℚ) * (J : ℚ) * (B : ℚ) ^ 2 * rho ^ 2 := by ring
    -- Bound 3: `S_sing` via `order3_proper_pair_bound` on `(R, ∂R/∂Y_3)`.
    have h3_le : (M : ℚ) * (S_sing.card : ℚ) ≤
        (U : ℚ) ^ 2 * (B : ℚ) ^ 2 * rho ^ 2 +
        (U : ℚ) ^ 3 * (B : ℚ) * rho + (U : ℚ) ^ 4 := by
      by_cases hse : S_sing = ∅
      · rw [hse, card_empty]; simp; positivity
      have hcR_le : jetDegree R (Fin.last 3) ≤ v0 :=
        (jetDegree_le_total R _).trans
          ((weightedTotalDegree_le_of_dvd jetDegreeWeight (by
            have : (∏ g ∈ fs3, g) ∣ ∏ g ∈ fs, g :=
              prod_dvd_prod_of_subset _ _ _ fun g hg => (mem_filter.mp hg).1
            exact this.trans hfs_dvd) hHF_ne).trans hHF_deg)
      have hcR_ge2 : 2 ≤ jetDegree R (Fin.last 3) := by
        by_contra hlt; push Not at hlt
        obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hse
        by_cases hc0 : jetDegree R (Fin.last 3) = 0
        · have hne : fs3.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => by
            have h1 : R = 1 := by simp [R, h0]
            have hz := (mem_filter.mp hP).2.1
            rw [h1] at hz; simp only [differentialSpecialization, map_one] at hz
            exact one_ne_zero hz
          obtain ⟨g, hg⟩ := hne
          have hpos := (mem_filter.mp hg).2
          have hle := degreeOf_le_of_dvd (some (Fin.last 3)) (dvd_prod_of_mem id hg) hR_ne
          change jetDegree g (Fin.last 3) ≤ jetDegree R (Fin.last 3) at hle
          omega
        · have hc1 : jetDegree R (Fin.last 3) = 1 := by omega
          have heq := iterPDeriv_top (Fin.last 3) R; rw [hc1] at heq
          have hsep_eq : separant R (Fin.last 3) = lc3 := by
            simpa [iterPDeriv, separant, lc3] using heq
          exact (mem_filter.mp hP).2.2.2 (hsep_eq ▸ (mem_filter.mp hP).2.2.1)
      have hM_eq : WeightedPinnedTaylor.multiplicity 3 10 b = M := by
        simp [WeightedPinnedTaylor.multiplicity, WeightedPinnedTaylor.weight,
          Fin.prod_univ_four, M, w]; ring
      have hR_sq : Squarefree R :=
        squarefree_prod_toFinset_factors
          (fun g hg => hfs_irr g (mem_filter.mp hg).1)
          (fun g1 h1 g2 h2 hne hd => hne (hfs_na g1 (mem_filter.mp h1).1 g2 (mem_filter.mp h2).1
            ((hfs_irr g1 (mem_filter.mp h1).1).associated_of_dvd
              (hfs_irr g2 (mem_filter.mp h2).1) hd)))
      have hcopR :
          ∀ q : DifferentialPolynomial F 3, q ∣ R → q ∣ separant R (Fin.last 3) → IsUnit q :=
        coprime_pderiv_of_squarefree (some (Fin.last 3)) hR_sq
          (fun g hgi hgR => by
            have hgH : g ∣ H_F := hgR.trans ((prod_dvd_prod_of_subset _ _ _ fun x hx =>
              (mem_filter.mp hx).1).trans hfs_dvd)
            obtain ⟨g', hg', hass⟩ := hfs_rep g hgi hgH
            have hg3 : g' ∈ fs3 := by
              by_contra hng
              have hg2 : g' ∈ fs2 := mem_filter.mpr ⟨hg', by
                by_contra hp; exact hng (mem_filter.mpr ⟨hg', by omega⟩)⟩
              have hgd : g' ∣ R := by
                obtain ⟨u, hu⟩ := hass
                exact dvd_trans ⟨((u⁻¹ : (DifferentialPolynomial F 3)ˣ) :
                  DifferentialPolynomial F 3),
                  by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hgR
              have hgi' := hfs_irr g' hg'
              obtain ⟨h', hh', hgh'⟩ := hgi'.prime.exists_mem_finset_dvd hgd
              exact hng (hfs_na g' hg' h' (mem_filter.mp hh').1
                (hgi'.associated_of_dvd (hfs_irr h' (mem_filter.mp hh').1) hgh') ▸ hh')
            have hdg : jetDegree g (Fin.last 3) = jetDegree g' (Fin.last 3) := by
              obtain ⟨u, hu⟩ := hass
              change degreeOf (some (Fin.last 3)) g = degreeOf (some (Fin.last 3)) g'
              rw [← hu, degreeOf_mul_eq_of_ne_zero (some (Fin.last 3)) hgi.ne_zero u.isUnit.ne_zero,
                show degreeOf (some (Fin.last 3)) (u : DifferentialPolynomial F 3) = 0 from
                  Nat.eq_zero_of_le_zero (by
                    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u.isUnit
                    have hv0 : v ≠ 0 := fun h0 => by
                      rw [h0, mul_zero] at hv; exact one_ne_zero hv.symm
                    have hmul := degreeOf_mul_eq_of_ne_zero (some (Fin.last 3))
                      (u.isUnit.ne_zero : (u : DifferentialPolynomial F 3) ≠ 0) hv0
                    rw [hv] at hmul
                    have h1 : degreeOf (some (Fin.last 3)) (1 : DifferentialPolynomial F 3) = 0 :=
                      by simp [degreeOf_eq_sup]
                    omega), add_zero]
            change 0 < jetDegree g (Fin.last 3); rw [hdg]; exact (mem_filter.mp hg3).2)
          (fun g hgR hpos h0 => by
            have hle : jetDegree g (Fin.last 3) ≤ v0 :=
              (degreeOf_le_of_dvd (some (Fin.last 3)) hgR hR_ne).trans hcR_le
            have hdvd : p ∣ jetDegree g (Fin.last 3) :=
              (CharP.cast_eq_zero_iff F p (jetDegree g (Fin.last 3))).mp h0
            have hple : p ≤ jetDegree g (Fin.last 3) := Nat.le_of_dvd hpos hdvd
            omega)
      have hB_rate :
          (rate n A k (max 10 (b + 2 * (10 * v0 + b * (4 * W / l) - (10 + 3 * b)))) : ℚ) ≤
          (B : ℚ) * rho := by
        have hcost : max 10 (b + 2 * (10 * v0 + b * (4 * W / l) - (10 + 3 * b))) =
            b + 2 * (U - w) := by dsimp [U, w]; exact max_eq_right (by omega)
        rw [hcost]; unfold rate
        rw [show (B : ℚ) * rho = ((B * n : ℕ) : ℚ) / A by dsimp [rho]; push_cast; ring]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : k * (b + 2 * (U - w)) ≤ B := by dsimp [B]; omega
        exact_mod_cast (by
          calc k * n * (b + 2 * (U - w)) = k * (b + 2 * (U - w)) * n := by ring
            _ ≤ B * n := Nat.mul_le_mul_right n h1)
      let cR := jetDegree R (Fin.last 3)
      have hfac_ne : ∀ m : ℕ, m ≤ v0 → (m.factorial : F) ≠ 0 := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm; rw [Nat.factorial_succ, Nat.cast_mul]
          refine mul_ne_zero (fun h0 => ?_) (ihm (by omega))
          have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff F p (m + 1)).mp h0)
          omega
      have hbd := order3_proper_pair_bound (ν := v0) (W := 4 * W / l) (Jf := U) (Jg := U)
        hk5 hkA hAn (by omega) (by omega) (hw_Jr.trans hJr_U)
        (by rw [hM_eq]; exact hs.hM_le_k) hchar_w hbin3 dom y R (separant R (Fin.last 3))
        hR_ne (fun h0 => by
          have hiter0 :
              ∀ m : ℕ, iterPDeriv (some (Fin.last 3)) m (separant R (Fin.last 3)) = 0 := by
            intro m; induction m with
            | zero => exact h0
            | succ m ih => simp only [iterPDeriv, ih, map_zero]
          have htop : iterPDeriv (some (Fin.last 3)) cR R = 0 := by
            have hcomm : ∀ (m : ℕ) (i : JetVariable 3) (P : DifferentialPolynomial F 3),
                iterPDeriv i m (pderiv i P) = iterPDeriv i (m + 1) P := by
              intro m i; induction m with
              | zero => intro _; rfl
              | succ m ihm => intro P; simp only [iterPDeriv, ihm]
            rw [show cR = (cR - 1) + 1 by omega, ← hcomm]
            exact hiter0 (cR - 1)
          rw [iterPDeriv_top (Fin.last 3) R] at htop
          exact mul_ne_zero (fun hc => hfac_ne cR hcR_le (by
            simpa [cR] using congrArg (fun q : DifferentialPolynomial F 3 => q.coeff 0) hc))
            hlc3_ne htop)
        hR_wt ((weightedTotalDegree_pderiv_le_sub (jetWeight 10 b) _ R).trans
          ((Nat.sub_le _ _).trans hR_wt)) hcopR
        (t := cR - 1) (fun i => iterPDeriv (some (Fin.last 3)) (i.val + 2) R)
        (fun i => (weightedTotalDegree_iterPDeriv_le _ _ _ R).trans hR_wt)
        (fun i => iterPDeriv (some (Fin.last 3)) (i.val + 1) R)
        (fun _ => rfl)
        (fun i => (jetTotalDegree_iterPDeriv_le _ _ R).trans
          ((weightedTotalDegree_le_of_dvd jetDegreeWeight (by
            have : (∏ g ∈ fs3, g) ∣ ∏ g ∈ fs, g :=
              prod_dvd_prod_of_subset _ _ _ fun g hg => (mem_filter.mp hg).1
            exact this.trans hfs_dvd) hHF_ne).trans hHF_deg))
        (fun i => (weightedTotalDegree_iterPDeriv_le _ _ _ R).trans
          ((weightedTotalDegree_le_of_dvd (indexWeight 4) (by
            have : (∏ g ∈ fs3, g) ∣ ∏ g ∈ fs, g :=
              prod_dvd_prod_of_subset _ _ _ fun g hg => (mem_filter.mp hg).1
            exact this.trans hfs_dvd) hHF_ne).trans hHF_idx))
        (fun i => (weightedTotalDegree_iterPDeriv_le _ _ _ R).trans hR_wt)
        (fun i P hRP hsP hbef => by
          by_cases hz : i.val = 0
          · rw [hz]; exact hsP
          · have hlt : (⟨i.val - 1, Nat.lt_of_lt_of_le
              (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos) (Nat.le_of_lt i.isLt)⟩ :
              Fin (cR - 1)) < i := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos)
            have h1 := hbef ⟨i.val - 1, Nat.lt_of_lt_of_le
              (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos) (Nat.le_of_lt i.isLt)⟩ hlt
            simpa [show i.val - 1 + 2 = i.val + 1 by omega] using h1)
        S_sing
        (fun P hP => by
          have hPS := (mem_filter.mp hP).1
          refine ⟨(hS_mem P hPS).1, (mem_filter.mp hP).2.1, (mem_filter.mp hP).2.2.1,
            ⟨⟨cR - 2, by omega⟩, ?_⟩, (hS_mem P hPS).2.2⟩
          rw [show cR - 2 + 2 = cR by omega, iterPDeriv_top (Fin.last 3) R]
          change differentialSpecializationHom P
            (C (cR.factorial : F) * topCoeff (Fin.last 3) R) ≠ 0
          rw [map_mul, show differentialSpecializationHom P (C (cR.factorial : F)) =
            Polynomial.C (cR.factorial : F) from aeval_C _ _]
          exact mul_ne_zero (fun hc => hfac_ne cR hcR_le (by
            simpa [cR] using congrArg (fun r : Polynomial F => r.coeff 0) hc))
            (mem_filter.mp hP).2.2.2)
        (Ecost := U) (fun i => (weightedTotalDegree_iterPDeriv_le _ _ _ R).trans hR_wt) hB_rate
      rw [hM_eq, StratifiedPolarIncidence.price_two] at hbd
      have hdg : (((separant R (Fin.last 3)).weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ) ≤
          (U : ℚ) :=
        Nat.cast_le.mpr ((weightedTotalDegree_pderiv_le_sub (jetWeight 10 b) _ R).trans
          ((Nat.sub_le _ _).trans hR_wt))
      have hR_wtQ : ((R.weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ) ≤ (U : ℚ) :=
        Nat.cast_le.mpr hR_wt
      calc (M : ℚ) * (S_sing.card : ℚ)
          ≤ ((R.weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ) *
              (((separant R (Fin.last 3)).weightedTotalDegree (jetWeight 10 b) : ℕ) : ℚ) *
              (((B : ℚ) * rho) ^ 2 + (U : ℚ) * ((B : ℚ) * rho) + (U : ℚ) ^ 2) := hbd
        _ ≤ (U : ℚ) * (U : ℚ) *
              (((B : ℚ) * rho) ^ 2 + (U : ℚ) * ((B : ℚ) * rho) + (U : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hR_wtQ hdg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (by positivity)
        _ = (U : ℚ) ^ 2 * (B : ℚ) ^ 2 * rho ^ 2 +
            (U : ℚ) ^ 3 * (B : ℚ) * rho + (U : ℚ) ^ 4 := by ring
    -- Bound 4: `S_ord2` via `order2_card_le` on `R_ord2`.
    have h4_le : (M : ℚ) * (S_ord2.card : ℚ) ≤
        (M : ℚ) * ((v0 : ℚ) * (B0 : ℚ) ^ 2 * rho ^ 2 +
          ((v0 : ℚ) ^ 2 + (v0 : ℚ) * ((v0 : ℚ) + 1)) * (B0 : ℚ) * rho + (v0 : ℚ) ^ 3) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact order2_card_le hk5 hkA hAn hv0_2
        (fun i h0 hle hc => absurd (Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff F p i).mp hc))
          (by omega))
        (fun i hi1 hik => ⟨fun hc => by
            have hp_dvd : p ∣ i := by
              simpa [Nat.choose_one_right] using (CharP.cast_eq_zero_iff F p _).mp hc
            have := Nat.le_of_dvd (by omega) hp_dvd; omega,
          fun hc => by
            have hp_dvd : p ∣ i.choose 2 := (CharP.cast_eq_zero_iff F p _).mp hc
            have hdvd : i.choose 2 ∣ i.descFactorial 2 :=
              ⟨(2 : ℕ).factorial, by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring⟩
            have hdesc : p ∣ (i - 1) * i := by
              have := hp_dvd.trans hdvd
              simpa [Nat.descFactorial_succ, Nat.descFactorial_zero] using this
            have hp_pr : p.Prime := Fact.out
            rcases hp_pr.dvd_mul.mp hdesc with h | h
            · have := Nat.le_of_dvd (by omega) h; omega
            · have := Nat.le_of_dvd (by omega) h; omega⟩)
        dom y R_ord2 hRord2_ne hRord2_deg S_ord2
        (fun P hP => ⟨(hS_mem P (mem_filter.mp hP).1).1, (mem_filter.mp hP).2,
          (hS_mem P (mem_filter.mp hP).1).2.2⟩)
    -- Combine all 4 bounds and discharge via `CompressedListCertificate.fits`!
    have hM_pos : (0 : ℚ) < M := by dsimp [M, w]; positivity
    have hA_posQ : (0 : ℚ) < A := Nat.cast_pos.mpr hA_pos
    have hcomb : (M : ℚ) * (S.card : ℚ) ≤
        ((Jr * E ^ 2 * (E + 3 * k * (Jr + b)) : ℕ) : ℚ) * rho ^ 3 +
        ((U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2 : ℕ) : ℚ) * rho ^ 2 +
        ((U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0 : ℕ) : ℚ) * rho +
        ((U ^ 4 + M * v0 ^ 3 : ℕ) : ℚ) := by
      have hcard : (S.card : ℚ) ≤ (S_ord2.card : ℚ) + (S_sing.card : ℚ) +
          (S_hi.card : ℚ) + ((fs_lo.biUnion S_G).card : ℚ) := by
        exact_mod_cast (card_le_card hcov).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have hm := mul_le_mul_of_nonneg_left hcard hM_pos.le
      push_cast; linarith
    have hmulA : (M : ℚ) * (A : ℚ) ^ 3 * (S.card : ℚ) ≤
        ((budget * M * A ^ 3 : ℕ) : ℚ) := by
      have hbudQ : ((Jr * E ^ 2 * (E + 3 * k * (Jr + b)) : ℕ) : ℚ) * (n : ℚ) ^ 3 +
          ((U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2 : ℕ) : ℚ) * (n : ℚ) ^ 2 * (A : ℚ) +
          ((U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0 : ℕ) : ℚ) * (n : ℚ) * (A : ℚ) ^ 2 +
          ((U ^ 4 + M * v0 ^ 3 : ℕ) : ℚ) * (A : ℚ) ^ 3 ≤
          ((budget * M * A ^ 3 : ℕ) : ℚ) := by
        have hnat : (Jr * E ^ 2 * (E + 3 * k * (Jr + b))) * n ^ 3 +
            (U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2) * n ^ 2 * A +
            (U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0) * n * A ^ 2 +
            (U ^ 4 + M * v0 ^ 3) * A ^ 3 ≤ budget * M * A ^ 3 := by
          have hl : (Jr * E ^ 2 * (E + 3 * k * (Jr + b))) * n * n * n +
              (U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2) * n * n * A +
              (U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0) * n * A * A +
              (U ^ 4 + M * v0 ^ 3) * A * A * A ≤ budget * M * A * A * A := by
            simpa only [n, k, l, w, M, J, Jr, v0, U, E, B, B0] using hbudget_ineq
          calc (Jr * E ^ 2 * (E + 3 * k * (Jr + b))) * n ^ 3 +
              (U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2) * n ^ 2 * A +
              (U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0) * n * A ^ 2 +
              (U ^ 4 + M * v0 ^ 3) * A ^ 3
              = (Jr * E ^ 2 * (E + 3 * k * (Jr + b))) * n * n * n +
                (U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2) * n * n * A +
                (U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0) * n * A * A +
                (U ^ 4 + M * v0 ^ 3) * A * A * A := by ring
            _ ≤ budget * M * A * A * A := hl
            _ = budget * M * A ^ 3 := by ring
        have hq := (Nat.cast_le (α := ℚ)).mpr hnat
        have hlhs : ((Jr * E ^ 2 * (E + 3 * k * (Jr + b)) : ℕ) : ℚ) * (n : ℚ) ^ 3 +
            ((U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2 : ℕ) : ℚ) * (n : ℚ) ^ 2 * (A : ℚ) +
            ((U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0 : ℕ) : ℚ) * (n : ℚ) * (A : ℚ) ^ 2 +
            ((U ^ 4 + M * v0 ^ 3 : ℕ) : ℚ) * (A : ℚ) ^ 3 =
            (((Jr * E ^ 2 * (E + 3 * k * (Jr + b))) * n ^ 3 +
              (U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2) * n ^ 2 * A +
              (U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0) * n * A ^ 2 +
              (U ^ 4 + M * v0 ^ 3) * A ^ 3 : ℕ) : ℚ) := by push_cast; ring
        rw [hlhs]; exact hq
      have h1 := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hA_posQ.le 3)
      have hrho3 : rho ^ 3 * (A : ℚ) ^ 3 = (n : ℚ) ^ 3 := by dsimp [rho]; field_simp
      have hrho2 : rho ^ 2 * (A : ℚ) ^ 3 = (n : ℚ) ^ 2 * (A : ℚ) := by dsimp [rho]; field_simp
      have hrho1 : rho * (A : ℚ) ^ 3 = (n : ℚ) * (A : ℚ) ^ 2 := by dsimp [rho]; field_simp
      have heq_r :
          (((Jr * E ^ 2 * (E + 3 * k * (Jr + b)) : ℕ) : ℚ) * rho ^ 3 +
          ((U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2 : ℕ) : ℚ) * rho ^ 2 +
          ((U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0 : ℕ) : ℚ) * rho +
          ((U ^ 4 + M * v0 ^ 3 : ℕ) : ℚ)) * (A : ℚ) ^ 3 =
          ((Jr * E ^ 2 * (E + 3 * k * (Jr + b)) : ℕ) : ℚ) * (n : ℚ) ^ 3 +
          ((U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2 : ℕ) : ℚ) * (n : ℚ) ^ 2 * (A : ℚ) +
          ((U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0 : ℕ) : ℚ) * (n : ℚ) * (A : ℚ) ^ 2 +
          ((U ^ 4 + M * v0 ^ 3 : ℕ) : ℚ) * (A : ℚ) ^ 3 := by
        calc _ = ((Jr * E ^ 2 * (E + 3 * k * (Jr + b)) : ℕ) : ℚ) * (rho ^ 3 * (A : ℚ) ^ 3) +
              ((U * J * B ^ 2 + U ^ 2 * B ^ 2 + M * v0 * B0 ^ 2 : ℕ) : ℚ) *
                (rho ^ 2 * (A : ℚ) ^ 3) +
              ((U ^ 3 * B + M * (v0 ^ 2 + v0 * (v0 + 1)) * B0 : ℕ) : ℚ) *
                (rho * (A : ℚ) ^ 3) +
              ((U ^ 4 + M * v0 ^ 3 : ℕ) : ℚ) * (A : ℚ) ^ 3 := by ring
          _ = _ := by rw [hrho3, hrho2, hrho1]; ring
      calc (M : ℚ) * (A : ℚ) ^ 3 * (S.card : ℚ)
          = (M : ℚ) * (S.card : ℚ) * (A : ℚ) ^ 3 := by ring
        _ ≤ _ := h1
        _ = _ := heq_r
        _ ≤ _ := hbudQ
    have hMA_pos : (0 : ℚ) < (M : ℚ) * (A : ℚ) ^ 3 := mul_pos hM_pos (pow_pos hA_posQ 3)
    have hmulA' : (M : ℚ) * (A : ℚ) ^ 3 * (S.card : ℚ) ≤
        (M : ℚ) * (A : ℚ) ^ 3 * (budget : ℚ) := by
      have : ((budget * M * A ^ 3 : ℕ) : ℚ) = (M : ℚ) * (A : ℚ) ^ 3 * (budget : ℚ) := by
        push_cast; ring
      linarith
    exact le_of_mul_le_mul_left hmulA' hMA_pos
  have hfin : (ReedSolomon.closePolynomialSet dom y k A).Finite :=
    Set.finite_of_forall_finset_card_le fun S hS => by
      have hq : (S.card : ℚ) ≤ (budget : ℚ) := hS_bound S hS
      exact (Nat.cast_le (α := ℚ).mp hq).trans hp
  refine ⟨hfin, ?_⟩
  have hc : (hfin.toFinset.card : ℚ) ≤ (p / 2 ^ 128 : ℕ) :=
    (hS_bound hfin.toFinset (by simp)).trans (by exact_mod_cast hp)
  have hnc : (ReedSolomon.closePolynomialSet dom y k A).ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
  rw [show ReedSolomon.closePolynomialSet dom y (2 ^ 30 / den) A =
    ReedSolomon.closePolynomialSet dom y k A from rfl, hnc]
  exact_mod_cast hc

/-- Unconditional arbitrary-width bound over prime fields `p` with `budget ≤ p / 2^128`. -/
theorem OutputSound.all_width {den m W v h b c B' A L R N tT tEnd budget : ℕ}
    {segs : List (Bool × Bool × ℕ × ℕ × ℕ × ℕ)}
    (hs : OutputSound den m W v h b c B' A L R N tT tEnd segs budget)
    {p : ℕ} [Fact p.Prime] (hp : budget ≤ p / 2 ^ 128)
    (dom : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code dom (2 ^ 30 / den) : Set (Fin (2 ^ 30) → ZMod p)))
      (1 - (A : ℝ) / 2 ^ 30) ≤ ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  let φ := algebraMap (ZMod p) (RatFunc (ZMod p))
  have hch : ringChar (RatFunc (ZMod p)) = p := ringChar.eq _ p
  exact (ReedSolomon.Lambda_interleaved_le_ratFunc dom _ width _).trans
    (hs.scalar hp hch (dom.trans ⟨φ, φ.injective⟩))

end
end ProximityGap.FrobeniusListFactor
