/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticTaylorParent
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderOriginBlocks

/-! # Shared parents for genuine third-order Taylor blocks

This extends the second-order common-parent argument to four homogeneous
variables. The cubic is the third-order pivot from `mca-third-flags.md`;
no originality is claimed for that identity. Arbitrary finite source and
residual supports are allowed, including extra exponent caps. The resulting
inequality is a local rank bound, not a production list or MCA endpoint.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdTaylorParent
open MvPolynomial Module LinearMap Finset
noncomputable section
variable {K : Type*} [CommRing K]

/-- True third-order Taylor substitution. -/
def taylor : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  bind₁ ![X 0 - X 1 + X 2 - X 3, X 0, X 1, X 2]

/-- Output weights on `(V,B,C,E)`. -/
def outputWeight : Fin 4 → ℕ := ![0,1,2,3]

/-- The third-order cubic pivot, not the second-order cubic. -/
def cubic : MvPolynomial (Fin 4) K :=
  X 0 ^ 2 * X 3 + X 0 ^ 2 * X 2 - 2 * X 0 * X 1 * X 2 -
    X 0 * X 1 ^ 2 + X 1 ^ 3

/-- Integral cancellation exposes output order three. -/
theorem cubic_image : taylor (cubic : MvPolynomial (Fin 4) K) =
    X 3 * (X 0 ^ 2 + 2 * X 1 ^ 2 + X 1 * X 3 + X 2 * X 3 -
      2 * X 2 ^ 2 - 2 * X 2 * X 0) + X 1 ^ 3 -
    X 1 * X 2 * (X 1 + X 2 + 2 * X 0) + X 2 ^ 2 * (X 2 + 2 * X 0) := by
  simp [cubic,taylor, map_ofNat]
  ring

theorem cubic_ne_zero [Nontrivial K] : (cubic : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval ![0,1,0,0]) h
  simp [cubic] at hh

/-- Each cubic power supplies three units of output order over every ring. -/
theorem cubic_order (k : ℕ) : taylor (cubic ^ k : MvPolynomial (Fin 4) K) ∈
    restrictWeightedOrder outputWeight (3 * k) := by
  rw [map_pow,cubic_image,Nat.mul_comm 3 k]
  apply pow_mem_restrictWeightedOrder
  apply Submodule.add_mem
  · apply Submodule.sub_mem
    · apply Submodule.add_mem
      · apply mul_mem_restrictWeightedOrder (a := 3) (b := 0)
        · exact X_mem_restrictWeightedOrder outputWeight (3 : Fin 4) (by decide)
        · rw [restrictWeightedOrder_zero]; trivial
      · simpa using pow_mem_restrictWeightedOrder
          (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 4)
            (by decide : 1 ≤ outputWeight 1)) 3
    · apply mul_mem_restrictWeightedOrder (a := 3) (b := 0)
      · exact mul_mem_restrictWeightedOrder
          (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 4)
            (by decide : 1 ≤ outputWeight 1))
          (X_mem_restrictWeightedOrder (R := K) outputWeight (2 : Fin 4)
            (by decide : 2 ≤ outputWeight 2))
      · rw [restrictWeightedOrder_zero]; trivial
  · apply mul_mem_restrictWeightedOrder (a := 3) (b := 0)
    · exact restrictWeightedOrder_anti _ (by decide : 3 ≤ 4)
        (pow_mem_restrictWeightedOrder
          (X_mem_restrictWeightedOrder (R := K) outputWeight (2 : Fin 4)
            (by decide : 2 ≤ outputWeight 2)) 2)
    · rw [restrictWeightedOrder_zero]; trivial

/-- Shared residual truncation, with saturated natural subtraction. -/
theorem polynomial_parent_rank {F : Type*} [Field F]
    (S U : Submodule F (MvPolynomial (Fin 4) F)) [Module.Finite F S] [Module.Finite F U]
    (P : MvPolynomial (Fin 4) F) (s c : ℕ) (hne : P ≠ 0)
    (horder : taylor P ∈ restrictWeightedOrder outputWeight s)
    (hS : ∀ Q ∈ U, P * Q ∈ S) :
    finrank F (LinearMap.range ((weightedTruncation outputWeight c).comp
      taylor.toLinearMap |>.domRestrict S)) + finrank F U ≤
    finrank F S + finrank F (LinearMap.range
      ((weightedTruncation outputWeight (c - s)).comp taylor.toLinearMap |>.domRestrict U)) := by
  let parent : U →ₗ[F] S := ((LinearMap.mulLeft F P).domRestrict U).codRestrict S
    (fun Q => hS Q.val Q.property)
  apply QuadraticTaylorParent.parent_rank _ parent _
  · intro a b hab
    exact Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val hab))
  · intro Q hQ
    change weightedTruncation outputWeight c (taylor (P * Q.val)) = 0
    rw [map_mul]
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti outputWeight (by omega)
      (mul_mem_restrictWeightedOrder horder
        ((weightedTruncation_eq_zero_iff _ _ _).mp hQ))

abbrev Exp := Fin 4 →₀ ℕ

/-- Dense encoding of a homogeneous four-variable monomial. -/
def exponent (a b c d : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![a,b,c,d]

private theorem cubic_monomials {F : Type*} [Field F] :
    (cubic : MvPolynomial (Fin 4) F) =
      monomial (exponent 2 0 0 1) 1 + monomial (exponent 2 0 1 0) 1 -
      monomial (exponent 1 1 1 0) 2 - monomial (exponent 1 2 0 0) 1 +
      monomial (exponent 0 3 0 0) 1 := by
  simp [cubic, monomial_eq, Finsupp.prod_fintype, exponent, Fin.prod_univ_succ, map_ofNat]
  ring

private theorem cubic_support {F : Type*} [Field F] {e : Exp}
    (h : e ∈ (cubic : MvPolynomial (Fin 4) F).support) :
    e 0 + e 1 + e 2 + e 3 = 3 ∧ e 2 + e 3 ≤ 1 ∧
      2 ≤ e 1 + 2 * e 2 + 3 * e 3 ∧ e 1 + 2 * e 2 + 3 * e 3 ≤ 3 := by
  rw [cubic_monomials] at h
  rcases mem_union.mp (support_add h) with h | h
  · rcases mem_union.mp (support_sub (Fin 4) _ _ h) with h | h
    · rcases mem_union.mp (support_sub (Fin 4) _ _ h) with h | h
      · rcases mem_union.mp (support_add h) with h | h
        · have he := mem_singleton.mp (support_monomial_subset h)
          subst e; simp [exponent]
        · have he := mem_singleton.mp (support_monomial_subset h)
          subst e; simp [exponent]
      · have he := mem_singleton.mp (support_monomial_subset h)
        subst e; simp [exponent]
    · have he := mem_singleton.mp (support_monomial_subset h)
      subst e; simp [exponent]
  · have he := mem_singleton.mp (support_monomial_subset h)
    subst e; simp [exponent]

/-- Every power has a narrow derivative strip and a joint high-jet cap. -/
theorem cubic_power_support {F : Type*} [Field F] (k : ℕ) {e : Exp}
    (h : e ∈ (cubic ^ k : MvPolynomial (Fin 4) F).support) :
    e 0 + e 1 + e 2 + e 3 = 3 * k ∧ e 2 + e 3 ≤ k ∧
      2 * k ≤ e 1 + 2 * e 2 + 3 * e 3 ∧ e 1 + 2 * e 2 + 3 * e 3 ≤ 3 * k := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h)
    have := ih ha
    have := cubic_support hb
    simp only [Finsupp.add_apply]
    omega

/-- First Taylor difference; it uses no high-jet exponent. -/
def difference : MvPolynomial (Fin 4) K := X 0 - X 1

theorem difference_ne_zero [Nontrivial K] : (difference : MvPolynomial (Fin 4) K) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval ![0,1,0,0]) h
  simp [difference] at hh

theorem difference_order (h : ℕ) : taylor (difference ^ h : MvPolynomial (Fin 4) K) ∈
    restrictWeightedOrder outputWeight h := by
  have he : taylor (difference : MvPolynomial (Fin 4) K) =
      -X 1 + X 2 - X 3 := by simp [difference,taylor]; ring
  rw [map_pow,he]
  simpa using pow_mem_restrictWeightedOrder
    (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.neg_mem _ (X_mem_restrictWeightedOrder (R := K) outputWeight
        (1 : Fin 4) (by decide : 1 ≤ outputWeight 1)))
      (X_mem_restrictWeightedOrder (R := K) outputWeight
        (2 : Fin 4) (by decide : 1 ≤ outputWeight 2)))
      (X_mem_restrictWeightedOrder (R := K) outputWeight
        (3 : Fin 4) (by decide : 1 ≤ outputWeight 3))) h

theorem difference_power_support {F : Type*} [Field F] (h : ℕ) {e : Exp}
    (he : e ∈ (difference ^ h : MvPolynomial (Fin 4) F).support) :
    e 0 + e 1 = h ∧ e 2 = 0 ∧ e 3 = 0 := by
  induction h generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp
  | succ h ih =>
    rw [pow_succ] at he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ he)
    have hh := ih ha
    rcases mem_union.mp (support_sub (Fin 4) _ _ hb) with hb | hb
    · have : b = Finsupp.single 0 1 := by simpa only [support_X,mem_singleton] using hb
      subst b
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      norm_num
      omega
    · have : b = Finsupp.single 1 1 := by simpa only [support_X,mem_singleton] using hb
      subst b
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      norm_num
      omega

/-- Mixed parent: the first difference costs no high-jet degree. -/
def mixed (h k : ℕ) : MvPolynomial (Fin 4) K := cubic ^ k * difference ^ h

theorem mixed_ne_zero {F : Type*} [Field F] (h k : ℕ) :
    (mixed h k : MvPolynomial (Fin 4) F) ≠ 0 :=
  mul_ne_zero (pow_ne_zero k cubic_ne_zero) (pow_ne_zero h difference_ne_zero)

theorem mixed_order (h k : ℕ) : taylor (mixed h k : MvPolynomial (Fin 4) K) ∈
    restrictWeightedOrder outputWeight (3 * k + h) := by
  rw [mixed,map_mul]
  exact mul_mem_restrictWeightedOrder (cubic_order k) (difference_order h)

theorem mixed_support {F : Type*} [Field F] (h k : ℕ) {e : Exp}
    (he : e ∈ (mixed h k : MvPolynomial (Fin 4) F).support) :
    e 0 + e 1 + e 2 + e 3 = 3 * k + h ∧ e 2 + e 3 ≤ k ∧
      2 * k ≤ e 1 + 2 * e 2 + 3 * e 3 ∧ e 1 + 2 * e 2 + 3 * e 3 ≤ 3 * k + h := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ he)
  have := cubic_power_support k ha
  have := difference_power_support h hb
  simp only [Finsupp.add_apply]
  omega

private theorem total_weight (e : Exp) :
    e.weight (fun _ => (1 : ℕ)) = e 0 + e 1 + e 2 + e 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ]
  omega

private theorem output_weight (e : Exp) :
    e.weight outputWeight = e 1 + 2 * e 2 + 3 * e 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ, outputWeight]
  omega

/-- All output monomials of one total degree below the specified contact weight. -/
def outputs (t c : ℕ) : Set Exp := {e | e 0 + e 1 + e 2 + e 3 = t ∧ e 1 + 2 * e 2 + 3 * e 3 < c}

private def outputsEquiv (t c : ℕ) : outputs t c ≃ ThirdOrderOriginBlocks.Slice3 t 0 c where
  toFun e := ⟨(e.val 1,e.val 2,e.val 3), by have := e.property; dsimp [outputs] at *; omega⟩
  invFun q := ⟨exponent (t - q.val.1 - q.val.2.1 - q.val.2.2) q.val.1 q.val.2.1 q.val.2.2, by
    have h := q.property
    simp [outputs, exponent]
    omega⟩
  left_inv e := by
    apply Subtype.ext
    ext k
    have h := e.property
    fin_cases k <;> simp [exponent, outputs] at *; omega
  right_inv q := by
    apply Subtype.ext
    simp [exponent]

instance (t c : ℕ) : Fintype (outputs t c) := Fintype.ofEquiv _ (outputsEquiv t c).symm

theorem outputs_card (t c : ℕ) :
    Fintype.card (outputs t c) = ThirdOrderOriginBlocks.countBelow3 t c := by
  rw [Fintype.card_congr (outputsEquiv t c), ThirdOrderOriginBlocks.card_slice3]
  simp [ThirdOrderOriginBlocks.countBelow3_zero]

private theorem taylor_homogeneous {F : Type*} [Field F] {P : MvPolynomial (Fin 4) F}
    {t : ℕ} (hP : P.IsWeightedHomogeneous (fun _ => (1 : ℕ)) t) :
    (taylor P).IsWeightedHomogeneous (fun _ => (1 : ℕ)) t := by
  apply hP.bind₁
  intro i
  fin_cases i
  · exact (((isWeightedHomogeneous_X F _ (0 : Fin 4)).sub
      (isWeightedHomogeneous_X F _ (1 : Fin 4))).add
      (isWeightedHomogeneous_X F _ (2 : Fin 4))).sub
      (isWeightedHomogeneous_X F _ (3 : Fin 4))
  · exact isWeightedHomogeneous_X F _ (0 : Fin 4)
  · exact isWeightedHomogeneous_X F _ (1 : Fin 4)
  · exact isWeightedHomogeneous_X F _ (2 : Fin 4)

/-- A homogeneous residual map has only the indicated low-weight output coefficients. -/
theorem residual_rank {F : Type*} [Field F] (U : Finset Exp) (t c : ℕ)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 + e 3 = t) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (U : Set Exp)))) ≤
      ThirdOrderOriginBlocks.countBelow3 t c := by
  let S := restrictSupport F (outputs t c)
  have hfinite : Module.Finite F S := Module.Finite.of_basis (basisRestrictSupport F _)
  have hdim : finrank F S = ThirdOrderOriginBlocks.countBelow3 t c := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _), outputs_card]
  rw [← hdim]
  apply Submodule.finrank_mono
  rintro Q ⟨P,rfl⟩
  change ∀ e ∈ (weightedTruncation outputWeight c (taylor P.val)).support, e ∈ outputs t c
  intro e he
  have hn := mem_support_iff.mp he
  change (weightedTruncation outputWeight c (taylor P.val)).coeff e ≠ 0 at hn
  rw [coeff_weightedTruncation] at hn
  split_ifs at hn with hc
  · have hP : P.val.IsWeightedHomogeneous (fun _ => (1 : ℕ)) t := by
      intro u hu
      rw [total_weight]
      exact ht u (P.property (mem_support_iff.mpr hu))
    have heq := taylor_homogeneous hP hn
    rw [total_weight] at heq
    rw [output_weight] at hc
    exact ⟨heq,hc⟩
  · exact False.elim (hn rfl)

/-- The finite common-parent bound; all parent multiples may be charged together. -/
theorem finite_polynomial_parent_rank {F : Type*} [Field F] (S U : Finset Exp)
    (P : MvPolynomial (Fin 4) F) (s t c : ℕ)
    (hne : P ≠ 0) (horder : taylor P ∈ restrictWeightedOrder outputWeight s)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 + e 3 = t)
    (hS : ∀ e ∈ U, (P * monomial e (1 : F)).support ⊆ S) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) + U.card ≤
      S.card + ThirdOrderOriginBlocks.countBelow3 t (c - s) := by
  have hmem : ∀ Q ∈ restrictSupport F (U : Set Exp),
      P * Q ∈ restrictSupport F (S : Set Exp) := by
    intro Q hQ
    rw [Q.as_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : P * monomial e (1 : F) ∈ restrictSupport F (S : Set Exp) :=
      hS e (hQ he)
    have hh' := (restrictSupport F (S : Set Exp)).smul_mem (Q.coeff e) hh
    simpa only [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one] using hh'
  let _ : Module.Finite F (restrictSupport F (S : Set Exp)) :=
    Module.Finite.of_basis (basisRestrictSupport F _)
  let _ : Module.Finite F (restrictSupport F
    (U : Set Exp)) := Module.Finite.of_basis (basisRestrictSupport F _)
  have h := polynomial_parent_rank (restrictSupport F (S : Set Exp))
    (restrictSupport F (U : Set Exp)) P s c hne horder hmem
  have hdim (V : Finset Exp) : finrank F (restrictSupport F (V : Set Exp)) = V.card := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hdim, hdim] at h
  exact h.trans (Nat.add_le_add_left (residual_rank U t (c - s) ht) _)


/-- One cubic residual system controls all parent multiples at once. -/
theorem cubic_rank {F : Type*} [Field F] (S U : Finset Exp) (k t c : ℕ)
    (ht : ∀ e ∈ U, e 0 + e 1 + e 2 + e 3 = t)
    (hS : ∀ e ∈ U, (cubic ^ k * monomial e (1 : F)).support ⊆ S) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) + U.card ≤
      S.card + ThirdOrderOriginBlocks.countBelow3 t (c - 3 * k) :=
  finite_polynomial_parent_rank S U (cubic ^ k) (3 * k) t c
    (pow_ne_zero k cubic_ne_zero) (cubic_order k) ht hS

#print axioms cubic_image
#print axioms cubic_ne_zero
#print axioms cubic_order
#print axioms cubic_power_support
#print axioms difference_ne_zero
#print axioms difference_order
#print axioms difference_power_support
#print axioms mixed_ne_zero
#print axioms mixed_order
#print axioms mixed_support
#print axioms polynomial_parent_rank
#print axioms outputs_card
#print axioms residual_rank
#print axioms finite_polynomial_parent_rank
#print axioms cubic_rank
end
end ProximityGap.ThirdTaylorParent
