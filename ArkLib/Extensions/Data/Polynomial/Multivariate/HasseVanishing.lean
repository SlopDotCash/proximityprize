/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from SinatrasC's KoalaBear lower submission, Jet4_HasseOrder.lean,
proximity-prize/proximity-prize@4533893ea5c4fb012e057c68fb3f2381b0ceac26.
This version uses ArkLib's Taylor map and Hasse derivative over commutative rings.
-/

import ArkLib.Data.Polynomial.Multivariate.HasseDerivative
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Hasse cuts and vanishing at prime ideals

Over a perfect field, if all Hasse derivatives of order below `d` belong to a prime ideal,
the polynomial belongs to the `d`th power of the maximal ideal after localization.
If local membership fails, a derivative outside the prime has minimal order and a
corresponding degree drop.
The proofs work in positive characteristic and require no division by factorials.

## Main statements

* `hasseDeriv_totalDegree_le_sub` bounds the degree after differentiation.
* `mem_maximalIdeal_pow_of_vanishesTo` converts derivative conditions to local vanishing.
* `exists_hasse_cut_of_not_mem_maximalIdeal_pow` gives a minimal derivative and degree bound.
-/

namespace ArkLib.MvPolynomial

open _root_.MvPolynomial
open scoped BigOperators

noncomputable section

/-- Total multi-index order `|α| = ∑ i, α i`. -/
def multiOrder {n : ℕ} (α : Fin n →₀ ℕ) : ℕ :=
  α.sum fun _ k => k

/-- The zero multi-index has order zero. -/
@[simp]
theorem multiOrder_zero {n : ℕ} : multiOrder (0 : Fin n →₀ ℕ) = 0 := by
  simp [multiOrder]

/-- Multi-index order is additive. -/
theorem multiOrder_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    multiOrder (α + β) = multiOrder α + multiOrder β := by
  classical
  simp only [multiOrder]
  rw [Finsupp.sum_add_index'] <;> simp

/-- Sum over all variables instead of the support. -/
theorem multiOrder_eq_sum_univ {n : ℕ} (α : Fin n →₀ ℕ) :
    multiOrder α = ∑ i : Fin n, α i := by
  simp [multiOrder, Finsupp.sum_fintype]

private theorem prod_monomial_finset {σ R ι : Type*} [CommRing R]
    (s : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

/-- Explicit monomial-coefficient formula for `hasseDeriv α P`:
`(hasseDeriv α P).coeff m = (∏ i, (m i + α i).choose (α i)) * P.coeff (m + α)`. -/
theorem coeff_hasseDeriv {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (hasseDeriv α P).coeff m =
      ((∏ i : Fin n, (m i + α i).choose (α i) : ℕ) : R) * P.coeff (m + α) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : taylor (MvPolynomial.monomial d c) =
        MvPolynomial.C (MvPolynomial.C c) *
          ∏ i : Fin n, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i) ^ d i := by
      rw [MvPolynomial.monomial_eq, map_mul]
      congr 1
      · simp [taylor]
      · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        exact Finset.prod_congr rfl fun i _ => by simp [taylor]
    have hbin : ∀ i : Fin n,
        (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
          MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^ d i =
        ∑ k ∈ Finset.range (d i + 1),
          MvPolynomial.monomial (Finsupp.single i k)
            (MvPolynomial.monomial (Finsupp.single i (d i - k)) (((d i).choose k : ℕ) : R)) := by
      intro i
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        mul_comm (MvPolynomial.monomial (Finsupp.single i k) _), MvPolynomial.C_mul_monomial,
        mul_one, mul_comm, ← map_natCast MvPolynomial.C, MvPolynomial.C_mul_monomial,
        ← map_natCast MvPolynomial.C, MvPolynomial.C_mul_monomial, mul_one]
    have hprod :
        ∏ i : Fin n, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
          MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^ d i =
        ∑ f : ∀ i : Fin n, Fin (d i + 1),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (f i).val)
            (MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i => d i - (f i).val)
              ((∏ i : Fin n, (d i).choose (f i).val : ℕ) : R)) := by
      calc
        ∏ i : Fin n, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
            MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) ^ d i
          = ∏ i : Fin n, ∑ k : Fin (d i + 1),
              MvPolynomial.monomial (Finsupp.single i k.val)
                (MvPolynomial.monomial (Finsupp.single i (d i - k.val))
                  (((d i).choose k.val : ℕ) : R)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hbin i, Fin.sum_univ_eq_sum_range
              (fun k => MvPolynomial.monomial (Finsupp.single i k)
                (MvPolynomial.monomial (Finsupp.single i (d i - k)) (((d i).choose k : ℕ) : R)))]
        _ = ∑ f : ∀ i : Fin n, Fin (d i + 1),
              ∏ i : Fin n, MvPolynomial.monomial (Finsupp.single i (f i).val)
                (MvPolynomial.monomial (Finsupp.single i (d i - (f i).val))
                  (((d i).choose (f i).val : ℕ) : R)) := Fintype.prod_sum _
        _ = _ := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [prod_monomial_finset, prod_monomial_finset]
            have h1 : (∑ i : Fin n, Finsupp.single i (f i).val) =
                Finsupp.equivFunOnFinite.symm fun i => (f i).val :=
              Finsupp.ext fun i => by simp [Finsupp.single_apply]
            have h2 : (∑ i : Fin n, Finsupp.single i (d i - (f i).val)) =
                Finsupp.equivFunOnFinite.symm fun i => d i - (f i).val := by
              refine Finsupp.ext fun i => ?_
              have hsum_app : (∑ x : Fin n, Finsupp.single x (d x - (f x).val)) i =
                  ∑ x : Fin n, (Finsupp.single x (d x - (f x).val)) i :=
                map_sum (Finsupp.applyAddHom i) _ _
              rw [hsum_app, Finset.sum_eq_single i]
              · simp
              · intro x _ hxi; simp [hxi]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [h1, h2, Nat.cast_prod]
    change ((taylor (MvPolynomial.monomial d c)).coeff α).coeff m = _
    rw [hmon, hprod, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    by_cases hdm : m + α = d
    · subst hdm
      have hαlt : ∀ i : Fin n, α i < (m + α) i + 1 := fun i => by
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      let f₀ : ∀ i : Fin n, Fin ((m + α) i + 1) := fun i => ⟨α i, hαlt i⟩
      rw [Finset.sum_eq_single f₀]
      · rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        have heq : (Finsupp.equivFunOnFinite.symm fun i => (f₀ i).val) = α := by
          ext i; simp [f₀]
        rw [ite_eq_left heq, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        have heqm : (Finsupp.equivFunOnFinite.symm fun i => (m + α) i - (f₀ i).val) = m := by
          ext i; simp [f₀]
        rw [ite_eq_left heqm, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_comm]
        simp [f₀]
      · intro f _ hf
        rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        split_ifs with h
        · exfalso
          apply hf
          funext i
          apply Fin.ext
          have hi := congrFun (congrArg DFunLike.coe h) i
          simpa [f₀] using hi
        · simp
      · intro h; exact absurd (Finset.mem_univ f₀) h
    · rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hdm), mul_zero]
      apply Finset.sum_eq_zero
      intro f _
      rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1
      · rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        split_ifs with h2
        · exfalso
          apply hdm
          ext i
          have hi1 : (f i).val = α i := by
            have := congrFun (congrArg DFunLike.coe h1) i
            simpa using this
          have hi2 : d i - (f i).val = m i := by
            have := congrFun (congrArg DFunLike.coe h2) i
            simpa using this
          have hle : (f i).val ≤ d i := Nat.lt_succ_iff.mp (f i).isLt
          simp only [Finsupp.coe_add, Pi.add_apply]
          omega
        · rfl
      · simp
  | add P Q ihP ihQ =>
    rw [hasseDeriv_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [ihP, ihQ, mul_add]

/-- Each surviving exponent comes from a monomial shifted by the derivative index. -/
theorem mem_support_hasseDeriv {n : ℕ} {R : Type*} [CommRing R]
    {α : Fin n →₀ ℕ} {P : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hm : m ∈ (hasseDeriv α P).support) : m + α ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hm (by rw [h, mul_zero])

/-- A Hasse derivative drops total degree by at least its order, using truncated subtraction. -/
theorem hasseDeriv_totalDegree_le_sub {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    (hasseDeriv α P).totalDegree ≤ P.totalDegree - multiOrder α := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hma := mem_support_hasseDeriv hm
  have hle : multiOrder (m + α) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hma
  rw [multiOrder_add] at hle
  change multiOrder m ≤ P.totalDegree - multiOrder α
  omega

/-- Taking a Hasse derivative cannot increase total degree. -/
theorem hasseDeriv_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    (hasseDeriv α P).totalDegree ≤ P.totalDegree :=
  (hasseDeriv_totalDegree_le_sub α P).trans (Nat.sub_le _ _)

/-- A base-ring map commutes with the Hasse derivative. -/
theorem hasseDeriv_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (α : Fin n →₀ ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map f (hasseDeriv α P) = hasseDeriv α (MvPolynomial.map f P) := by
  ext m
  rw [MvPolynomial.coeff_map, coeff_hasseDeriv, coeff_hasseDeriv,
    MvPolynomial.coeff_map, map_mul, map_natCast]

/-- All Hasse derivatives of order strictly below `r` lie in `P`. -/
def VanishesTo {n : ℕ} {k : Type*} [CommRing k]
    (P : Ideal (MvPolynomial (Fin n) k)) (Q : MvPolynomial (Fin n) k) (r : ℕ) : Prop :=
  ∀ α : Fin n →₀ ℕ, α.sum (fun _ c => c) < r → hasseDeriv α Q ∈ P

/-- Vanishing to high order implies vanishing to every lower order. -/
theorem vanishesTo_mono {n : ℕ} {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (h : VanishesTo P Q r₂) : VanishesTo P Q r₁ :=
  fun α hα => h α (lt_of_lt_of_le hα hle)

/-- Vanishing orders add under multiplication. -/
theorem vanishesTo_mul {n : ℕ} {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q₁ Q₂ : MvPolynomial (Fin n) k} {r₁ r₂ : ℕ}
    (h₁ : VanishesTo P Q₁ r₁) (h₂ : VanishesTo P Q₂ r₂) :
    VanishesTo P (Q₁ * Q₂) (r₁ + r₂) := by
  classical
  intro α hα
  rw [hasseDeriv_mul]
  refine P.sum_mem fun xy hxy => ?_
  have hsum : multiOrder xy.1 + multiOrder xy.2 = multiOrder α := by
    rw [← multiOrder_add, Finset.mem_antidiagonal.mp hxy]
  change multiOrder α < r₁ + r₂ at hα
  by_cases hlt : multiOrder xy.1 < r₁
  · exact P.mul_mem_right _ (h₁ xy.1 hlt)
  · have h2 : xy.2.sum (fun _ c => c) < r₂ := by
      change multiOrder xy.2 < r₂
      omega
    exact P.mul_mem_left _ (h₂ xy.2 h2)

/-- A power raises the guaranteed vanishing order by the same factor. -/
theorem vanishesTo_pow {n : ℕ} {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {r : ℕ}
    (h : VanishesTo P Q r) (m : ℕ) : VanishesTo P (Q ^ m) (m * r) := by
  induction m with
  | zero =>
    intro α hα
    omega
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact vanishesTo_mul ih h

/-- A minimal proper cut picks `α` of minimal order `s = |α| < r`
so `D^α Q ∉ P`, `D^β Q ∈ P` for all `|β| < s`, and
`totalDegree (D^α Q) ≤ Q.totalDegree - s`. -/
theorem exists_minimal_proper_hasse_cut {n : ℕ} {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin n) k)} {Q : MvPolynomial (Fin n) k} {r : ℕ}
    (hnot : ¬ VanishesTo P Q r) :
    ∃ (α : Fin n →₀ ℕ),
      multiOrder α < r ∧
      hasseDeriv α Q ∉ P ∧
      VanishesTo P Q (multiOrder α) ∧
      (hasseDeriv α Q).totalDegree ≤ Q.totalDegree - multiOrder α := by
  classical
  have hex : ∃ s : ℕ, ∃ α : Fin n →₀ ℕ,
      multiOrder α = s ∧ s < r ∧ hasseDeriv α Q ∉ P := by
    unfold VanishesTo at hnot
    push Not at hnot
    obtain ⟨α, hα, hmem⟩ := hnot
    exact ⟨multiOrder α, α, rfl, hα, hmem⟩
  let s := Nat.find hex
  obtain ⟨α, hαs, hsr, hmem⟩ := Nat.find_spec hex
  refine ⟨α, hαs ▸ hsr, hmem, ?_, hasseDeriv_totalDegree_le_sub α Q⟩
  intro β hβ
  by_contra hβmem
  have hlt : multiOrder β < s := by
    change β.sum (fun _ c => c) < Nat.find hex
    rwa [← hαs]
  exact Nat.find_min hex hlt ⟨β, rfl, hlt.trans hsr, hβmem⟩

/-! ### Local Vanishing (`m_P^r`) from Hasse Vanishing over Perfect Fields -/

private theorem increment_prod_eq_zero {n : ℕ} {B : Type*} [CommRing B]
    {J : Ideal B} {d : ℕ} (hJ : J ^ d = ⊥) {t : Fin n → B} (ht : ∀ i, t i ∈ J)
    (α : Fin n →₀ ℕ) (hα : d ≤ multiOrder α) : (α.prod fun i c => t i ^ c) = 0 := by
  classical
  apply Ideal.mem_bot.mp
  rw [← hJ]
  apply Ideal.pow_le_pow_right hα
  have hp := Ideal.prod_mem_prod (s := α.support)
    (I := fun i => J ^ α i) (x := fun i => t i ^ α i)
    (fun i _ => Ideal.pow_mem_pow (ht i) (α i))
  rw [Finset.prod_pow_eq_pow_sum] at hp
  exact hp

private theorem eval_eq_zero_of_hasse {K B C : Type*} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [Algebra.FormallySmooth K C] {n : ℕ}
    (φ : MvPolynomial (Fin n) K →ₐ[K] B) (ρ : B →ₐ[K] C) (hρ : Function.Surjective ρ)
    (F : MvPolynomial (Fin n) K) (d : ℕ) (hJ : RingHom.ker ρ.toRingHom ^ d = ⊥)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → ρ (φ (hasseDeriv α F)) = 0) :
    φ F = 0 := by
  classical
  let J := RingHom.ker ρ.toRingHom
  have hnil : IsNilpotent J := ⟨d, hJ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K C) ρ hρ hnil
  have hs (x : C) : ρ (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K C) ρ hρ hnil x
  let r := ρ.comp φ
  let t (i : Fin n) : B := φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i : Fin n) : t i ∈ J := by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub, hs]
    exact sub_self _
  let ev : MvPolynomial (Fin n) (MvPolynomial (Fin n) K) →+* B :=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval : ev.comp taylor = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (taylor (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc : taylor (σ := Fin n) (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simp [taylor]
      rw [htc]
      simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, r.commutes, s.commutes, φ.commutes]
    · intro i
      simp [ev, taylor, t]
  have hzero : ev (taylor F) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (taylor F), map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he : ev (MvPolynomial.monomial α ((taylor F).coeff α)) =
        s (r ((taylor F).coeff α)) * (α.prod fun i c => t i ^ c) :=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα : multiOrder α < d
    · have hr : r (hasseDeriv α F) = 0 := h α hα
      change s (r (hasseDeriv α F)) * _ = 0
      rw [hr, map_zero, zero_mul]
    · rw [increment_prod_eq_zero hJ ht α (le_of_not_gt hα), mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero

private theorem local_mem_pow_of_hasse {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    {n : ℕ} (loc : MvPolynomial (Fin n) k →ₐ[k] A) (F : MvPolynomial (Fin n) k) (d : ℕ)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d →
      loc (hasseDeriv α F) ∈ IsLocalRing.maximalIdeal A) :
    loc F ∈ IsLocalRing.maximalIdeal A ^ d := by
  by_cases hd : d = 0
  · simp [hd, Ideal.one_eq_top]
  let m := IsLocalRing.maximalIdeal A
  have hm : m ^ d ≤ m := Ideal.pow_le_self hd
  let ρ : (A ⧸ m ^ d) →ₐ[k] IsLocalRing.ResidueField A := Ideal.Quotient.factorₐ k hm
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hm
  have hJ : RingHom.ker ρ.toRingHom ^ d = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  let φ := (Ideal.Quotient.mkₐ k (m ^ d)).comp loc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine eval_eq_zero_of_hasse φ ρ hρ F d hJ fun α hα => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)

/-- Over a perfect field `k`, Hasse-derivative vanishing
`VanishesTo P F d` implies `algebraMap F ∈ maximalIdeal (Localization.AtPrime P) ^ d`. -/
theorem mem_maximalIdeal_pow_of_vanishesTo {k : Type*} [Field k] [PerfectField k] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) k)} [P.IsPrime] {F : MvPolynomial (Fin n) k} {d : ℕ}
    (h : VanishesTo P F d) :
    algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) F ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ d := by
  let L := Localization.AtPrime P
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) k) L :=
    .of_isLocalization L P.primeCompl
  have : Algebra.EssFiniteType k L := .comp k (MvPolynomial (Fin n) k) L
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField L) := by
    change Algebra.EssFiniteType k (L ⧸ IsLocalRing.maximalIdeal L)
    infer_instance
  let loc : MvPolynomial (Fin n) k →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  refine local_mem_pow_of_hasse loc F d fun α hα => ?_
  change algebraMap (MvPolynomial (Fin n) k) L (hasseDeriv α F) ∈ IsLocalRing.maximalIdeal L
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
  exact Ideal.mem_map_of_mem _ (h α hα)

/-- Failure of the local multiplicity bound yields a proper cut with a degree saving.
Every derivative of smaller order still belongs to the prime. -/
theorem exists_hasse_cut_of_not_mem_maximalIdeal_pow
    {k : Type*} [Field k] [PerfectField k] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) k)} [P.IsPrime] {F : MvPolynomial (Fin n) k} {d : ℕ}
    (h : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) F ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ d) :
    ∃ α : Fin n →₀ ℕ, multiOrder α < d ∧ hasseDeriv α F ∉ P ∧
      VanishesTo P F (multiOrder α) ∧
      (hasseDeriv α F).totalDegree ≤ F.totalDegree - multiOrder α :=
  exists_minimal_proper_hasse_cut fun hv => h (mem_maximalIdeal_pow_of_vanishesTo hv)

end

end ArkLib.MvPolynomial

#print axioms ArkLib.MvPolynomial.exists_minimal_proper_hasse_cut
#print axioms ArkLib.MvPolynomial.mem_maximalIdeal_pow_of_vanishesTo
#print axioms ArkLib.MvPolynomial.exists_hasse_cut_of_not_mem_maximalIdeal_pow
