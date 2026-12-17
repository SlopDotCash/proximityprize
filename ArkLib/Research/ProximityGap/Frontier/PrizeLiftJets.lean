/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs

/-!
# Lowest coefficients of lifted jet substitutions

The zeroth output slot is one. Forgetting its exponent is injective on
monomials of a fixed length. This supplies a coefficient witness for the
lowest Taylor layer, even with arbitrary higher-order perturbations.
-/

noncomputable section
namespace ProximityGap.PrizeLiftJets

open Finset

variable {R σ : Type*} [CommRing R]

/-- The exponent of the distinguished letter is recovered from total length. -/
theorem degree_option (d : Option σ →₀ ℕ) :
    d.degree = d none + d.some.degree := by
  exact Finsupp.sum_option_index d (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)

/-- Deleting the distinguished exponent cannot identify equal-length monomials. -/
theorem some_injective_on_degree {a b : Option σ →₀ ℕ}
    (hlen : a.degree = b.degree) (htail : a.some = b.some) : a = b := by
  have hzero : a none = b none := by
    rw [degree_option, degree_option, htail] at hlen
    omega
  ext i
  cases i with
  | none => exact hzero
  | some i => exact congrArg (fun d : σ →₀ ℕ => d i) htail

/-- Output letter zero is one; all other output letters are independent. -/
def lowerLetter : Option σ → MvPolynomial σ R
  | none => 1
  | some i => MvPolynomial.X i

/-- The unscaled part of a lifted jet monomial, with arbitrary higher terms. -/
def jetUnit (higher : Option σ → Polynomial (MvPolynomial σ R))
    (d : Option σ →₀ ℕ) : Polynomial (MvPolynomial σ R) :=
  d.prod fun i n => (Polynomial.X * higher i - Polynomial.C (lowerLetter i)) ^ n

/-- Exact constant coefficient of a jet monomial after lowering each slot. -/
theorem jetUnit_coeff_zero (higher : Option σ → Polynomial (MvPolynomial σ R))
    (d : Option σ →₀ ℕ) :
    (jetUnit higher d).coeff 0 =
      MvPolynomial.monomial d.some ((-1 : R) ^ d.degree) := by
  classical
  change Polynomial.constantCoeff (jetUnit higher d) = _
  simp only [jetUnit, Finsupp.prod, map_prod, map_pow, map_sub, map_mul,
    Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_mul, zero_sub]
  simp_rw [show ∀ i n, (-(lowerLetter i : MvPolynomial σ R)) ^ n =
    (-1 : MvPolynomial σ R) ^ n * lowerLetter i ^ n from fun i n => neg_pow _ _]
  simp only [Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  have hl : d.prod (fun i n => (lowerLetter i : MvPolynomial σ R) ^ n) =
      MvPolynomial.monomial d.some 1 := by
    rw [Finsupp.prod_option_index]
    · simp only [lowerLetter, one_pow, one_mul]
      simp [MvPolynomial.monomial_eq]
    · intro i; simp
    · intro i a b; exact pow_add _ _ _
  change (-1 : MvPolynomial σ R) ^ d.degree *
    d.prod (fun i n => (lowerLetter i : MvPolynomial σ R) ^ n) = _
  rw [hl, show (-1 : MvPolynomial σ R) ^ d.degree =
    MvPolynomial.C ((-1 : R) ^ d.degree) by simp, MvPolynomial.C_mul_monomial]
  simp

/-- Base Taylor order of a monomial for a supplied nonnegative slot valuation. -/
def baseOrder (v : Option σ → ℕ) (d : Option σ →₀ ℕ) : ℕ :=
  d.sum fun i n => n * v i

/-- Actual product of lifted jet letters, with a scalar coefficient. -/
def jetColumn (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (d : Option σ →₀ ℕ) (c : R) : Polynomial (MvPolynomial σ R) :=
  Polynomial.X ^ baseOrder v d * (Polynomial.C (MvPolynomial.C c) * jetUnit higher d)

/-- Every coefficient strictly below the base order vanishes. -/
theorem jetColumn_coeff_below (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (d : Option σ →₀ ℕ) (c : R) {q : ℕ} (hq : q < baseOrder v d) :
    (jetColumn v higher d c).coeff q = 0 := by
  rw [jetColumn, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- At the base order the monomial has coefficient exactly a signed input. -/
theorem jetColumn_coeff_base (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (d : Option σ →₀ ℕ) (c : R) :
    (jetColumn v higher d c).coeff (baseOrder v d) =
      MvPolynomial.monomial d.some (c * (-1 : R) ^ d.degree) := by
  rw [jetColumn, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_C_mul, jetUnit_coeff_zero, MvPolynomial.C_mul_monomial]

/-- The jet substitution itself, before extracting any coefficient. -/
def liftedChart (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R)) :
    MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.X ^ v i *
      (Polynomial.X * higher i - Polynomial.C (lowerLetter i)))

/-- The factored column is the image of the original monomial, not a surrogate. -/
theorem liftedChart_monomial (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (d : Option σ →₀ ℕ) (c : R) :
    liftedChart v higher (MvPolynomial.monomial d c) = jetColumn v higher d c := by
  classical
  simp only [liftedChart, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
    Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, jetColumn, jetUnit, baseOrder, Finsupp.sum]
  simp_rw [Nat.mul_comm (v _) (d _)]
  ring

/-- Expansion in the original sparse support. -/
theorem liftedChart_eq_sum (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (Q : MvPolynomial (Option σ) R) :
    liftedChart v higher Q =
      ∑ d ∈ Q.support, jetColumn v higher d (Q.coeff d) := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, liftedChart_monomial]

/-- No coefficient occurs below weight minus maximal length. -/
theorem liftedChart_coeff_below (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (Q : MvPolynomial (Option σ) R) (w r : ℕ)
    (hw : ∀ d ∈ Q.support, baseOrder v d + d.degree = w)
    (hr : ∀ d ∈ Q.support, d.degree ≤ r)
    {q : ℕ} (hq : q < w - r) :
    (liftedChart v higher Q).coeff q = 0 := by
  classical
  rw [liftedChart_eq_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro d hd
  apply jetColumn_coeff_below
  have := hw d hd
  have := hr d hd
  omega

/-- A selected longest monomial has an exact, uncancelled lowest coefficient.
This is a coefficient identity for the actual Taylor substitution. -/
theorem liftedChart_lowest_coefficient (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (Q : MvPolynomial (Option σ) R) (w r : ℕ)
    (hw : ∀ d ∈ Q.support, baseOrder v d + d.degree = w)
    (hr : ∀ d ∈ Q.support, d.degree ≤ r)
    (a : Option σ →₀ ℕ) (ha : a ∈ Q.support) (har : a.degree = r) :
    ((liftedChart v higher Q).coeff (w - r)).coeff a.some =
      Q.coeff a * (-1 : R) ^ r := by
  classical
  rw [liftedChart_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single a]
  · have hbase : w - r = baseOrder v a := by have := hw a ha; omega
    rw [hbase, jetColumn_coeff_base, MvPolynomial.coeff_monomial, har]
    simp
  · intro b hb hba
    by_cases hbr : b.degree = r
    · have hbase : w - r = baseOrder v b := by have := hw b hb; omega
      have htail : b.some ≠ a.some := by
        intro h
        exact hba (some_injective_on_degree (hbr.trans har.symm) h)
      rw [hbase, jetColumn_coeff_base, MvPolynomial.coeff_monomial]
      simp [htail]
    · have hlt : w - r < baseOrder v b := by
        have := hw b hb
        have := hr b hb
        have := hw a ha
        omega
      rw [jetColumn_coeff_below v higher b _ hlt]
      simp
  · exact fun h => (h ha).elim

/-- The local Taylor order is attained, in every characteristic. -/
theorem liftedChart_lowest_ne_zero (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (Q : MvPolynomial (Option σ) R) (w r : ℕ)
    (hw : ∀ d ∈ Q.support, baseOrder v d + d.degree = w)
    (hr : ∀ d ∈ Q.support, d.degree ≤ r)
    (a : Option σ →₀ ℕ) (ha : a ∈ Q.support) (har : a.degree = r) :
    (liftedChart v higher Q).coeff (w - r) ≠ 0 := by
  intro h
  have hc := liftedChart_lowest_coefficient v higher Q w r hw hr a ha har
  rw [h, AddMonoidAlgebra.coeff_zero] at hc
  have hz : Q.coeff a = 0 := by
    have hu : IsUnit ((-1 : R) ^ r) := (isUnit_neg_one).pow r
    exact (hu.mul_left_eq_zero).mp hc.symm
  exact MvPolynomial.mem_support_iff.mp ha hz

/-- The weighted-homogeneous hypothesis implies the exact monomial weight equation. -/
theorem baseOrder_add_degree (v : Option σ → ℕ) (d : Option σ →₀ ℕ) :
    baseOrder v d + d.degree = Finsupp.weight (fun i => v i + 1) d := by
  simp only [baseOrder, Finsupp.degree_apply, Finsupp.weight_apply,
    Finsupp.sum, smul_eq_mul, Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib]

/-- A nonzero polynomial has a longest monomial. -/
theorem exists_longest (Q : MvPolynomial (Option σ) R) (hQ : Q ≠ 0) :
    ∃ a ∈ Q.support, a.degree = Q.totalDegree := by
  classical
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup Q.support
    (MvPolynomial.support_nonempty.mpr hQ) Finsupp.degree
  exact ⟨a, ha, heq.symm⟩

/-- Exact local Taylor order of every nonzero weighted-homogeneous input.
No local-rank inequality or characteristic hypothesis is supplied. -/
theorem homogeneous_lifted_order (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R))
    (Q : MvPolynomial (Option σ) R) (w : ℕ)
    (hQ : Q.IsWeightedHomogeneous (fun i => v i + 1) w) (hne : Q ≠ 0) :
    (∀ q < w - Q.totalDegree, (liftedChart v higher Q).coeff q = 0) ∧
      (liftedChart v higher Q).coeff (w - Q.totalDegree) ≠ 0 := by
  have hw (d) (hd : d ∈ Q.support) : baseOrder v d + d.degree = w := by
    rw [baseOrder_add_degree]
    exact hQ (MvPolynomial.mem_support_iff.mp hd)
  have hr (d) (hd : d ∈ Q.support) : d.degree ≤ Q.totalDegree :=
    MvPolynomial.le_totalDegree hd
  obtain ⟨a, ha, har⟩ := exists_longest Q hne
  exact ⟨fun _ h => liftedChart_coeff_below v higher Q w Q.totalDegree hw hr h,
    liftedChart_lowest_ne_zero v higher Q w Q.totalDegree hw hr a ha har⟩

/-- Keep all Taylor coefficients below the contact cutoff. -/
def truncatedChart (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R)) (m : ℕ)
    (Q : MvPolynomial (Option σ) R) : Fin m → MvPolynomial σ R :=
  fun q => (liftedChart v higher Q).coeff q

/-- Exact contact kernel on each input weight layer: a polynomial dies precisely
when every one of its monomials starts at or beyond the cutoff. -/
theorem truncatedChart_eq_zero_iff (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R)) (m : ℕ)
    (Q : MvPolynomial (Option σ) R) (w : ℕ)
    (hQ : Q.IsWeightedHomogeneous (fun i => v i + 1) w) :
    truncatedChart v higher m Q = 0 ↔ ∀ d ∈ Q.support, m ≤ baseOrder v d := by
  classical
  constructor
  · intro h d hd
    have hne : Q ≠ 0 := by intro hz; simp [hz] at hd
    have hord := (homogeneous_lifted_order v higher Q w hQ hne).2
    have hmin : m ≤ w - Q.totalDegree := by
      by_contra! hlt
      exact hord (congrFun h ⟨w - Q.totalDegree, hlt⟩)
    have hdegree : d.degree ≤ Q.totalDegree := MvPolynomial.le_totalDegree hd
    have hweight : baseOrder v d + d.degree = w := by
      rw [baseOrder_add_degree]
      exact hQ (MvPolynomial.mem_support_iff.mp hd)
    omega
  · intro h
    funext q
    change (liftedChart v higher Q).coeff q = 0
    rw [liftedChart_eq_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro d hd
    exact jetColumn_coeff_below v higher d _ (lt_of_lt_of_le q.isLt (h d hd))

/-- Coordinate recovery for a polynomial supported on a finite family. -/
theorem coefficient_sum_monomials (S : Finset (Option σ →₀ ℕ))
    (c : S → R) (a : S) :
    (∑ d : S, MvPolynomial.monomial d.val (c d)).coeff a.val = c a := by
  classical
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hne : b.val ≠ a.val := fun h => hba (Subtype.ext h)
    simp [hne]
  · simp

/-- Every visible sparse monomial column is independent after Taylor truncation.
The monomials may have different lengths. Only their input weight is fixed. -/
theorem truncatedChart_linearIndependent (v : Option σ → ℕ)
    (higher : Option σ → Polynomial (MvPolynomial σ R)) (m w : ℕ)
    (S : Finset (Option σ →₀ ℕ))
    (hw : ∀ d ∈ S, Finsupp.weight (fun i => v i + 1) d = w)
    (hm : ∀ d ∈ S, baseOrder v d < m) :
    LinearIndependent R (fun d : S =>
      truncatedChart v higher m (MvPolynomial.monomial d.val (1 : R))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let Q : MvPolynomial (Option σ) R := ∑ d : S, MvPolynomial.monomial d.val (c d)
  have hQ : Q.IsWeightedHomogeneous (fun i => v i + 1) w := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro d _
    exact MvPolynomial.isWeightedHomogeneous_monomial _ _ (c d) (hw d.val d.property)
  have htr : truncatedChart v higher m Q = 0 := by
    funext q
    have hh := congrFun hc q
    change (liftedChart v higher Q).coeff q = 0
    simpa [Q, truncatedChart, liftedChart_eq_sum, ← liftedChart_monomial,
      liftedChart, MvPolynomial.eval₂Hom_monomial, jetColumn,
      MvPolynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, Finset.sum_apply, MvPolynomial.monomial_eq,
      mul_assoc] using hh
  have hk := (truncatedChart_eq_zero_iff v higher m Q w hQ).mp htr
  intro a
  by_contra hca
  have ha : a.val ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff, coefficient_sum_monomials]
    exact hca
  exact (not_le_of_gt (hm a.val a.property)) (hk a.val ha)

/-- Exact rank of the contact map on any finite sparse weight layer.
All monomials below the cutoff survive independently; all others vanish. -/
theorem truncatedChart_finrank {K : Type*} [Field K]
    (v : Option σ → ℕ) (higher : Option σ → Polynomial (MvPolynomial σ K))
    (m w : ℕ) (S : Finset (Option σ →₀ ℕ))
    (hw : ∀ d ∈ S, Finsupp.weight (fun i => v i + 1) d = w) :
    Module.finrank K (Submodule.span K (Set.range (fun d : S =>
      truncatedChart v higher m (MvPolynomial.monomial d.val (1 : K))))) =
      (S.filter (fun d => baseOrder v d < m)).card := by
  classical
  let T := S.filter (fun d => baseOrder v d < m)
  let col := fun d : Option σ →₀ ℕ =>
    truncatedChart v higher m (MvPolynomial.monomial d (1 : K))
  have hspan : Submodule.span K (Set.range (fun d : S => col d.val)) =
      Submodule.span K (Set.range (fun d : T => col d.val)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨d, rfl⟩
      by_cases hd : baseOrder v d.val < m
      · exact Submodule.subset_span ⟨⟨d.val, Finset.mem_filter.mpr ⟨d.property, hd⟩⟩, rfl⟩
      · have hz : col d.val = 0 := by
          funext q
          change (liftedChart v higher (MvPolynomial.monomial d.val (1 : K))).coeff q = 0
          rw [liftedChart_monomial]
          exact jetColumn_coeff_below v higher d.val 1 (by omega)
        change col d.val ∈ _
        rw [hz]
        exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨d, rfl⟩
      exact ⟨⟨d.val, (Finset.mem_filter.mp d.property).1⟩, rfl⟩
  change Module.finrank K (Submodule.span K (Set.range (fun d : S => col d.val))) = T.card
  rw [hspan]
  have hli := truncatedChart_linearIndependent v higher m w T
    (fun d hd => hw d (Finset.mem_filter.mp hd).1)
    (fun _ hd => (Finset.mem_filter.mp hd).2)
  simpa only [Fintype.card_coe] using finrank_span_eq_card hli

/-- Input H₁ is `none`; input Hᵢ₊₂ is `some i`. -/
def jetValuation : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

/-- Vᵢ₊₁ is the output letter numbered i. -/
def jetHigher (i : Option ℕ) : Polynomial (MvPolynomial ℕ R) :=
  Polynomial.C (MvPolynomial.X (i.elim 0 Nat.succ))

/-- The translated jet chart Hᵢ = Vᵢ - Vᵢ₋₁, with V₀ = 1. -/
def translatedJet : MvPolynomial (Option ℕ) R →+* MvPolynomial ℕ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    MvPolynomial.X (i.elim 0 Nat.succ) - lowerLetter i

/-- Record the output index weight as a univariate Taylor exponent. -/
def recordWeight : MvPolynomial ℕ R →+* Polynomial (MvPolynomial ℕ R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.X ^ (i + 1) * Polynomial.C (MvPolynomial.X i))

/-- The abstract lifted chart is exactly the weight-recorded translated jet. -/
theorem recordWeight_translatedJet (Q : MvPolynomial (Option ℕ) R) :
    recordWeight (translatedJet Q) = liftedChart jetValuation jetHigher Q := by
  have h : (recordWeight (R := R)).comp translatedJet =
      liftedChart jetValuation jetHigher := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [recordWeight, translatedJet, liftedChart]
    · intro i
      cases i with
      | none => simp [recordWeight, translatedJet, liftedChart, lowerLetter,
          jetValuation, jetHigher]
      | some i =>
          simp [recordWeight, translatedJet, liftedChart, lowerLetter,
            jetValuation, jetHigher, pow_succ]
          ring
  exact congrArg (fun f => f Q) h

/-- The recorder sends an ordinary monomial to a single Taylor monomial. -/
theorem recordWeight_monomial (d : ℕ →₀ ℕ) (c : R) :
    recordWeight (MvPolynomial.monomial d c) =
      Polynomial.monomial (Finsupp.weight (fun i : ℕ => i + 1) d)
        (MvPolynomial.monomial d c) := by
  classical
  rw [recordWeight, MvPolynomial.eval₂Hom_monomial]
  simp only [RingHom.comp_apply,
    Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum,
    smul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
    map_mul, map_prod, map_pow]
  simp_rw [Nat.mul_comm (_ + 1) (d _)]
  ring

/-- Recording weights keeps coefficients and separates weight layers exactly. -/
theorem recordWeight_coefficient (Q : MvPolynomial ℕ R) (q : ℕ) (d : ℕ →₀ ℕ) :
    ((recordWeight Q).coeff q).coeff d =
      if Finsupp.weight (fun i : ℕ => i + 1) d = q then Q.coeff d else 0 := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, recordWeight_monomial, Polynomial.finsetSum_coeff,
    MvPolynomial.coeff_sum, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single d]
  · split_ifs <;> simp_all
  · intro b hb hbd
    split_ifs <;> simp [MvPolynomial.coeff_monomial, hbd]
  · intro hd
    have hz : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hz]

/-- The minimum output index weight is exactly input weight minus maximal length.
This is the noncancellation step in the slot-cap argument of `jet-rectangle.md`. -/
theorem translatedJet_minimum_weight
    (Q : MvPolynomial (Option ℕ) R) (w : ℕ)
    (hQ : Q.IsWeightedHomogeneous (fun i => jetValuation i + 1) w) (hne : Q ≠ 0) :
    (∀ d ∈ (translatedJet Q).support,
      w - Q.totalDegree ≤ Finsupp.weight (fun i : ℕ => i + 1) d) ∧
    (∃ d ∈ (translatedJet Q).support,
      Finsupp.weight (fun i : ℕ => i + 1) d = w - Q.totalDegree) := by
  have h := homogeneous_lifted_order jetValuation jetHigher Q w hQ hne
  rw [← recordWeight_translatedJet] at h
  constructor
  · intro d hd
    by_contra! hlt
    have hc := congrArg (fun P : MvPolynomial ℕ R => P.coeff d) (h.1 _ hlt)
    rw [recordWeight_coefficient] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hd hc
  · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr h.2
    have hc := MvPolynomial.mem_support_iff.mp hd
    rw [recordWeight_coefficient] at hc
    split_ifs at hc with heq
    · exact ⟨d, MvPolynomial.mem_support_iff.mpr hc, heq⟩
    · exact (hc rfl).elim

#print axioms liftedChart_lowest_coefficient
#print axioms homogeneous_lifted_order
#print axioms truncatedChart_eq_zero_iff
#print axioms truncatedChart_linearIndependent
#print axioms truncatedChart_finrank
#print axioms recordWeight_translatedJet
#print axioms recordWeight_coefficient
#print axioms translatedJet_minimum_weight

end ProximityGap.PrizeLiftJets
