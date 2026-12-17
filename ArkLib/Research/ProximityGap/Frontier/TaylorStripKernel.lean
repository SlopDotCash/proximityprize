/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorStripFiltration
import ArkLib.Research.ProximityGap.Frontier.QuadraticTaylorParent

/-! # Support reduction for homogeneous Taylor kernels

This connects the triangular filtration to the actual normalized substitution
`(u,v,w) = (V-B+E,V,B)`. No characteristic or factorial hypothesis is used.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorStripKernel
open Polynomial
open TaylorStripFiltration
noncomputable section
variable {K : Type*} [Field K]
abbrev Exp := Fin 3 →₀ ℕ

/-- Set the homogeneous source coordinate `v` to one. -/
def source : MvPolynomial (Fin 3) K →+* K[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C X, 1, X]

/-- Set the homogeneous output coordinate `V` to one. -/
def target : MvPolynomial (Fin 3) K →+* K[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![1, X, C X]

/-- Exact change-of-coordinates compatibility. -/
theorem commute (P : MvPolynomial (Fin 3) K) :
    triangular (source P) = target (QuadraticTaylorParent.taylor P) := by
  have h : triangular.comp source = target.comp
      (QuadraticTaylorParent.taylor (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [source,target,triangular,coefficientShift]
    · intro i
      fin_cases i <;> simp [source,target,triangular,coefficientShift,
        QuadraticTaylorParent.taylor]; ring
  exact RingHom.congr_fun h P

@[simp] theorem source_monomial (e : Exp) (a : K) :
    source (MvPolynomial.monomial e a) =
      Polynomial.monomial (e 2) (Polynomial.monomial (e 0) a) := by
  simp [source, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype,
    Fin.prod_univ_succ, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  ring

@[simp] theorem target_monomial (e : Exp) (a : K) :
    target (MvPolynomial.monomial e a) =
      Polynomial.monomial (e 1) (Polynomial.monomial (e 2) a) := by
  simp [target, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype,
    Fin.prod_univ_succ, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  ring

/-- A nonzero dehomogenized source coefficient has a source monomial above it. -/
theorem source_coeff_witness (P : MvPolynomial (Fin 3) K) (i j : ℕ)
    (hne : ((source P).coeff i).coeff j ≠ 0) :
    ∃ e ∈ P.support, e 2 = i ∧ e 0 = j := by
  classical
  by_contra h
  push Not at h
  apply hne
  rw [P.as_sum, map_sum]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e he
  rw [source_monomial]
  by_cases hi : e 2 = i
  · simp [hi, Polynomial.coeff_monomial, Ne.symm (h e he hi)]
  · simp [Polynomial.coeff_monomial, Ne.symm hi]

/-- Weighted contact survives setting the weight-zero homogeneous coordinate to one. -/
theorem target_vanish (P : MvPolynomial (Fin 3) K) (m : ℕ)
    (hP : P ∈ MvPolynomial.restrictWeightedOrder QuadraticTaylorParent.outputWeight m)
    (i j : ℕ) (hij : i + 2 * j < m) : ((target P).coeff i).coeff j = 0 := by
  classical
  rw [P.as_sum, map_sum]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e he
  rw [target_monomial]
  have hw := MvPolynomial.mem_restrictWeightedOrder.mp hP e he
  have hw' : m ≤ e 1 + 2 * e 2 := by
    simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ,
      QuadraticTaylorParent.outputWeight, Nat.mul_comm] using hw
  by_cases hi : e 1 = i
  · have hj : e 2 ≠ j := by omega
    simp [Polynomial.coeff_monomial, hi, Ne.symm hj]
  · simp [Polynomial.coeff_monomial, Ne.symm hi]

/-- Homogeneity prevents cancellation when the middle coordinate is erased. -/
theorem source_coeff_homogeneous (P : MvPolynomial (Fin 3) K) (t : ℕ)
    (ht : ∀ e ∈ P.support, e 0 + e 1 + e 2 = t) (e : Exp) (he : e ∈ P.support) :
    ((source P).coeff (e 2)).coeff (e 0) = P.coeff e := by
  classical
  rw [P.as_sum, map_sum]
  simp only [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single e]
  · simp [source_monomial]
  · intro b hb hbe
    rw [source_monomial]
    by_cases h2 : b 2 = e 2
    · have h0 : b 0 ≠ e 0 := by
        intro h0
        apply hbe
        have h1 : b 1 = e 1 := by have := ht b hb; have := ht e he; omega
        ext i
        fin_cases i <;> assumption
      simp [Polynomial.coeff_monomial, h2, Ne.symm h0]
    · simp [Polynomial.coeff_monomial, Ne.symm h2]
  · exact fun hn => (hn he).elim

/-- A homogeneous source weight strip bounds the exponent span of every layer. -/
theorem source_span (P : MvPolynomial (Fin 3) K) (t lo W i : ℕ)
    (ht : ∀ e ∈ P.support, e 0 + e 1 + e 2 = t)
    (hw : ∀ e ∈ P.support, lo ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ W)
    (hne : (source P).coeff i ≠ 0) :
    ((source P).coeff i).natDegree - ((source P).coeff i).natTrailingDegree ≤ W - lo := by
  apply span_le_of_band _ hne (t + i - W) (W - lo)
  intro j hj
  obtain ⟨e,he,hi,hj⟩ := source_coeff_witness P i j hj
  have := ht e he
  have := hw e he
  omega

/-- A high-order Taylor kernel in a strip has a forced common top-jet factor,
expressed directly as a support bound on the original homogeneous polynomial. -/
theorem homogeneous_kernel_support (P : MvPolynomial (Fin 3) K) (t lo W m s : ℕ)
    (ht : ∀ e ∈ P.support, e 0 + e 1 + e 2 = t)
    (hw : ∀ e ∈ P.support, lo ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ W)
    (hcost : ∀ i < s, i + 2 * (W - lo) < m)
    (horder : QuadraticTaylorParent.taylor P ∈
      MvPolynomial.restrictWeightedOrder QuadraticTaylorParent.outputWeight m) :
    ∀ e ∈ P.support, s ≤ e 2 := by
  have hdiv := kernel_divisibility (source P) m s (fun _ => W - lo)
    (fun i _ hn => source_span P t lo W i ht hw hn) hcost (by
      intro i j hij
      rw [commute]
      exact target_vanish _ m horder i j hij)
  intro e he
  by_contra hn
  have hz := X_pow_dvd_iff.mp hdiv (e 2) (by omega)
  have hc := source_coeff_homogeneous P t ht e he
  rw [hz, coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp he) hc.symm

/-- Closed form of the support reduction; subtraction is truncated in ℕ. -/
theorem strip_kernel_reduction (P : MvPolynomial (Fin 3) K) (t lo W m : ℕ)
    (ht : ∀ e ∈ P.support, e 0 + e 1 + e 2 = t)
    (hw : ∀ e ∈ P.support, lo ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ W)
    (horder : QuadraticTaylorParent.taylor P ∈
      MvPolynomial.restrictWeightedOrder QuadraticTaylorParent.outputWeight m) :
    ∀ e ∈ P.support, m - 2 * (W - lo) ≤ e 2 :=
  homogeneous_kernel_support P t lo W m (m - 2 * (W - lo)) ht hw
    (fun i hi => by omega) horder

/-- No nonzero pivot of top-jet degree at most `e` can beat this strip cost. -/
theorem pivot_cost (P : MvPolynomial (Fin 3) K) (t lo W m e : ℕ)
    (hne : P ≠ 0)
    (ht : ∀ v ∈ P.support, v 0 + v 1 + v 2 = t)
    (hw : ∀ v ∈ P.support, lo ≤ v 1 + 2 * v 2 ∧ v 1 + 2 * v 2 ≤ W)
    (hcap : ∀ v ∈ P.support, v 2 ≤ e)
    (horder : QuadraticTaylorParent.taylor P ∈
      MvPolynomial.restrictWeightedOrder QuadraticTaylorParent.outputWeight m) :
    m ≤ e + 2 * (W - lo) := by
  have hs := strip_kernel_reduction P t lo W m ht hw horder
  by_contra h
  apply hne
  ext v
  change P.coeff v = 0
  by_contra hv
  have hv' := MvPolynomial.mem_support_iff.mpr hv
  have := hs v hv'
  have := hcap v hv'
  omega

#print axioms commute
#print axioms source_coeff_witness
#print axioms target_vanish
#print axioms homogeneous_kernel_support
#print axioms strip_kernel_reduction
#print axioms pivot_cost
end
end ProximityGap.TaylorStripKernel
