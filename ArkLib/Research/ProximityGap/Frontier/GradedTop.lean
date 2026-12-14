/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedLoss

/-! # The last-quadratic coefficient of the actual polynomial

A nonzero term of the extracted Y₄² coefficient is a genuine term of G.
The top ordinate degree thus yields all four cell bounds and every
coefficient obeys the specialization budget, including zero coefficients.
-/
set_option autoImplicit false
open Finset PolynomialDifferential Polynomial
noncomputable section
namespace ProximityGap.GradedQuotient
open TriangularContact MvPolynomial

variable {K : Type*} [Field K] (G : DifferentialPolynomial K 4)

def topExponent (a j : ℕ) : JetVariable 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
  | none => a
  | some i => ![j,0,0,0,2] i

/-- Extract the polynomial in X,Y₀ multiplying exactly Y₄². -/
def topBlock : Polynomial (Polynomial K) :=
  ∑ e ∈ G.support, if e = topExponent (e none) (e (some 0)) then
    Polynomial.monomial (e (some 0)) (Polynomial.monomial (e none) (G.coeff e)) else 0

theorem top_coeff (j a : ℕ) :
    ((topBlock G).coeff j).coeff a = G.coeff (topExponent a j) := by
  classical
  simp only [topBlock, finsetSum_coeff]
  rw [sum_eq_single (topExponent a j)]
  · have ht : topExponent a j none = a := by simp [topExponent]
    have hj : topExponent a j (some 0) = j := by simp [topExponent]
    simp [ht,hj]
  · intro e _ hne
    by_cases h : e = topExponent (e none) (e (some 0))
    · rw [ite_eq_left h, Polynomial.coeff_monomial_apply]
      split_ifs with hj
      · rw [Polynomial.coeff_monomial_apply,ite_eq_right]
        intro ha
        exact hne (by rwa [ha,hj] at h)
      · exact Polynomial.coeff_zero _
    · simp [h]
  · intro h
    have hz : G.coeff (topExponent a j) = 0 := by simpa only [MvPolynomial.mem_support_iff,not_not] using h
    have ht : topExponent a j none = a := by simp [topExponent]
    have hj : topExponent a j (some 0) = j := by simp [topExponent]
    simp [ht,hj,hz]

private theorem top_term (j : ℕ) (h : (topBlock G).coeff j ≠ 0) :
    topExponent ((topBlock G).coeff j).natDegree j ∈ G.support := by
  rw [MvPolynomial.mem_support_iff,← top_coeff,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h

private theorem top_extract (a j : ℕ) :
    extract (topExponent a j) = ⟨j,0,0,0,2⟩ := by
  simp [extract,topExponent]

variable (r : Window)

theorem top_valid (hα : r.α = 3) (hβ : r.β = 2) (hp : topBlock G ≠ 0)
    {lo : ℕ} (hl : lo ≤ (topBlock G).natDegree) :
    Cell.Valid ⟨lo+2,8,2,3*lo+10⟩ r G := by
  have he := top_term G (topBlock G).natDegree
    (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp)
  refine ⟨le_trans ?_ (Finset.le_sup (f := Finsupp.weight jetDegreeWeight) he),
    le_trans ?_ (Finset.le_sup (f := Finsupp.weight orderWt) he),
    le_trans ?_ (Finset.le_sup (f := Finsupp.weight lastWt) he),
    le_trans ?_ (Finset.le_sup (f := Finsupp.weight (gradeWt r)) he)⟩
  all_goals
    simp only [total_eq,order_eq,last_eq,grade_eq,top_extract,hα,hβ,Jet.total,Jet.pos,Jet.wt]
    omega

theorem top_cap (hD : 4 < r.D) (hp : topBlock G ≠ 0)
    (j : ℕ) (hj : j ≤ (topBlock G).natDegree) :
    ((topBlock G).coeff j).natDegree + j*r.D + 2*r.D ≤
      differentialWeightedDegree r.D G + 8 := by
  have aux (u : ℕ) (hu : (topBlock G).coeff u ≠ 0) :
      ((topBlock G).coeff u).natDegree + u*r.D + 2*r.D ≤
        differentialWeightedDegree r.D G + 8 := by
    have he := top_term G u hu
    have hw := width_eq r hD (topExponent ((topBlock G).coeff u).natDegree u)
    have hm : (topExponent ((topBlock G).coeff u).natDegree u).weight (differentialWeight r.D)
        ≤ differentialWeightedDegree r.D G :=
      Finset.le_sup (f := Finsupp.weight (differentialWeight r.D)) he
    rw [top_extract] at hw
    have hx (a : ℕ) : topExponent a u none = a := by simp [topExponent]
    simp only [hx,Jet.wt,Jet.total,Jet.pos] at hw
    linarith only [hw,hm]
  by_cases h : (topBlock G).coeff j = 0
  · rw [h,Polynomial.natDegree_zero]
    have hm := aux (topBlock G).natDegree
      (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp)
    have := Nat.mul_le_mul_right r.D hj
    omega
  · exact aux j h


theorem top_nonzero (hw : weightedTotalDegree orderWt G ≤ 8)
    (hq : 2 ≤ weightedTotalDegree lastWt G) : topBlock G ≠ 0 := by
  have hn : G ≠ 0 := by
    intro h
    simp [h,weightedTotalDegree] at hq
  obtain ⟨e,he,hm⟩ := Finset.exists_mem_eq_sup G.support
    (MvPolynomial.support_nonempty.mpr hn) (Finsupp.weight lastWt)
  have heq : 2 ≤ e.weight lastWt := hq.trans hm.le
  have hew : e.weight orderWt ≤ 8 :=
    (Finset.le_sup (f := Finsupp.weight orderWt) he).trans hw
  rw [last_eq] at heq
  rw [order_eq] at hew
  simp only [extract,Jet.wt] at hew heq
  have ht : topExponent (e none) (e (some 0)) = e := by
    ext j
    cases j with
    | none => simp [topExponent]
    | some j =>
      fin_cases j
      · simp [topExponent]
      · change 0 = e (some 1)
        omega
      · change 0 = e (some 2)
        omega
      · change 0 = e (some 3)
        omega
      · change 2 = e (some 4)
        omega
  have ht' := top_coeff G (e (some 0)) (e none)
  rw [ht] at ht'
  intro hz
  rw [hz, Polynomial.coeff_zero, Polynomial.coeff_zero] at ht'
  exact (MvPolynomial.mem_support_iff.mp he) ht'.symm

theorem top_degree (hd : weightedTotalDegree jetDegreeWeight G ≤ 16) :
    (topBlock G).natDegree ≤ 14 := by
  by_cases hp : topBlock G = 0
  · simp [hp]
  have he := top_term G (topBlock G).natDegree
    (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hm := (Finset.le_sup (f := Finsupp.weight jetDegreeWeight) he).trans hd
  rw [total_eq,top_extract] at hm
  simp only [Jet.total,Jet.pos] at hm
  omega

#print axioms top_valid
#print axioms top_cap
#print axioms top_nonzero
#print axioms top_degree
end ProximityGap.GradedQuotient
