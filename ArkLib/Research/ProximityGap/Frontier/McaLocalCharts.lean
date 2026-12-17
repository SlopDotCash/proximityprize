/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Choosing a local chart for the same evaluation determinant

The coefficient and arithmetic arguments from mca-local-charts.md.
The chart rank inputs, geometric sections and their costs are established
in the written argument.
-/

set_option autoImplicit false
namespace ProximityGap.McaLocalCharts

open Finset Polynomial

/-- Forgetting the highest derivative gives a free indeterminate.
Divisibility of the equation still forces divisibility of its separant.
The coefficient ring may itself be a multivariate polynomial ring. -/
theorem free_separant {R : Type*} [CommRing R] {a s r : R}
    (hd : C a ∣ C s * X + C r) : a ∣ s := by
  obtain ⟨q, hq⟩ := hd
  have h := congrArg (fun p : R[X] => p.coeff 1) hq
  simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one,
    coeff_C_of_ne_zero Nat.one_ne_zero, add_zero] at h
  exact ⟨q.coeff 1, h⟩

/-- When the original chart needs an extra order, use the free one.
Both inequalities concern the same ratio. -/
theorem local_bound {v old free : ℚ} {g μ : ℕ}
    (ho : g ≤ μ → old ≤ v) (hf : μ < g → free ≤ v) :
    (if g ≤ μ then old else free) ≤ v := by
  split
  · exact ho (by assumption)
  · exact hf (by omega)

/-- A line supporting the inner rank can be evaluated at a common
upper bound on the order of the two available equations. -/
theorem supporting_line {q x y g μ t O R : ℚ} (ht : 0 ≤ t)
    (hg : g ≤ μ) (hr : y + (q-g-x)*t ≤ R) :
    O-R ≤ O-y-(q-x)*t+t*μ := by
  linarith only [hr, mul_le_mul_of_nonneg_left hg ht]

/-- The contribution of the content is nondecreasing from order one
onwards. The discriminant bonus is already zero in that range. -/
theorem content_tail {n c t R z : ℚ} (hn : 0 ≤ n) (hc : 1 ≤ c) (ht : t ≤ R)
    (h : 0 < z + n * R - n * t) : 0 < z + n*c*R - n*t*c := by
  have hx := mul_nonneg (mul_nonneg hn (sub_nonneg.mpr hc)) (sub_nonneg.mpr ht)
  linarith only [h, hx]

/-- The degree-zero case uses the weight bound and content separately.
Here c is the sum of content orders, and t is the inner rank slope. -/
theorem no_roots {δ D c R t : ℚ} (hd : 4*D ≤ δ)
    (hc : c ≤ δ-D) (ht : 0 ≤ t) (hr : t ≤ R) :
    R*D + 3*D*(R-t) + t*c ≤ R*δ := by
  linarith only [mul_le_mul_of_nonneg_left hc ht,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hr)]

/-- Convert the discriminant degree into credit at a free coefficient
w. The nondiscriminant part is charged once. The variable x is the
weight of the squarefree factor in excess of rD. -/
theorem calibrated {δ Q D r x c n w d : ℚ} (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hb : 2*w*(r-1) ≤ n)
    (hd : d ≤ (r-1)*(r*D+2*x)) (hδ : D+c+r*D+x+Q ≤ δ) :
    n*(D+r*D+c)+w*(d-r*(r-1)*D) ≤ n*(δ-Q) := by
  linarith only [mul_le_mul_of_nonneg_left hd hw, mul_le_mul_of_nonneg_right hb hx,
    mul_le_mul_of_nonneg_left hδ hn]

/-- Summing local credits. The weight w must be fixed across the grid,
even when the local rank estimate changes. The constant b denotes
the average discriminant cost at the minimum possible weight rD. -/
theorem total_credit {ι : Type*} (s : Finset ι) (d c : ι → ℚ)
    {δ Q D r x w b : ℚ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hb : 2*w*(r-1) ≤ (s.card : ℚ))
    (hbase : (s.card : ℚ)*b = r*(r-1)*D)
    (hd : ∑ i ∈ s, d i ≤ (r-1)*(r*D+2*x))
    (hδ : D+(∑ i ∈ s, c i)+r*D+x+Q ≤ δ) :
    ∑ i ∈ s, (D+r*D+(s.card : ℚ)*c i + w*(d i-b)) ≤ (s.card : ℚ)*(δ-Q) := by
  have hg := calibrated (Nat.cast_nonneg (α := ℚ) s.card) hx hw hb hd hδ
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  rw [hbase]
  linarith only [hg]

/-- Sum the sitewise strict tests with one fixed degree bill.
The local loss f may be obtained in a different chart at each site.
Here pay is the gross marked count, u the coefficient of Q, R the
multiplier dimension and h the local credit including D. -/
theorem impossible {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    {f h : ι → ℚ} {pay bill u R Q δ : ℚ}
    (hu : 0 ≤ u) (hr : u ≤ R) (hq : 0 ≤ Q)
    (hg : ∑ i ∈ s, h i ≤ (s.card : ℚ)*(δ-Q))
    (hl : ∀ i ∈ s, bill + (s.card : ℚ)*f i < pay + R*h i)
    (hm : pay - u*Q - ∑ i ∈ s, f i ≤ bill-R*δ) : False := by
  have hsum := sum_lt_sum_of_nonempty hne hl
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have h1 := mul_le_mul_of_nonneg_left hg (hu.trans hr)
  have h2 := mul_le_mul_of_nonneg_right hr hq
  have h3 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℚ) s.card)
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℚ) s.card)
  linarith only [hsum, h1, h3, h4]

def earlyCost : ℕ := 45971167923773239927208126100959057709
def finalCost : ℕ := 80087370918416832130112614962853842696
def bls : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem prices :
    max 29525616414391029759239458174303047968
      4713809292892868013311074051890758400 ≤ finalCost ∧
    earlyCost + finalCost = 126058538842190072057320741063812900405 ∧
    2^128 * (earlyCost + finalCost) < bls ∧
    2^30+1-731270000 = (342471825 : ℕ) := by decide

theorem tolerance {M p : ℕ} (hp : bls ≤ p) (hm : M ≤ earlyCost + finalCost) :
    2^128*M < p :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) (lt_of_lt_of_le prices.2.2.1 hp)

#print axioms free_separant
#print axioms local_bound
#print axioms supporting_line
#print axioms content_tail
#print axioms no_roots
#print axioms calibrated
#print axioms total_credit
#print axioms impossible
#print axioms prices
#print axioms tolerance

end ProximityGap.McaLocalCharts
