/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Charging actual factor degrees in the half-rate MCA bound

These are the algebra behind the rescaled coordinate, the signed slope
comparison, and the aggregation of factor and section costs from
mca-pooled-degrees.md. The geometric bounds are hypotheses.
-/

set_option autoImplicit false
namespace ProximityGap.McaPooledDegrees

/-- On the differential graph, z is the separant times the second jet.
The derivative of z multiplied by the separant has no division. -/
theorem rescale {R : Type*} [CommRing R] {S E B C u₂ u₃ z : R}
    (hz : z = S*u₂) (hg : S*u₃+B*u₂+C = 0) :
    S*(E*u₂+S*u₃) = (E-B)*z-S*C := by
  rw [hz]
  calc
    _ = (E-B)*(S*u₂)-S*C+S*(S*u₃+B*u₂+C) := by ring
    _ = _ := by rw [hg, mul_zero, add_zero]

/-- In the signed comparison, increasing the weight beyond the lower
bound can only improve the surplus. -/
theorem signed {gap N R i δ low : ℤ} (slope : i*R ≤ N)
    (degree : low ≤ δ) (test : 0 < gap + N*low - R*i*low) :
    0 < gap + N*δ - R*i*δ := by
  have h := mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr degree)
  linarith only [h, test]

/-- At the centroid (1/3,1/6), the two free-coordinate lengths
give the first two entries of the gradient after clearing sixths. -/
theorem centroid (a b : ℤ) :
    (6*b - 2 - (b+1)) = 5*b-3 ∧
    (6*a - 2 - (a+1)) - (6*b - 2 - (b+1)) = 5*(a-b) := by
  constructor <;> ring

/-- The rescaled triangular boundary integral after clearing denominators.
The three samples at 0, 1/4, 1/2 have weights 1, 4, 1. -/
theorem boundary (a b : ℤ) :
    (4^2+4*3^2+2^2)*(b-1)*(2*a-b-1) = 56*(b-1)*(2*a-b-1) := by ring

/-- One common vector prices all the factors except the last survivor.
The entry limits on the sums use degree additivity. -/
theorem pool {ι : Type*} (s : Finset ι) (h d w cost : ι → ℕ)
    {height : ℕ}
    (hc : ∀ i ∈ s, cost i ≤ (1486*h i + 37627*d i + 197326*w i)*10^30)
    (hh : (∑ i ∈ s, h i) ≤ 1826-height)
    (hd : (∑ i ∈ s, d i) ≤ 85)
    (hw : (∑ i ∈ s, w i) ≤ 35) :
    (∑ i ∈ s, cost i) ≤ (1486*(1826-height) + 37627*85 + 197326*35)*10^30 := by
  have hsum := Finset.sum_le_sum hc
  rw [← Finset.sum_mul] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ (by omega))

/-- Price of the regular part of the degree-seven survivor. -/
def sectionCost (h : ℕ) : ℕ :=
  ((2^29+4)^3/8)*(54*(134954000000+h*256140) +
    10*(h-6)*(1615879+6*256140) + 35*(2*h-7)*542203)

/-- All other contributions in the common units, including the singular
part of that survivor at the exit. -/
def units (h : ℕ) : ℕ :=
  1 + (1486*(1826-h) + 37627*85 + 197326*35) + (81*h+2039*7+15487*3)

def ceiling : ℕ := 153964016710573627835468636394355630120

/-- The maximum occurs at the largest height. -/
theorem pooled_bound {h : ℕ} (lo : 7 ≤ h) (hi : h ≤ 631) :
    units h * 10^30 + sectionCost h ≤ ceiling := by
  unfold units sectionCost ceiling
  norm_num
  omega

/-- The ordinary alternatives and the degree-seven alternative all fit
the BLS scalar budget. -/
theorem security {M p : ℕ}
    (hp : 52435875175126190479447740508185965837690552500527637822603658699938581184513 ≤ p)
    (cases : M ≤ 141696525775949400492571887192126348377 ∨
      ∃ h : ℕ, 7 ≤ h ∧ h ≤ 631 ∧ M ≤ units h * 10^30 + sectionCost h) :
    M * 2^128 < p := by
  have hm : M ≤ ceiling := by
    rcases cases with h | ⟨h, hlo, hhi, hM⟩
    · exact h.trans (by decide)
    · exact hM.trans (pooled_bound hlo hhi)
  calc
    M * 2^128 ≤ ceiling * 2^128 := Nat.mul_le_mul_right _ hm
    _ < 52435875175126190479447740508185965837690552500527637822603658699938581184513 := by decide
    _ ≤ p := hp

theorem error_count :
    (2^30+1-731465959 : ℕ) = 342275866 ∧ 342275866-342271825 = (4041 : ℕ) := by decide

/-- A direct second-order comparison after supplying the lattice sums. -/
theorem second_order :
    (1186000*731465959*13153579561817502697678852743 -
      (2^29-1)*12309628986574846953289595119683280 -
      2^30*4472484400868710455980039039688215 : ℕ) =
      27859117948862222682885856409760 := by decide

#print axioms second_order
#print axioms centroid
#print axioms rescale
#print axioms signed
#print axioms boundary
#print axioms pool
#print axioms pooled_bound
#print axioms security
#print axioms error_count

end ProximityGap.McaPooledDegrees
