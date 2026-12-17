/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.JetSeparantElimination
import ArkLib.Research.ProximityGap.Frontier.WeightedJetResultant

/-! # Degree of the equation obtained by eliminating a singular highest jet -/
set_option autoImplicit false
namespace ProximityGap.JetSeparantElimination
open PolynomialDifferential MvPolynomial
noncomputable section
variable {F : Type*} [CommRing F] {r : ℕ}

/-- A nonzero coefficient retains the eliminated exponent in its degree budget. -/
theorem coefficient_degree_add (Q : DifferentialPolynomial F (r + 1)) (j : ℕ)
    (hj : (presentation r Q).coeff j ≠ 0) :
    jetTotalDegree ((presentation r Q).coeff j) + j ≤ jetTotalDegree Q := by
  have h := Polynomial.le_natDegree_of_ne_zero hj
  rw [presentation_degree] at h
  have h' := h.trans (jetDegree_le_total Q (Fin.last (r + 1)))
  have hc := coefficient_degree Q j
  omega

/-- The highest-degree subtraction is preserved in the Sylvester determinant.
This includes degree zero, zero polynomials, and inseparable equations. -/
theorem lower_degree (Q : DifferentialPolynomial F (r + 1)) :
    jetTotalDegree (lower Q) ≤
      (jetDegree Q (Fin.last (r + 1)) - 1) * jetTotalDegree Q +
      jetDegree Q (Fin.last (r + 1)) * (jetTotalDegree Q - 1) -
      jetDegree Q (Fin.last (r + 1)) * (jetDegree Q (Fin.last (r + 1)) - 1) := by
  have hf : ∀ j, (presentation r Q).coeff j ≠ 0 →
      ((presentation r Q).coeff j).weightedTotalDegree jetDegreeWeight +
        1 * j ≤ jetTotalDegree Q := by
    intro j hj
    simpa only [one_mul, jetTotalDegree] using coefficient_degree_add Q j hj
  have hg : ∀ j, ((presentation r Q).derivative).coeff j ≠ 0 →
      (((presentation r Q).derivative).coeff j).weightedTotalDegree jetDegreeWeight +
        1 * j ≤ jetTotalDegree Q - 1 := by
    intro j hj
    rw [← presentation_derivative] at hj ⊢
    have h := coefficient_degree_add (separant Q (Fin.last (r + 1))) j hj
    simpa only [one_mul, jetTotalDegree] using h.trans (separant_total_le Q (Fin.last (r + 1)))
  have h := WeightedJetResultant.sharp_degree_le jetDegreeWeight
    (presentation r Q) (presentation r Q).derivative
    (jetDegree Q (Fin.last (r + 1))) (jetDegree Q (Fin.last (r + 1)) - 1) 1
    (jetTotalDegree Q) (jetTotalDegree Q - 1) hf hg
  simpa only [Nat.mul_one, lower, jetTotalDegree] using h

/-- A monotone envelope convenient for summing charges over irreducible factors. -/
theorem lower_degree_coarse (Q : DifferentialPolynomial F (r + 1)) {c ν : ℕ}
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c) (hν : jetTotalDegree Q ≤ ν) :
    jetTotalDegree (lower Q) ≤ 2 * c * ν := by
  apply (lower_degree Q).trans
  calc
    _ ≤ (jetDegree Q (Fin.last (r + 1)) - 1) * jetTotalDegree Q +
        jetDegree Q (Fin.last (r + 1)) * (jetTotalDegree Q - 1) := Nat.sub_le _ _
    _ ≤ c * ν + c * ν := by gcongr <;> omega
    _ = _ := by ring

#print axioms lower_degree
#print axioms lower_degree_coarse
end
end ProximityGap.JetSeparantElimination
