/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! # Reciprocal jets in the half-rate MCA comparison

The polynomial change of coordinates and the numerical consequences of the
dimension and price estimates in mca-infinity-determinant.md. The estimates
from local ranks, mixed degrees and geometric cuts remain written inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaInfinityDeterminant
open Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- Subtract the Euler operator from the current degree bound. -/
def step (d : ℕ) (P : R[X]) : R[X] := C (d : R) * P - X * derivative P

theorem step_coeff (d j : ℕ) (P : R[X]) :
    (step d P).coeff j = ((d : R) - j) * P.coeff j := by
  unfold step
  rw [coeff_sub, coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

theorem step_degree {d : ℕ} {P : R[X]} (h : P.natDegree ≤ d) :
    (step d P).natDegree ≤ d - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [step_coeff]
  by_cases H : i = d
  · rw [H, sub_self, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega), mul_zero]

/-- The polynomial version of the reciprocal jet of any order. -/
def jet (d : ℕ) (P : R[X]) : ℕ → R[X]
  | 0 => P
  | i + 1 => step (d-i) (jet d P i)

theorem jet_degree {d : ℕ} {P : R[X]} (h : P.natDegree ≤ d) (i : ℕ) :
    (jet d P i).natDegree ≤ d - i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [jet, ← Nat.sub_sub]
    exact step_degree ih

theorem jet_two (d : ℕ) (P : R[X]) :
    jet (d+1) P 2 =
      C ((d : R) + 1) * C (d : R) * P -
      2 * C (d : R) * X * derivative P + X^2 * derivative (derivative P) := by
  simp only [jet, step, Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_add, Nat.cast_one,
    map_sub, map_add, map_one, derivative_mul, derivative_C, derivative_X, derivative_one]
  ring

end

/-- Both families have disjoint diagonal exponents. -/
theorem separate {i a b : ℕ} (ha : a < i) : a ≠ b+i := by omega

theorem gain {M D t I : ℕ} (h : D*t < M) :
    I + (M-D*t+I) = M + 2*I - D*t := by omega

/-- The corrected dimension comparison and its one-agreement control,
given the values of the four lattice sums. -/
theorem comparison :
    let N : ℤ := 13930687367032568913737364960
    let J : ℤ := 13190764386582505474368750073876276
    let I : ℤ := 4932188433192433263435231934574976
    let R : ℤ := 4792633028576738227731922168177939
    let raw := 1200000*731465953*N - (2^29-1)*J - 2^30*R
    raw + I < 0 ∧
    raw + 2*I = 32686510112718775502023549321780 ∧
    raw + 2*I - 1200000*N = -16684138330326363920982814402678220 := by decide

/-- The derivative extractor used on the cubic mixed price. For a quintic
the correction depends only on the leading coefficient, so it disappears
in the second extraction used for the Hessian. -/
theorem stencil {R : Type*} [CommRing R] (a b c d e f : R) :
    let P := fun t : R => a+b*t+c*t^2+d*t^3+e*t^4+f*t^5
    8*(P 1-P (-1))-P 2+P (-2) = 12*(b-4*f) := by
  dsimp
  ring

/-- Degree scaling in the two gradings, with the factor six for the
six copies on a generic graph line. -/
theorem graph_scale {d h l : ℕ} (hdeg : 6*d ≤ 6^4*h) :
    d*l^3 ≤ (6*l)^3*h := by
  have hd : d ≤ 216*h := by omega
  exact (Nat.mul_le_mul_right _ hd).trans_eq (by ring)

def ceiling : ℕ := 154033575581378004501610916985224810008

/-- Upper interpolation of the unrounded affine price by separately
rounded endpoint bounds. The left endpoint is more expensive. -/
theorem interpolate {h M : ℕ} (lo : 7 ≤ h) (hi : h ≤ 631)
    (hb : 624*M ≤ (631-h)*ceiling +
          (h-7)*152287547077760629980094208794030552344) :
    M ≤ ceiling := by
  unfold ceiling at *
  omega

/-- Budget implication conditional on the two written cost comparisons. -/
theorem security {M p : ℕ}
    (hp : 52435875175126190479447740508185965837690552500527637822603658699938581184513 ≤ p)
    (cases : M ≤ 144284559326448903530667467322159471855 ∨
      ∃ h : ℕ, 7 ≤ h ∧ h ≤ 631 ∧ 624*M ≤ (631-h)*ceiling +
        (h-7)*152287547077760629980094208794030552344) :
    M * 2^128 < p := by
  have hm : M ≤ ceiling := by
    rcases cases with h | ⟨h, h₁, h₂, h₃⟩
    · exact h.trans (by decide)
    · exact interpolate h₁ h₂ h₃
  calc
    M * 2^128 ≤ ceiling * 2^128 := Nat.mul_le_mul_right _ hm
    _ < 52435875175126190479447740508185965837690552500527637822603658699938581184513 := by decide
    _ ≤ p := hp

theorem error_count : (2^30+1-731465953 : ℕ) = 342275872 := by decide

#print axioms jet_degree
#print axioms jet_two
#print axioms comparison
#print axioms graph_scale
#print axioms security
#print axioms error_count

end ProximityGap.McaInfinityDeterminant
