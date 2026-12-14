/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceBands
import Mathlib.Tactic.Ring

/-! # The length test on polynomial blocks in four variables

Use iterated polynomial rings, adjoining successive positive slots
in order. The nested coefficient calculation below verifies the
unipotent substitution used by the weight-eight row test.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.TraceBands

variable {K : Type*} [Field K]

/-- Unipotent substitution with constant slot one. The coefficient
of this term before substitution is b. -/
noncomputable def term (f : Key) (b : K) : K[X][X][X][X] :=
  let A : K[X] := X + 1
  let B : K[X][X] := X + C A
  let D : K[X][X][X] := X + C B
  C (C (C (C b * A^f.i) * B^f.j) * D^f.a) * (X + C D)^f.r

/-- Extract slots four through one, in that order. -/
noncomputable def extract (e : Key) (P : K[X][X][X][X]) : K :=
  (((P.coeff e.r).coeff e.a).coeff e.j).coeff e.i

private theorem layer {R : Type*} [CommRing R] (d b : R) (m n k : ℕ) :
    (C (d * b^m) * (X + C b)^n).coeff k =
      d * b^(m+(n-k)) * (n.choose k : R) := by
  rw [coeff_C_mul, coeff_X_add_C_pow, pow_add]
  simp only [mul_assoc]

/-- Each column is the product of four nested binomial coefficients. -/
theorem extract_term (e f : Key) (b : K) :
    extract e (term f b) = (entry e f : K) * b := by
  simp only [term, extract]
  rw [layer (R := K[X][X][X]) _ _ f.a f.r e.r]
  by_cases hr : e.r ≤ f.r
  · have ha : f.a + (f.r-e.r) = f.a + f.r-e.r := by omega
    rw [ha, coeff_mul_natCast, layer (R := K[X][X]) _ _ f.j _ e.a]
    by_cases hs : e.a ≤ f.a + f.r-e.r
    · have hj : f.j + (f.a + f.r-e.r-e.a) = f.j + f.a + f.r-(e.r+e.a) := by omega
      simp only [hj, coeff_mul_natCast]
      rw [layer (R := K[X]) _ _ f.i _ e.j]
      by_cases ht : e.j ≤ f.j + f.a + f.r-(e.r+e.a)
      · have hi : f.i + (f.j + f.a + f.r-(e.r+e.a)-e.j) =
            len f - (e.r+e.a+e.j) := by unfold len; omega
        simp only [hi, coeff_mul_natCast]
        rw [coeff_C_mul, coeff_X_add_one_pow]
        unfold entry
        push_cast
        ring
      · simp [entry, Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)]
    · simp [entry, Nat.choose_eq_zero_of_lt (lt_of_not_ge hs)]
  · simp [entry, Nat.choose_eq_zero_of_lt (lt_of_not_ge hr)]

theorem extract_block (S : Finset Key) (v : Key → K) (e : Key) :
    extract e (∑ f ∈ S, term f (v f)) = row S v e := by
  simp only [extract, finsetSum_coeff]
  exact sum_congr rfl fun f _ => extract_term e f (v f)

/-- The length-sensitive contact inequality stated on polynomial
coefficients, with all six length bands available. -/
theorem polynomial_length_bound {S : Finset Key} {v : Key → K} {e : Key}
    {g u j : ℕ} {P : K[X][X][X][X]}
    (hchar : (637560 : K) ≠ 0) (he : wt e = 8) (hr : e.r ≤ 1)
    (hP : P = ∑ f ∈ S, term f (v f)) (hne : extract e P ≠ 0)
    (hs : ∀ f ∈ S, wt f ≤ 8 ∧ f.r ≤ 1 ∧ g + 8 ≤ wt f + u + j + len e)
    (hlow : ∀ k, wt k + u < 8 → extract k P = 0)
    (hshort : ∀ k, wt k = 8 → len k < len e → extract k P = 0) :
    g + loss (len e) u ≤ j + len e + u := by
  simp only [hP, extract_block] at hne hlow hshort
  exact length_bound hchar he hr hne hs hlow hshort

#print axioms extract_term
#print axioms extract_block
#print axioms polynomial_length_bound

end ProximityGap.TraceBands
