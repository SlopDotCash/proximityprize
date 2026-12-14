/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from viftode4/ArkLib at 1a7229e40238c1be0935fc885010233109cee412.
-/
import CompPoly.Univariate.Linear
import Mathlib.Data.Fintype.Pi

/-!
# Coefficient vectors for computable polynomials of bounded degree

The first `d + 1` coefficients determine a degree-at-most-`d` polynomial.
The finite enumeration is available explicitly to avoid a second global instance.
-/

/-- Bridge: at a `ℕ`-valued cutoff, the `Set`-valued `CompPoly.CPolynomial.degreeLE` agrees with
`natDegree`. -/
theorem CompPoly.CPolynomial.mem_degreeLE_iff_natDegree_le (R : Type _) [Semiring R] [BEq R]
    [LawfulBEq R] {d : ℕ} {p : CompPoly.CPolynomial R} :
    p ∈ CompPoly.CPolynomial.degreeLE (R := R) (d : WithBot ℕ) ↔ p.natDegree ≤ d := by
  rw [CompPoly.CPolynomial.mem_degreeLE]
  rcases eq_or_ne p 0 with rfl | hp
  · simp [CompPoly.CPolynomial.natDegree_zero]
  · rw [CompPoly.CPolynomial.degree_eq_natDegree p hp, Nat.cast_le]

/-- Reading off the coefficients on `Fin (d + 1)` injectively determines a polynomial in
`CompPoly.CPolynomial.degreeLE R d`: any coefficient outside that window is forced to be `0`. -/
theorem CompPolynomialDegreeLE.coeff_injective (R : Type _) [Semiring R] [BEq R] [LawfulBEq R]
    (d : ℕ) : Function.Injective
      (fun p : CompPoly.CPolynomial.degreeLE (R := R) (d : WithBot ℕ) =>
        fun i : Fin (d + 1) => p.1.coeff i) := by
  intro p q h
  have hp := (CompPoly.CPolynomial.mem_degreeLE_iff_natDegree_le R).mp p.2
  have hq := (CompPoly.CPolynomial.mem_degreeLE_iff_natDegree_le R).mp q.2
  refine Subtype.ext (CompPoly.CPolynomial.eq_iff_coeff.mpr fun i => ?_)
  by_cases hi : i ≤ d
  · exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [CompPoly.CPolynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_le.mp hi)),
      CompPoly.CPolynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (not_le.mp hi))]

/-- Computable univariate polynomials of degree at most `d` are finite whenever `R` is,
via the injective coefficient-vector map on `Fin (d + 1)`. -/
@[instance_reducible]
noncomputable def CompPolynomialDegreeLE.fintype (R : Type _) [Semiring R] [BEq R] [LawfulBEq R] [Fintype R] (d : ℕ) :
    Fintype (CompPoly.CPolynomial.degreeLE (R := R) (d : WithBot ℕ)) :=
  Fintype.ofInjective _ (CompPolynomialDegreeLE.coeff_injective R d)

#print axioms CompPoly.CPolynomial.mem_degreeLE_iff_natDegree_le
#print axioms CompPolynomialDegreeLE.coeff_injective
#print axioms CompPolynomialDegreeLE.fintype
