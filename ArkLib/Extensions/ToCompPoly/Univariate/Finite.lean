/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks

Ported from ArkLib PR #1511, commit a97aa3bf58894455d81fc8fa29f1ac4a719a13b2.
-/
import CompPoly.Univariate.ToPoly.Degree

/-!
# Equivalence for bounded polynomial enumeration

This equivalence identifies the finite search type with the exact Mathlib subtype.
The existing CompPoly API handles the existential and universal quantifiers.
-/

namespace CompPoly.CPolynomial

variable {R : Type*} [Semiring R] [BEq R] [LawfulBEq R]

/-- Conversion to Mathlib polynomials restricts to each strict degree bound. -/
noncomputable def degreeLTToPolyEquiv (k : ℕ) :
    ↥(degreeLT (R := R) k) ≃ ↥(Polynomial.degreeLT R k) :=
  Equiv.subtypeEquiv toPolyLinearEquiv.toEquiv fun p ↦ by
    change p ∈ degreeLT (R := R) k ↔ toPolyLinearEquiv p ∈ Polynomial.degreeLT R k
    rw [toPolyLinearEquiv_apply]
    exact degreeLT_toPoly

@[simp]
theorem degreeLTToPolyEquiv_apply (k : ℕ) (p : ↥(degreeLT (R := R) k)) :
    (degreeLTToPolyEquiv k p).val = p.val.toPoly := by
  change toPolyLinearEquiv p.val = p.val.toPoly
  exact toPolyLinearEquiv_apply p.val

end CompPoly.CPolynomial

#print axioms CompPoly.CPolynomial.degreeLTToPolyEquiv
#print axioms CompPoly.CPolynomial.degreeLTToPolyEquiv_apply
