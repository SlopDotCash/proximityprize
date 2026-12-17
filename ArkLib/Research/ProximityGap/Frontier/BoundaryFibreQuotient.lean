/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Two-point interchange at the boundary height

The Stepanov construction on a curve is written in boundary-fibre-quotient.md.
The three choices of auxiliary degrees, the final incidence contradictions
and the identities for an affine interchange are checked here.
-/

namespace ProximityGap.BoundaryFibreQuotient

/-- Variable count for exponents (i + Nj, Nk). -/
def unknowns (I J K : ℕ) := I * (J + 1) * (K + 1)

/-- Constraint count for multiplicity L, using four times the common degree
as the budget of distinct boundary points. -/
def constraints (d I L : ℕ) := L * (d * (I - 1) + 1) + 2 * d * L * (L - 1)

/-- Degree after restricting the auxiliary polynomial to the curve. -/
def degree (d N I J K : ℕ) := d * (I - 1 + N * (J + K))

def certificate (d N I J K L cap : ℕ) : Prop :=
  0 < I ∧ 0 < L ∧ I * (J + 1) ≤ N ∧
  constraints d I L < unknowns I J K ∧ degree d N I J K < (cap + 1) * L

theorem auxiliary_bounds :
    certificate 1 512 102 4 8 29 215 ∧
    certificate 1 1024 146 6 12 53 350 ∧
    certificate 2 1024 113 8 14 40 1132 := by
  unfold certificate constraints unknowns degree
  decide

theorem count_bound {d N I J K L cap m : ℕ} (hc : certificate d N I J K L cap)
    (hcpt : m * L ≤ degree d N I J K) : m ≤ cap := by
  by_contra h
  have hm := Nat.mul_le_mul_right L (show cap + 1 ≤ m from by omega)
  exact not_lt_of_ge (hm.trans hcpt) hc.2.2.2.2

/-- The count at any of the three non-symmetry alternatives is too small. -/
theorem excludes_boundary (q : ℕ) (hq : 142 ≤ q)
    (h : 2 * q * 29 ≤ degree 1 512 102 4 8 ∨
        4 * q * 53 ≤ degree 1 1024 146 6 12 ∨
        8 * q * 40 ≤ degree 2 1024 113 8 14) : False := by
  rcases h with h | h | h
  · have := count_bound auxiliary_bounds.1 h
    omega
  · have := count_bound auxiliary_bounds.2.1 h
    omega
  · have := count_bound auxiliary_bounds.2.2 h
    omega

section Affine
variable {F : Type*} [Field F]

/-- Rewrite an affine trace involution to find an ordinary nonzero value
for the independent exponents. -/
theorem affine_trace (x y b : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x + x⁻¹ + (y + y⁻¹) = b) :
    (x + y) * (x * y + 1) = b * x * y := by
  field_simp at h
  linear_combination h

theorem ratio_identity (x y b : F) (hx : x ≠ 0)
    (h : (x + y) * (x * y + 1) = b * x * y) :
    (y / x + 1) * (x * y + 1) = b * y := by
  field_simp
  linear_combination h

theorem recover_pair (x y v w b : F) (hx : x ≠ 0) (hb : b ≠ 0)
    (hy : y ≠ 0) (hv : v = y / x) (hw : w = x * y)
    (h : (x + y) * (x * y + 1) = b * x * y) :
    x = b * w / ((v + 1) * (w + 1)) ∧ y = v * x := by
  subst v w
  have hn : (y / x + 1) * (x * y + 1) ≠ 0 := by
    rw [ratio_identity x y b hx h]
    exact mul_ne_zero hb hy
  constructor
  · apply (eq_div_iff hn).mpr
    rw [ratio_identity x y b hx h]
    ring
  · rw [div_mul_cancel₀ y hx]

end Affine

#print axioms auxiliary_bounds
#print axioms count_bound
#print axioms excludes_boundary
#print axioms affine_trace
#print axioms ratio_identity
#print axioms recover_pair

end ProximityGap.BoundaryFibreQuotient
