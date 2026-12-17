/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

/-!
# Two simultaneous jet gradings

Elementary support and case-coverage lemmas for the degree-28 certificate
in `multigrade-contact.md`. These do not formalize the signed quotient,
rank count, separant estimate, regular-section geometry, or a list endpoint.
-/
set_option autoImplicit false
namespace ProximityGap.MixedGradeContact

/-- A monomial attaining t+x supplies the lower bound on 3t+2x. -/
theorem grade_lower (t x w nu mu : ℤ)
    (hx : x ≤ w) (hnu : t + x = nu) (hmu : 3*t + 2*x ≤ mu) :
    3*nu-w ≤ mu := by omega

/-- Every monomial satisfies the upper bound for the second grade. -/
theorem grade_upper (t x d nu : ℤ) (ht : t ≤ d) (hnu : t+x ≤ nu) :
    3*t+2*x ≤ 2*nu+d := by omega

/-- At degree 28, the two single-grade schedules leave only fifteen pairs.
The final disjunct is exactly the set checked with an intersected support. -/
theorem degree28_schedule_cover (nu mu : ℤ)
    (hnu : 28 ≤ nu ∧ nu ≤ 39) (hmu : 84 ≤ mu ∧ mu ≤ 106)
    (hlo : 3*nu-11 ≤ mu) (hhi : mu ≤ 2*nu+28) :
    (nu ≤ 31 ∨ 37 ≤ nu) ∨ (mu ≤ 92 ∨ 102 ≤ mu) ∨
      ((nu = 33 ∧ 93 ≤ mu ∧ mu ≤ 94) ∨
       (nu = 34 ∧ 93 ≤ mu ∧ mu ≤ 96) ∨
       (nu = 35 ∧ 94 ≤ mu ∧ mu ≤ 98) ∨
       (nu = 36 ∧ 97 ≤ mu ∧ mu ≤ 100)) := by omega

end ProximityGap.MixedGradeContact
