/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Equiv.Defs

/-! # The moving corner in the four-cap MCA comparison

These are the lattice substitution, the correction for a negative third
exponent, and the endpoint implications in mca-four-caps.md. The estimates
from interpolation, mixed volumes and geometric cuts remain written inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaFourCaps

/-- Fix the first exponent and the index slack. In the extended omitted
region the second exponent is nonnegative but the third may have either sign. -/
abbrev Extended (c J i s : ℤ) :=
  { p : ℤ × ℤ // 0 ≤ p.1 ∧ i + 2*p.1 + 3*p.2 + s = c ∧ J < p.1 + 2*p.2 }

/-- The amount by which the fourth cap is exceeded. -/
abbrev Excess (c J i s : ℤ) :=
  { r : ℤ // 0 < r ∧ 2*i + 2*s + 3*r ≤ 2*c - 3*J }

/-- The index congruence is automatic in the new coordinate. -/
def clip (c J i s : ℤ) : Extended c J i s ≃ Excess c J i s where
  toFun p := ⟨p.val.1 + 2*p.val.2 - J, by
    have h := p.property
    omega⟩
  invFun r := ⟨(2*c - 3*J - 2*i - 2*s - 3*r.val, i + s + 2*r.val + 2*J - c), by
    have h := r.property
    change 0 ≤ 2*c - 3*J - 2*i - 2*s - 3*r.val ∧
      i + 2*(2*c - 3*J - 2*i - 2*s - 3*r.val) +
        3*(i + s + 2*r.val + 2*J - c) + s = c ∧
      J < 2*c - 3*J - 2*i - 2*s - 3*r.val + 2*(i + s + 2*r.val + 2*J - c)
    omega⟩
  left_inv p := by
    have h := p.property
    apply Subtype.ext
    apply Prod.ext
    · change 2*c - 3*J - 2*i - 2*s - 3*(p.val.1 + 2*p.val.2 - J) = p.val.1
      omega
    · change i + s + 2*(p.val.1 + 2*p.val.2 - J) + 2*J - c = p.val.2
      omega
  right_inv r := by
    apply Subtype.ext
    change 2*c - 3*J - 2*i - 2*s - 3*r.val + 2*(i + s + 2*r.val + 2*J - c) - J = r.val
    omega

/-- The same substitution preserves the jet degree used in the quadratic weight. -/
theorem weight {c J i s : ℤ} (p : Extended c J i s) :
    i + p.val.1 + p.val.2 = c - J - s - (clip c J i s p).val := by
  have h := p.property
  change i + p.val.1 + p.val.2 = c - J - s - (p.val.1 + 2*p.val.2 - J)
  omega

/-- The add-back simplex consists exactly of the negative third exponents. -/
theorem addBack {c J i s : ℤ} (r : Excess c J i s) :
    ((clip c J i s).symm r).val.2 < 0 ↔ i + s + 2*r.val < c - 2*J := by
  change i + s + 2*r.val + 2*J - c < 0 ↔ _
  omega

/-- On the add-back simplex the inequality ensuring a nonnegative second
exponent follows from the other inequalities. -/
theorem redundant {c J i s r : ℤ} (hi : 0 ≤ i) (hs : 0 ≤ s)
    (hr : 0 < r) (hJ : c ≤ 3*J) (h : i + s + 2*r < c - 2*J) :
    2*i + 2*s + 3*r ≤ 2*c - 3*J := by omega

/-- In the mixed body mT+nE the overflow changes sign at y=m/2+n. -/
theorem breakpoint (m n y : ℤ) :
    0 < (33*m + 36*n - 4*y) - 2*(17*m + 19*n - 3*y) ↔ m + 2*n < 2*y := by
  omega

def ceiling : ℕ := 154082834792844099867618288503616112020

/-- The three endpoint comparisons cover every survivor height. -/
theorem envelope {h M : ℕ} (lo : 7 ≤ h) (hi : h ≤ 631)
    (bound :
      624*M ≤ (631-h)*153796291375617219042703809998799317910 +
        (h-7)*152270271482097569114726724318932270209 ∨
      624*M ≤ (631-h)*153987111613365931590823162290862572077 +
        (h-7)*152376195874073988526720547481830780669 ∨
      624*M ≤ (631-h)*ceiling + (h-7)*152438752250491482973901982933508952444) :
    M ≤ ceiling := by
  unfold ceiling at *
  omega

theorem security {M p : ℕ}
    (hp : 52435875175126190479447740508185965837690552500527637822603658699938581184513 ≤ p)
    (cost : M ≤ 145008466259547473314688585214067302715 ∨ M ≤ ceiling) :
    M * 2^128 < p := by
  have hm : M ≤ ceiling := by
    unfold ceiling at *
    omega
  calc
    M * 2^128 ≤ ceiling * 2^128 := Nat.mul_le_mul_right _ hm
    _ < 52435875175126190479447740508185965837690552500527637822603658699938581184513 := by decide
    _ ≤ p := hp

theorem error_count : (2^30 + 1 - 731465952 : ℕ) = 342275873 := by decide

#print axioms clip
#print axioms weight
#print axioms addBack
#print axioms redundant
#print axioms breakpoint
#print axioms envelope
#print axioms security
#print axioms error_count

end ProximityGap.McaFourCaps
