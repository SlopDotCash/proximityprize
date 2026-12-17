/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CompressedContact

/-!
# Uniform degree constraints from a compressed Taylor fiber

The two height inequalities below hold simultaneously for all integer
parameters. The compression theorem and the application to polynomial
coefficients are written out in taylor-top-coefficient.md.
-/

namespace ProximityGap.TaylorTopCoefficient

open CompressedContact

/-- For a top-weight input, at least this many jet slots have positive index. -/
def slots (W c : Int) : Int := max ((W + 3) / 4) ((W - c + 2) / 3)

/-- A compressed exponent is below both supporting hyperplanes. -/
theorem height (x t W M c j a r : Int)
    (hr : r ≤ W - M) (hx : x ≤ upper t W M c j a r) :
    let h := x - lower M c j a r + 2*j + 3*a + 4*r
    let g := max 0 (a + r + M - W)
    3*(h + g) ≤ 5*W - 3*M + c ∧ 4*(h + g) ≤ 7*W - 4*M := by
  have hl := (lower_iff (lower M c j a r) M c j a r).mp (Int.le_refl _)
  let U := W - 2*r - a - max 0 (a + r + M - W)
  have hu : x ≤ U - j - a - r ∧ 2*x ≤ 3*U - M - r - 2*a - 3*j := by
    dsimp only [upper] at hx
    unfold U
    omega
  unfold U at hu
  dsimp only
  omega

/-- At the critical multiplicity the entire compressed basis is in the prefix. -/
theorem full_prefix (x t W M c j a r e : Int)
    (hr : r ≤ W - M) (hx : x ≤ upper t W M c j a r)
    (hM : M = W + e - slots W c + 1) :
    x - lower M c j a r + 2*j + 3*a + 4*r < W - e := by
  have h := height x t W M c j a r hr hx
  unfold slots at hM
  dsimp only at h
  omega

#print axioms height
#print axioms full_prefix

/-- Sum-of-orders estimate for a top coefficient. Here m is the contact
sum and d is the coefficient degree budget before charging the jet slots. -/
theorem sum_or_degree {s d t D W A l roots : Int}
    (hslots : l ≤ t) (hrate : A ≤ 2 * D)
    (hzeros : roots ≤ d - t * D + W)
    (hcontact : s ≤ (t - l) * A + 2 * roots) :
    s ≤ d ∨ 2 * (l * D - W) < d := by
  have h := Int.mul_le_mul_of_nonneg_left hrate (Int.sub_nonneg.mpr hslots)
  rw [Int.sub_mul, Int.sub_mul, Int.mul_left_comm t 2, Int.mul_left_comm l 2] at h
  rw [Int.sub_mul] at hcontact
  omega

#print axioms sum_or_degree

end ProximityGap.TaylorTopCoefficient
