/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring

/-! # Three-translate minors and the quintic antipodal obstruction

These are field-algebra components of `docs/research/proximity-gap/pp26-lift.md`.
The cyclotomic coefficient census and its large-order finite-field specialization
are exact executable certificates, not conclusions of this file.
-/

namespace ProximityGap.PrizeLift

variable {F : Type*} [Field F]

/-- The minor on the three rows `(1,a,u)`, `(1,b,v)`, `(1,c,w)`. -/
def affineMinor (a b c u v w : F) : F :=
  (b - a) * (w - u) - (c - a) * (v - u)

/-- Two minors of the ruled surface `(1,t,u,t*u)` force equal second coordinates.
This gives the three-translate test on coefficient supports `{0,1,m,m+1}`. -/
theorem ruled_minors_iff {a b c u v w : F}
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    (affineMinor a b c u v w = 0 ∧
      affineMinor a b c (a * u) (b * v) (c * w) = 0) ↔
    u = v ∧ v = w := by
  constructor
  · rintro ⟨h0, h1⟩
    have hid : (c - a) * (c - b) * (v - u) =
        affineMinor a b c (a * u) (b * v) (c * w) -
          c * affineMinor a b c u v w := by
      unfold affineMinor
      ring
    have hp : (c - a) * (c - b) * (v - u) = 0 := by
      rw [hid, h0, h1]
      ring
    have hvu : v = u := sub_eq_zero.mp
      ((mul_eq_zero.mp hp).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hcb)))
    have hwu : w = u := by
      have h : (b - a) * (w - u) = 0 := by
        simpa [affineMinor, hvu] using h0
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hba))
    exact ⟨hvu.symm, hvu.trans hwu.symm⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> unfold affineMinor <;> ring

/-- For the four coefficient indices `0,1,m,m+1`, three distinct translates
are dependent precisely when their `m`th powers agree, at the minor level. -/
theorem power_minors_iff {a b c : F} (m : ℕ)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    (affineMinor a b c (a ^ m) (b ^ m) (c ^ m) = 0 ∧
      affineMinor a b c (a * a ^ m) (b * b ^ m) (c * c ^ m) = 0) ↔
    a ^ m = b ^ m ∧ b ^ m = c ^ m :=
  ruled_minors_iff hba hca hcb

/-- Three consecutive nonzero coefficient indices give a nonzero minor. -/
theorem quadratic_minor_ne_zero {a b c : F}
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    affineMinor a b c (a ^ 2) (b ^ 2) (c ^ 2) ≠ 0 := by
  have h : affineMinor a b c (a ^ 2) (b ^ 2) (c ^ 2) =
      (b - a) * (c - a) * (c - b) := by
    unfold affineMinor
    ring
  rw [h]
  exact mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hca))
    (sub_ne_zero.mpr hcb)

/-- The unique disjoint-edge pairing of the ten edges of a five-vertex complete
 graph, up to relabeling, cannot pair all products with their negatives. -/
theorem disjoint_edge_pairing_impossible {a b c d e : F}
    (htwo : (2 : F) ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0)
    (h1 : a * b = -(c * d)) (h2 : a * c = -(b * e))
    (h3 : a * d = -(c * e)) (h4 : a * e = -(b * d))
    (h5 : b * c = -(d * e)) : False := by
  have hp : a ^ 2 * (b * c) = (d * e) * (b * c) := by
    calc
      _ = (a * b) * (a * c) := by ring
      _ = (-(c * d)) * (-(b * e)) := by rw [h1, h2]
      _ = _ := by ring
  have hpos : a ^ 2 = d * e := mul_right_cancel₀ (mul_ne_zero hb hc) hp
  have hn : a ^ 2 * (b * c * d * e) = (-(d * e)) * (b * c * d * e) := by
    calc
      _ = (a * d) * (a * e) * (b * c) := by ring
      _ = (-(c * e)) * (-(b * d)) * (-(d * e)) := by rw [h3, h4, h5]
      _ = _ := by ring
  have hneg : a ^ 2 = -(d * e) :=
    mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) he) hn
  have hz : d * e - (-(d * e)) = 0 := sub_eq_zero.mpr (hpos.symm.trans hneg)
  have hprod : (2 : F) * (d * e) = 0 := by
    calc
      _ = d * e - (-(d * e)) := by ring
      _ = 0 := hz
  exact (mul_ne_zero htwo (mul_ne_zero hd he)) hprod

/-- Once two antipodal pairs have been found, the second elementary coefficient
vanishes exactly when those four roots form a fourth-root coset. -/
theorem two_pairs_second_coefficient (a b c : F) :
    a * (-a) + a * b + a * (-b) + a * c + (-a) * b + (-a) * (-b) +
      (-a) * c + b * (-b) + b * c + (-b) * c = -(a ^ 2 + b ^ 2) := by
  ring

end ProximityGap.PrizeLift

#print axioms ProximityGap.PrizeLift.ruled_minors_iff
#print axioms ProximityGap.PrizeLift.power_minors_iff
#print axioms ProximityGap.PrizeLift.quadratic_minor_ne_zero
#print axioms ProximityGap.PrizeLift.disjoint_edge_pairing_impossible
#print axioms ProximityGap.PrizeLift.two_pairs_second_coefficient
