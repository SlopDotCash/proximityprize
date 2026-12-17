/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Constraints on the palette at one external label

The exchange formula, the elementary grid relation, the small-denominator
certificate and the inclusive integer bounds on the list. The cyclotomic
exception count and the finite incidence tests are separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.ListPalettePlanes
open Finset

variable {K : Type*} [Field K]

/-- On removing a single site from an interpolation sample, the change at
the query site is linear in the reciprocal displacement. -/
theorem facet (A B b i j : K) :
    (A - B/(b-i)) - (A - B/(b-j)) = -B * (1/(b-i) - 1/(b-j)) := by
  simp only [div_eq_mul_inv]
  ring

/-- The two removed labels determine the relative change of prediction. -/
theorem exchange (a b x y c d e t u v : K)
    (ha : a ≠ x) (ha' : a ≠ y) (hb : b ≠ x) (hb' : b ≠ y) (hu : u ≠ 0)
    (atNew : e = t * u) (atQuery : d - c = t * v) :
    d-c = (e*(v*(b-x)*(b-y))/(u*(a-x)*(a-y))) *
      ((a-x)/(b-x)) * ((a-y)/(b-y)) := by
  rw [atQuery, atNew]
  field_simp

/-- Ratios of changes on adjacent edges are ratios of differences of the
reciprocal coordinates. This form also clears a possible common scale. -/
theorem adjacent (a b y z s : K)
    (hy : b ≠ y) (hz : b ≠ z) (ha : b ≠ a) :
    s*((a-y)/(b-y))*(1/(b-z)-1/(b-a)) =
    s*((a-z)/(b-z))*(1/(b-y)-1/(b-a)) := by
  field_simp
  ring

/-- The three signed areas of the coordinate pairs give a relation in
a progression on two generators. -/
theorem areas (x y a b c d e f : K) :
    (c*f-d*e)*(a*x+b*y) + (e*b-f*a)*(c*x+d*y) + (a*d-b*c)*(e*x+f*y) = 0 := by
  ring

/-- The first small remainder in Euclid has smallest denominator among
small lattice vectors. The signs in the two columns are opposite. -/
theorem euclid (A B C D H : ℤ) (a : H < A) (b : 0 ≤ B) (c : 0 ≤ C) (d : H < D)
    (h : 0 ≤ H) (u v : ℤ) (neq : u ≠ 0 ∨ v ≠ 0)
    (small : |u * A + v * B| ≤ H) : H < |u*C-v*D| := by
  rcases abs_le.mp small with ⟨lo,hi⟩
  by_cases hv : v = 0
  · have hu := neq.resolve_right (not_not.mpr hv)
    subst v
    rcases lt_or_gt_of_ne hu with hn|hp
    · nlinarith
    · nlinarith
  rcases lt_or_gt_of_ne hv with hn|hp
  · have hu : 0 ≤ u := by
      by_contra! hu
      nlinarith
    apply lt_of_lt_of_le _ (le_abs_self _)
    nlinarith [mul_nonneg hu c]
  · have hu : u ≤ 0 := by
      by_contra! hu
      nlinarith
    apply lt_of_lt_of_le _ (neg_le_abs _)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hu c]

/-- Keep the integrality of each core multiplicity. -/
theorem core (m t : ℤ) : 2*t*m - t*(t+1) ≤ m*(m-1) := by
  rcases le_or_gt m t with h|h
  · nlinarith [mul_nonneg (show 0 ≤ t-m by omega) (show 0 ≤ t+1-m by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ m-t by omega) (show 0 ≤ m-t-1 by omega)]

/-- Each directed exchange is seen at both gained sites. -/
theorem population {ι : Type*} (s : Finset ι) (m : ι → ℤ) (M t E : ℤ)
    (mass : ∑ i ∈ s, m i = 528 * M)
    (cost : 2 * ∑ i ∈ s, m i * (m i - 1) ≤ E * M) :
    (2112*t-E)*M ≤ 2*t*(t+1)*(s.card : ℤ) := by
  have step := sum_le_sum (s := s) (fun i _ => core (m i) t)
  rw [sum_sub_distrib, ← mul_sum, mass, sum_const, nsmul_eq_mul] at step
  linarith

/-- The two grids of projections have different costs. -/
theorem lines (a b c d e f g : ℤ)
    (count : a + b + c + d + e ≤ 221) (hb : b ≤ 120)
    (hc : c ≤ 4) (hd : d ≤ 2) (he : e ≤ 1)
    (hf : f ≤ 528) (hg : g ≤ 66) :
    12*a+13*b+14*c+17*d+40*e+f+g+16 ≤ 3428 := by
  omega

/-- For the rank-three test, two exterior sites may be left uncontrolled. -/
theorem planes (m : ℤ) (h : m ≤ 2) :
    46*221+528+528+482*m ≤ (12186 : ℤ) := by omega

/-- The two-generator conclusion is strict even after taking three lists. -/
theorem three_lists (M : ℤ)
    (h : (2112 * 4 - 3428) * M ≤ 2 * 4 * (4 + 1) * 6395484834582200740856945226579827032800) :
    1000*M < 331 * (154095187621958656428822154526901524485 : ℤ) := by omega

/-- The three-generator conclusion with no omitted tests. -/
theorem single_list (M : ℤ)
    (h : (2112 * 11 - 11222) * M ≤ 2 * 11 * (11 + 1) * 6395484834582200740856945226579827032800) :
    1000*M < 913 * (154095187621958656428822154526901524485 : ℤ) := by omega

#print axioms facet
#print axioms exchange
#print axioms adjacent
#print axioms areas
#print axioms euclid
#print axioms core
#print axioms population
#print axioms lines
#print axioms planes
#print axioms three_lists
#print axioms single_list

end ProximityGap.ListPalettePlanes
