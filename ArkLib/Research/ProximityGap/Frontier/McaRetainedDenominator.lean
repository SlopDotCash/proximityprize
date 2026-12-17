/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Retained third-jet caps: arithmetic and algebra

Companion to `retained-cascade.md`. This checks the tail
subtraction identity, combined exponent alternatives, and exact degree
prices. It does not formalize the Hilbert, interpolation, persistence,
or operational MCA theorems.
-/

set_option autoImplicit false
namespace ProximityGap.McaRetainedDenominator

/-- Inclusion-exclusion for two multiple spaces commutes with removing
an exponent tail. The eight entries are dimensions in the written proof. -/
theorem two_differences (a b c d p q r s : ℤ) :
    (a-p)-(b-q)-(c-r)+(d-s) = (a-b-c+d)-(p-q-r+s) := by ring

/-- The auxiliary's existing exponent budget must be removed from the
shift of its omitted tail; it is not paid a second time. -/
theorem tail_shifts (v r e g u l : ℤ) :
    v-g-r*e = v-(r+1)*e-(g-e) ∧
    v-u-(r-l+1)*e = v-(r+1)*e-(u-l*e) ∧
    v-g-u-(r-l)*e = v-(r+1)*e-(g-e)-(u-l*e) := by
  constructor
  · ring
  constructor <;> ring

/-- Every monomial of a linear third-order, index-six equation satisfies
this combined exponent bound. -/
theorem index_six_cap (i j l : ℕ) (hl : l ≤ 1)
    (hw : i + 2*j + 3*l ≤ 6) : j + 2*l ≤ 3 := by omega

/-- A third-jet term ensures the lower alternative; no common maximizer
for the other gradings is assumed. -/
theorem combined_alternatives (u : ℕ) (hl : 2 ≤ u) (hu : u ≤ 3) :
    u = 2 ∨ u = 3 := by omega

/-- The per-division combined cap pays for the separant restoration. -/
theorem separant_restoration (cap units step : ℕ)
    (hs : 1 ≤ step) (hu : 2 ≤ units) (hc : step*units ≤ cap) :
    cap-step*units+(units-2) ≤ cap := by
  have h : units ≤ step*units := by
    simpa using Nat.mul_le_mul_right units hs
  omega

/-- 4320 times the five-variable mixed degree coefficient. -/
def mixed (a b c x y z r s t : ℚ) : ℚ :=
    c^3*(720*(x*s+r*y-y*s)-330*(x*t+r*z)+170*z*t) +
    3*c^2*(t*((720*b-330*c)*x+720*(a-b)*y+(170*c-330*a)*z) +
      z*((720*b-330*c)*r+720*(a-b)*s+(170*c-330*a)*t)) +
    6*c*z*t*(360*(2*a*b-b^2)-330*a*c+85*c^2)

def oldE3 : ℚ :=
    mixed 559 11 4 560 12 6 104000000000 2385110 889890 / 4320

def savingE3 : ℚ :=
    mixed 558 10 1 559 11 3 (104000000000-245270)
      (2385110-245270) (889890-3*245270) / 4320

/-- The new subtraction is positive at the previous E3 profile. -/
theorem saving_positive : 0 < savingE3 := by norm_num [savingE3, mixed]

/-- These prices are exact integers, so no rounding assumption is needed. -/
theorem old_price : oldE3 * ((2:ℚ)^27+2)^3 =
    136041226810569922465568051666272520000 := by
  norm_num [oldE3, mixed]

theorem retained_price : (oldE3-savingE3) * ((2:ℚ)^27+2)^3 =
    132026450516196948724851273053988397500 := by
  norm_num [oldE3, savingE3, mixed]

/-- The separant of a linear index-six polynomial has combined degree at most one. -/
theorem separant_combined_cap (i j : ℕ) (h : i + 2*j ≤ 3) : j ≤ 1 := by omega

/-- The three recurrence terms add at most two combined-degree units. -/
theorem recurrence_combined_cap (r s j ds : ℕ)
    (hs : s ≤ 1) (hj : j ≤ 4) (hds : ds ≤ 2) (hr : 2 ≤ r) :
    s + (r+1) ≤ r+2 ∧ j + (r-2) ≤ r+2 ∧ ds+r ≤ r+2 := by omega

/-- Closed direct price after evaluating the combined-cap volume gradient.
The geometric degree interpretation remains in the written companion. -/
def combinedDirect (a b h d : ℚ) : ℚ :=
    (40*b-74)*h + 40*(a-b)*d + 180*a*b - 90*b^2 - 444*a + 579

theorem combined_direct_233_10 : combinedDirect 232 9 233 10 * ((2:ℚ)^27+2)^4 =
    136933532545030344339106470364145190000 := by
  norm_num [combinedDirect]

/-- The independent lattice counterexample has a strictly larger cubic price. -/
theorem odd_shift_counterexample : (2301480 : ℕ) < 2322000 := by norm_num

/-- Combined-degree two excludes U2 from the separant. -/
theorem class_two_separant (j : ℕ) (h : j+2 ≤ 2) : j=0 := by omega

/-- In class two each recurrence term adds only one combined unit. -/
theorem class_two_recurrence (r j ds : ℕ) (hr : 2 ≤ r)
    (hj : j ≤ 3) (hds : ds ≤ 1) :
    j+(r-2) ≤ r+1 ∧ ds+r ≤ r+1 := by omega

/-- The spare recurrence step absorbs the initial combined degree two. -/
theorem class_two_terminal (i k : ℕ) (h : i ≤ k) : i+2 ≤ k+2 := by omega

/-- Exact arithmetic for the class-two coefficient returned by the independent
symbolic volume verifier; the volume identification is not formalized here. -/
theorem class_two_price_233_10 : (398535 / 2 : ℚ) * ((2:ℚ)^27+2)^4 =
    64666004745524646092613023026614675000 := by norm_num

end ProximityGap.McaRetainedDenominator

#print axioms ProximityGap.McaRetainedDenominator.two_differences
#print axioms ProximityGap.McaRetainedDenominator.tail_shifts
#print axioms ProximityGap.McaRetainedDenominator.index_six_cap
#print axioms ProximityGap.McaRetainedDenominator.separant_restoration
#print axioms ProximityGap.McaRetainedDenominator.retained_price

#print axioms ProximityGap.McaRetainedDenominator.recurrence_combined_cap
#print axioms ProximityGap.McaRetainedDenominator.combined_direct_233_10

#print axioms ProximityGap.McaRetainedDenominator.class_two_recurrence

#print axioms ProximityGap.McaRetainedDenominator.class_two_price_233_10
