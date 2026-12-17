/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PlaneSiteDebits

/-!
# Incidences between a seven-site plane and a Pasch configuration

The five-unit calculation uses all inside incidences on lines outside the
large planes, including lines with no outside site. The geometric hypotheses
and profile exhaustion are detailed in `plane-pasch-flags.md`.
-/
set_option autoImplicit false

namespace ProximityGap.PlanePaschFlags

open AffineLinePencils PlaneSiteDebits

/-- The two larger profiles need no part of their plane charge on their lines. -/
theorem promoted (c : ℕ) (hc : c ∈ Set.Icc 7 15) :
    3*(scale/4) + scale/4*c + scale/24 ≤ price c := by
  obtain ⟨_, _⟩ := hc
  interval_cases c <;> decide

/-- The charge on an inside incidence at a high site. -/
theorem high_flag (d : ℕ) (hd : d ∈ Set.Icc 4 15) :
    11*scale/48 ≤ portion d := by
  obtain ⟨_, _⟩ := hd
  interval_cases d <;> decide

/-- Outside degree zero uses the entire uncovered-site price. -/
def outside (d : ℕ) : ℕ := if d = 0 then 17*scale/4 else d*portion d

theorem outside_prices (d : ℕ) (hd : d ≤ 15) :
    scale/4 ≤ outside d ∧
    (outside d + 3*(scale/4) ≤ 2*scale →
      d = 2 ∧ scale/4 + scale/3 ≤ outside d ∨
      d = 3 ∨ d = 4 ∧ scale/4 + 2*scale/3 ≤ outside d) := by
  interval_cases d <;> decide

/-- Six costly lines cannot coexist with even one exceptional plane.
Each such plane can debit at most one line on each side of the intersection. -/
theorem shared_triple (costly exceptions : ℕ) (hc : 6 ≤ costly)
    (hb : 175*costly + 516*exceptions ≤ 1200 + 120*exceptions) :
    costly = 6 ∧ exceptions = 0 := by omega

theorem second_site (costly exceptions : ℕ) (hc : 7 ≤ costly)
    (hb : 175*costly + 516*exceptions ≤ 1200 + 240*exceptions) :
    False := by omega

/-- An overlapping pair forces at least four lines, or five if a promoted
plane participates. The latter retains its entire plane payment. -/
theorem meeting (exceptions promotedCount : ℕ)
    (hb : 175*(4+promotedCount) + 516*(exceptions+promotedCount)
      ≤ 1200 + 120*exceptions) :
    exceptions ≤ 1 ∧ promotedCount = 0 := by omega

/-- A star occupies 6j+1+2k sites. The allowance on the right permits
one exceptional plane to debit one selected line per participant. -/
theorem star (u v y w j k z x p t : ℕ)
    (hj : j = 2 ∨ j = 3)
    (hspace : 7*u+9*v+11*y+13*w+6*j+1+2*k ≤ 32)
    (hcover : 32+2*t ≤ z+x+7*u+9*v+11*y+13*w+6*j+1+2*k)
    (hp : 60*x ≤ p)
    (hb : 175*(2*j+k) + 60*(z+3*u+9*v+7*y) + 516*y + 540*w + p
      ≤ 1200 + 60*(j+t)) : False := by
  have : u+w ≤ 2 := by omega
  omega

/-- The exceptional plane price p uses units of 1/240. The site sum x may
count a site twice if it belongs to both exceptional planes. -/
theorem disjoint (u v y w z x p t : ℕ)
    (hspace : 7*u+9*v+11*y+13*w ≤ 32)
    (hcover : 32+2*t ≤ z+x+7*u+9*v+11*y+13*w)
    (hp : p = 0 ∧ x = 0 ∧ t = 0 ∧ z+7*u+9*v+11*y+13*w = 32 ∨
      60*x < p ∧ 516 ≤ p)
    (hodd : 0 < t → 720 + 60*x < 2*p)
    (hb : 60*(z+3*u+9*v+7*y) + 516*y + 540*w + p ≤ 1200 + 60*t) :
    p = 0 ∧ y = 0 ∧
      ((u = 2 ∧ v = 0 ∧ w = 1 ∧ z = 5) ∨
       (u = 3 ∧ v = 0 ∧ w = 0 ∧ z = 11) ∨
       (u = 3 ∧ v = 1 ∧ w = 0 ∧ z = 2) ∨
       (u = 4 ∧ v = 0 ∧ w = 0 ∧ z = 4)) := by
  have hcount : 3 ≤ u+w ∧ u+w ≤ 4 := by omega
  have hw : w ≤ 1 := by omega
  have hu : u+w = 4 → u = 4 := by omega
  have hzero : p = 0 := by
    by_cases h : u+w = 4
    · have := hu h
      omega
    · omega
  have hu' : u = 2 ∨ u = 3 ∨ u = 4 := by omega
  have hy : y = 0 := by omega
  have hv : v = 0 ∨ v = 1 := by omega
  rcases hu' with h|h|h <;> rcases hv with h'|h' <;> omega

/-- If all sites have degree three in outside triples and every such
triple has two Pasch planes, then the outside size must be even. -/
theorem pasch_parity (z triples planes : ℕ)
    (h₁ : 3*z = 3*triples) (h₂ : 2*triples = 4*planes) :
    z % 2 = 0 := by omega

/-- A triple with j outside sites uses j choose 2 outside pairs. -/
theorem pair_count (j : ℕ) (hj : j ≤ 3) :
    j ≤ 3-j + j*(j-1)/2 := by
  interval_cases j <;> decide

/-- Each of the two joins per low incidence is either a five-site plane or
gives two high incidences via the other two lines of a Pasch plane. -/
theorem joins (low high five pasch : ℕ)
    (h₁ : 2*low = five+pasch) (h₂ : 2*pasch ≤ 3*high) :
    4*low ≤ 3*high+2*five := by omega

/-- Scale by 48. Equality of all charges would force six flags with
a 3 to 4 split, which is impossible. -/
theorem four_outside (two four low high five : ℕ)
    (hpairs : 6+four ≤ low+high+two)
    (hjoins : 4*low ≤ 3*high+2*five)
    (hbudget : 48+16*two+32*four+4*low+11*high+12*five ≤ 96) : False := by
  have heq : low+high = 6 ∧ 4*low = 3*high := by omega
  omega

end ProximityGap.PlanePaschFlags
