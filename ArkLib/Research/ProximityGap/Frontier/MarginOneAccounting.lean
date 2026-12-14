/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SaturatedHeadAccounting

/-! # What an extra label forces at margin one

The inputs are numerical consequences of the incidence geometry. The
three-head argument needs a determinant bound and disjoint assignment
of the labels. It does not require that all three populations be large.
-/

namespace ArkLib.ProximityGap.Frontier.MarginOneAccounting

open SaturatedHeadAccounting

variable {n d t e m a b c x y z h u : ℕ}

/-- A pair of cores of sizes `x,y` with `h` shared sites and `u` sites
outside both cores. One outside label supplies the third inequality. -/
def Geometry (n d t a b x y h u : ℕ) : Prop :=
  x + y + u = n + h ∧ h ≤ d ∧ t ≤ u + 2 * d ∧
    (h = d → a + b ≤ 2 * u + 1)

/-- All tight incidences required of the two heads and each outsider. -/
def Tight (d t x y h u : ℕ) : Prop :=
  x + 1 = t ∧ y + 1 = t ∧ h + 1 = d ∧ u + 2 * d = t

theorem forced_pair (hn : n = e + t) (hd : 3 ≤ d) (hm : n + 3 * d + 1 = 3 * t)
    (hab : Geometry n d t a b x y h u) (hl : e + 2 ≤ a + b)
    (hx : t ≤ x + 1) (hy : t ≤ y + 1) : Tight d t x y h u := by
  obtain ⟨_, _, _, hs⟩ := hab
  unfold Tight
  by_cases heq : h = d
  · have := hs heq
    omega
  omega

/-- Two heads and an arbitrary exceptional set of at most half the errors. -/
theorem two_rigidity (hn : n = e + t) (hd : 3 ≤ d) (hm : n + 3 * d + 1 = 3 * t)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y)
    (hab : Geometry n d t a b x y h u) (hc : 2 * c ≤ e)
    (hover : 2 * (e + 1) < a + b + c) : Tight d t x y h u := by
  have ha' := population_le hn ha
  have hb' := population_le hn hb
  exact forced_pair hn hd hm hab (by omega) (core_leak hn ha (by omega))
    (core_leak hn hb (by omega))

private theorem one_full (hn : n = e + t) (hd : 5 ≤ d) (he : 4 ≤ e)
    (hm : n + 3 * d + 1 = 3 * t)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y) (hc : Occupancy n t c z)
    (hdet : x + y + z ≤ n + 2 * d) (hover : 2 * (e + 1) < a + b + c) :
    t ≤ x + 1 ∨ t ≤ y + 1 := by
  by_contra! h
  have ha' : 2 * a ≤ e + 2 := by
    by_contra! h'
    exact h.1.not_ge (core_leak hn ha (by omega))
  have hb' : 2 * b ≤ e + 2 := by
    by_contra! h'
    exact h.2.not_ge (core_leak hn hb (by omega))
  have hc' := population_le hn hc
  have hx : t ≤ x + 2 := core_leak hn ha (by omega)
  have hy : t ≤ y + 2 := core_leak hn hb (by omega)
  have hz : t ≤ z + 1 := core_leak hn hc (by omega)
  omega

/-- An overrun on three noncollinear heads forces a tight pair. -/
theorem three_rigidity {i j r s : ℕ}
    (hn : n = e + t) (hd : 5 ≤ d) (he : 4 ≤ e) (hm : n + 3 * d + 1 = 3 * t)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y) (hc : Occupancy n t c z)
    (hdet : x + y + z ≤ n + 2 * d)
    (hab : Geometry n d t a b x y h u) (hac : Geometry n d t a c x z i r)
    (hbc : Geometry n d t b c y z j s)
    (hover : 2 * (e + 1) < a + b + c) :
    Tight d t x y h u ∨ Tight d t x z i r ∨ Tight d t y z j s := by
  have ha' := population_le hn ha
  have hb' := population_le hn hb
  have hc' := population_le hn hc
  have hxy := one_full hn hd he hm ha hb hc hdet hover
  have hxz := one_full hn hd he hm ha hc hb (by omega) (by omega)
  have hyz := one_full hn hd he hm hb hc ha (by omega) (by omega)
  by_cases hx : t ≤ x + 1
  · rcases hyz with hy | hz
    · exact Or.inl (forced_pair hn (by omega) hm hab (by omega) hx hy)
    · exact Or.inr (Or.inl (forced_pair hn (by omega) hm hac (by omega) hx hz))
  exact Or.inr (Or.inr (forced_pair hn (by omega) hm hbc (by omega)
    (hxy.resolve_left hx) (hxz.resolve_left hx)))

/-- Degree one has its own sharp three-head obstruction. The union
inequality allows all three pair intersections. -/
theorem degree_one {i j r s : ℕ}
    (hn : n = 3 * m + 2) (ht : t = m + 2)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y) (hc : Occupancy n t c z)
    (hab : Geometry n 1 t a b x y h u) (hac : Geometry n 1 t a c x z i r)
    (hbc : Geometry n 1 t b c y z j s)
    (hunion : x + y + z ≤ n + h + i + j) : a + b + c ≤ 5 * m + 3 := by
  have he : n = 2 * m + t := by omega
  have ha' := population_le he ha
  have hb' := population_le he hb
  have hc' := population_le he hc
  by_contra! hlg
  have hx : t ≤ x + 1 := core_leak he ha (by omega)
  have hy : t ≤ y + 1 := core_leak he hb (by omega)
  have hz : t ≤ z + 1 := core_leak he hc (by omega)
  obtain ⟨_, _, _, hab'⟩ := hab
  obtain ⟨_, _, _, hac'⟩ := hac
  obtain ⟨_, _, _, hbc'⟩ := hbc
  have h0 : h ≠ 1 := fun eq ↦ by have := hab' eq; omega
  have i0 : i ≠ 1 := fun eq ↦ by have := hac' eq; omega
  have j0 : j ≠ 1 := fun eq ↦ by have := hbc' eq; omega
  omega

#print axioms two_rigidity
#print axioms three_rigidity
#print axioms degree_one

end ArkLib.ProximityGap.Frontier.MarginOneAccounting
