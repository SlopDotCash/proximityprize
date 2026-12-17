/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Reciprocal grids at the query

These lemmas handle reordering of chords, distinct scales at a mark,
combining buckets of equal slope, and passing from one projection
to coordinatewise constraints. The incidence tables and number field
argument are separate.
-/

set_option autoImplicit false
namespace ProximityGap.ListPaletteStars
open Finset

section Ratios
variable {K : Type*} [Field K]

/-- The three opposite pairings of four labels are linearly related. -/
theorem pairings (a b c d : K) :
    (a-b)*(c-d) - (a-c)*(b-d) + (a-d)*(b-c) = 0 := by ring

/-- Given corresponding pairing triples, the first equality of ratios
implies both others. This permits leaving out the antipodal matching. -/
theorem omit_pairing (A B C D E F : K) (l : A - B + C = 0) (r : D - E + F = 0)
    (same : A * E = B * D) : A*F = C*D ∧ B*F = C*E := by
  constructor
  · linear_combination A*r - D*l + same
  · linear_combination B*r - E*l + same

/-- Centers of adjacent stars use different scales. -/
theorem scales {a b x y s : K} (ha : a ≠ b) (hs : s ≠ 0) (hx : b ≠ x) (hy : b ≠ y)
    (eq : s * ((a - x) / (b - x)) = s * ((a - y) / (b - y))) : x = y := by
  have h := mul_left_cancel₀ hs eq
  field_simp at h
  have h' : (a-b)*(x-y) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr ha))

/-- Project all changes of a single mark at once. -/
theorem project {ι : Type*} (u v : ι → K) {i : ι} (a b : K)
    (eq : ∀ j, u j * b = v j * a) (ne : u i ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    v i = (u i/a)*b ∧ v i ≠ 0 := by
  constructor
  · field_simp
    simpa [mul_comm] using (eq i).symm
  · intro h
    exact mul_ne_zero ne hb ((eq i).trans (by rw [h, zero_mul]))

end Ratios

/-- Combining buckets cannot lower the number of edges beyond a
fixed charge per used slope. -/
theorem merge (a b t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    max 0 (a-t) + max 0 (b-t) ≤ max 0 (a+b-t) := by
  omega

/-- Pairs involving at least one prediction outside the copy pay
for the excess over the larger of one and the in-copy degree. -/
theorem mixed (d j : ℤ) (hj : 0 ≤ j) (le : j ≤ d) :
    2*(d-max 1 j) ≤ d*(d-1)-j*(j-1) := by
  by_cases h : j ≤ 1
  · rw [max_eq_left h]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;>
      rcases le_or_gt d 1 with hd|hd <;> nlinarith
  · rw [max_eq_right (by omega : 1 ≤ j)]
    nlinarith [mul_nonneg (show 0 ≤ d-j by omega) (show 0 ≤ d+j-3 by omega)]

/-- If both projections agree with the word in 143 places, they
have enough common sites for interpolation in dimension 32. -/
theorem overlap {ι : Type*} [DecidableEq ι] (s t u : Finset ι)
    (hs : s ⊆ u) (ht : t ⊆ u) (hu : u.card = 254)
    (ha : 143 ≤ s.card) (hb : 143 ≤ t.card) : 32 ≤ (s ∩ t).card := by
  have := card_le_card (union_subset hs ht)
  have h := card_union_add_card_inter s t
  omega

/-- Control all but a few marks by one coordinate, paying for each
of the others at the worst individual cost. -/
theorem one_coordinate {ι : Type*} (s : Finset ι) (cost ref left : ι → ℤ)
    (n : s.card = 221)
    (bound : ∀ i ∈ s, cost i ≤ 42 + max 0 (ref i - 42) + 52 * left i)
    (profile : ∑ i ∈ s, max 0 (ref i - 42) ≤ 220)
    (exceptions : ∑ i ∈ s, left i ≤ 36) :
    ∑ i ∈ s, cost i ≤ 11374 := by
  have h := sum_le_sum bound
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, n, ← mul_sum] at h
  apply h.trans
  have hleft := mul_le_mul_of_nonneg_left exceptions (by decide : (0 : ℤ) ≤ 52)
  exact (add_le_add (add_le_add (le_refl _) profile) hleft).trans (by norm_num)

/-- The end of the scalar count, with an arbitrary number of copies
as long as there are few mixed incidences. -/
theorem mixed_cost (E G : ℤ) (bound : 2 * E ≤ 2 * 9290 + G) (small : G ≤ 6000) :
    E ≤ 12290 := by omega

/-- Combine the core inequality, the intermediate-support population,
and the one possible message with high agreement in every coordinate. -/
theorem width (M A : ℤ)
    (main : (2112 * 11 - 11374) * M ≤ 2 * 11 * (11 + 1) * 6395484834582200740856945226579827032800)
    (mid : 100000 * A ≤ 645 * 154095187621958656428822154526901524485) :
    1000*(M+A+1) < 931*(154095187621958656428822154526901524485 : ℤ) := by omega

#print axioms pairings
#print axioms omit_pairing
#print axioms scales
#print axioms project
#print axioms merge
#print axioms mixed
#print axioms overlap
#print axioms one_coordinate
#print axioms mixed_cost
#print axioms width

end ProximityGap.ListPaletteStars
