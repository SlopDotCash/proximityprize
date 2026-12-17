/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Reconstruction from pairs of overlapping cubic tests

The labels being reconstructed are elements of the grid. A directed
edge carries an injective projective parametrization. At a vertex the
parametrizations evaluated at neighboring labels all give the same
parent syndrome. Knowing one labeled edge determines all the labels
in a connected component.
-/

set_option autoImplicit false
namespace ProximityGap.ListWindowGraph

open Finset

variable {V A P : Type*}

/-- Equality of the parent syndromes at the central vertex of a walk. -/
def Compatible (G : V → V → Prop) (U : V → V → A → P) (f : V → A) : Prop :=
  ∀ x y z, G x y → G y z → U y x (f x) = U y z (f z)

/-- The two endpoints of a single edge suffice, even for bipartite graphs. -/
theorem propagate (G : V → V → Prop) (U : V → V → A → P)
    (hinj : ∀ x y, G x y → Function.Injective (U x y))
    (f g : V → A) (hf : Compatible G U f) (hg : Compatible G U g)
    (x y : V) (edge : G x y) (ex : f x = g x) (ey : f y = g y)
    (z : V) (path : Relation.ReflTransGen G y z) : f z = g z := by
  have aux : ∀ w, Relation.ReflTransGen G y w →
      f w = g w ∧ ∃ v, G v w ∧ f v = g v := by
    intro w walk
    induction walk with
    | refl => exact ⟨ey, x, edge, ex⟩
    | @tail b c _ bc ih =>
      obtain ⟨eb, a, ab, ea⟩ := ih
      refine ⟨hinj b c bc ?_, b, bc, eb⟩
      rw [← hf a b c ab bc, ← hg a b c ab bc, ea]
  exact (aux z path).1

/-- This applies to any finite collection of placements satisfying the
same tests. The walks and the incidence equations are fixed in advance. -/
theorem placements (G : V → V → Prop) (U : V → V → A → P)
    (hinj : ∀ x y, G x y → Function.Injective (U x y))
    (x y : V) (edge : G x y) (connected : ∀ z, Relation.ReflTransGen G y z)
    (F : Finset (V → A)) (sat : ∀ f ∈ F, Compatible G U f)
    (X Y : Finset A) (bound : ∀ f ∈ F, f x ∈ X ∧ f y ∈ Y) :
    F.card ≤ X.card * Y.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun f => (f x, f y)) ?_ ?_
  · intro f hf
    exact mem_product.mpr (bound f hf)
  · intro f hf g hg e
    have same : (f x, f y) = (g x, g y) := e
    have h := Prod.mk.inj same
    funext z
    exact propagate G U hinj f g (sat f hf) (sat g hg) x y edge h.1 h.2 z (connected z)

section Projection
variable {K : Type*} [Field K]

/-- Pair a quadratic with a functional on 1, X, X². -/
def pair (a b c u v w : K) : K := a * u + b * v + c * w

/-- Restricting the cubic syndrome to a neighboring plane gives one
linear equation in the deleted site. On distinct lines it recovers
the site whenever the two lines meet at a finite parameter. -/
theorem opposite (a b c d u v w x : K)
    (cross : pair (b - x * a) (c - x * b) (d - x * c) u v w = 0)
    (distinct : pair a b c u v w ≠ 0 ∨ pair b c d u v w ≠ 0) :
    pair a b c u v w ≠ 0 ∧ x = pair b c d u v w / pair a b c u v w := by
  have eq : x * pair a b c u v w = pair b c d u v w := by
    unfold pair at cross ⊢
    linear_combination -cross
  have nz : pair a b c u v w ≠ 0 := by
    intro h
    rw [h, mul_zero] at eq
    exact distinct.elim (fun hn => hn h) (fun hn => hn eq.symm)
  exact ⟨nz, (eq_div_iff nz).mpr eq⟩

/-- The quadratic of a binary cubic syndrome is a cross product.
This is homogeneous and includes poles at infinity. -/
theorem quadratic (a b c d : K) :
    pair a b c (b*d-c^2) (b*c-a*d) (a*c-b^2) = 0 ∧
    pair b c d (b*d-c^2) (b*c-a*d) (a*c-b^2) = 0 := by
  unfold pair
  constructor <;> ring

end Projection

/-- The price of a high degree in a product matching can be capped at
two thirds by paying a surcharge for multiplicities of six or more. -/
theorem price (d t : ℝ) (positive : 0 < d) (cap : d ≤ t + 1) :
    (d - 2) / d ≤ 2 / 3 + max 0 (1 / 3 - 2 / (t + 1)) := by
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) positive cap
  rw [sub_div, div_self positive.ne']
  linarith [le_max_right (0:ℝ) (1/3-2/(t+1))]

/-- All-prime counting step. Counts are normalized per 36-set. -/
theorem regular_edges (mass lost pencils edges : ℝ)
    (population : (36696 : ℝ) / 10000 ≤ mass)
    (expense : lost ≤ mass * (3 / 24310 * (110 + 1059 + 214237 / 300) + 764 / 100000))
    (exceptional : pencils ≤ 2025 / 100000)
    (retain : mass - lost - 2 ≤ 22 * (630 / 561) * edges / 24090 + pencils) :
    749 < edges := by
  linarith

/-- Two incidences at a pair with multiplicity l have a saving of at
least l - 3 when the two remaining omissions avoid the three marked
sites. A pair charged only once needs no saving. -/
theorem double_charge (l u : ℝ) (avoidable : l - 3 ≤ u) :
    2 * (l - 2) - u ≤ l - 1 := by
  linarith

/-- When the product is fixed the adjusted cost per directed incidence
is controlled by the same shadow statistic as for 36 sites. -/
theorem fourth_price (l t : ℝ) (positive : 0 < l) (cap : l ≤ t + 1) :
    (l-1) / (2*l) ≤ 5/12 + max 0 (1/3 - 2/(t+1)) / 4 := by
  have h := price l t positive cap
  have eq : (l-1) / (2*l) = 1/4 + (l-2) / l / 4 := by
    field_simp
    ring
  linarith

/-- Average over all 37-sets. Rich counts the population in windows
having at least four rank-three deletions, with the same normalization
as the full mean population. -/
theorem four_deletions (mass avg rich spent repeated : ℝ)
    (lower : 36696 / 10000 ≤ mass) (mean : avg = 37 * mass / 4)
    (expense : spent ≤ 37 * (2025 / 100000 + 3 * mass * (110 + 648 + 214237 / 300) / 24310))
    (dup : repeated ≤ (2415 / 100000) * avg)
    (sparse : 3 * (avg - rich) ≤ 74 + spent + repeated) :
    (156/10000)*avg < rich := by
  linarith

/-- The transformed pair of cubic rows has the required fixed points. -/
theorem fixed_quadratic {K : Type*} [Field K] (e f g h a b c d : K)
    (shared₁ : c * e + d * f = a * f + b * g) (shared₂ : c * f + d * g = a * g + b * h) :
    pair e f g c (d-a) (-b) = 0 ∧ pair f g h c (d-a) (-b) = 0 := by
  unfold pair
  constructor
  · linear_combination shared₁
  · linear_combination shared₂

theorem restricted_det {K : Type*} [Field K] (a b c d x : K) :
    (b-x*a)*(d-x*c) - (c-x*b)^2 =
      b*d-c^2+(b*c-a*d)*x+(a*c-b^2)*x^2 := by ring

#print axioms double_charge
#print axioms fourth_price
#print axioms four_deletions
#print axioms fixed_quadratic
#print axioms restricted_det
#print axioms propagate
#print axioms placements
#print axioms opposite
#print axioms quadratic
#print axioms price
#print axioms regular_edges

end ProximityGap.ListWindowGraph
