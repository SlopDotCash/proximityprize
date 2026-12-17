/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sixteen crossings in the low-degree branch

For 22 six-marked blocks on 16 sites, assume intersections of size at most three
and at most four triple-intersection neighbors per block. The census below supplies
the resulting statistics. The proof counts over the disjointness graph and uses
integrality of the residuals of the site-pair populations. This improves the
fifteen-crossing argument by one. The census identities themselves and the
geometric exclusion of such configurations are separate obligations.
-/

namespace ProximityGap.FifteenCrossings

open Finset

/-- Absolute value of 14 times the residual at a site pair of population `d`,
where `r` and `s` are the two individual site populations. -/
def residual (r s d : ℕ) : ℕ := (14 * d + 44 - 5 * (r + s)) + (5 * (r + s) - (14 * d + 44))

private theorem sq_lower {m n : ℕ} (h : m ≤ n) : m * m ≤ n * n :=
  Nat.mul_le_mul h h

/-- Even an optimally rounded pair population incurs a cost on pairs of sites
of populations eight and nine. -/
theorem residual_cost (r s d : ℕ) :
    (if r = 8 ∧ s = 8 then 36 else 0) + (if r = 9 ∧ s = 9 then 16 else 0) +
      (if r + s = 17 then 1 else 0) ≤ residual r s d * residual r s d := by
  by_cases h : r = 8 ∧ s = 8
  · rw [ite_eq_left h, ite_eq_right (show ¬(r = 9 ∧ s = 9) by omega),
      ite_eq_right (show r + s ≠ 17 by omega)]
    exact sq_lower (m := 6) (by unfold residual; omega)
  rw [ite_eq_right h]
  by_cases g : r = 9 ∧ s = 9
  · rw [ite_eq_left g, ite_eq_right (show r + s ≠ 17 by omega)]
    exact sq_lower (m := 4) (by unfold residual; omega)
  rw [ite_eq_right g]
  split
  · exact sq_lower (m := 1) (by unfold residual; omega)
  · exact Nat.zero_le _

private theorem residual_min {a b : ℕ} (h : 7 ≤ a + b) :
    206 ≤ 18 * (a * (a - 1)) + 8 * (b * (b - 1)) + a * b := by
  by_cases ha : a ≥ 4
  · have := Nat.mul_le_mul ha (show 3 ≤ a - 1 by omega)
    omega
  by_cases hb : b ≥ 6
  · have := Nat.mul_le_mul hb (show 5 ≤ b - 1 by omega)
    omega
  rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
  · have := Nat.mul_le_mul (show 5 ≤ b by omega) (show 4 ≤ b - 1 by omega)
    omega
  · have := Nat.mul_le_mul (show 4 ≤ b by omega) (show 3 ≤ b - 1 by omega)
    omega

/-- In the case of at most fifteen crossings per disjoint pair, a disjointness
degree of two needs eight excess units. A matching needs four. Both cases leave
too little residual mass for the integral site populations. -/
theorem census_contradiction {e o s W a b : ℕ}
    (he : e ≤ 44) (hw : W + s + o + 69 ≤ 2 * e)
    (hpop : 34 + s + 2 * o ≤ a + b + e)
    (hres : 18 * (a * (a - 1)) + 8 * (b * (b - 1)) + a * b + 28 * 396 ≤
      28 * (3 * e + 11 * s + 36 * o))
    (cases : (4 ≤ W ∧ 5 * o ≤ 2 * s) ∨ (8 ≤ W ∧ 3 * o ≤ 4 * s)) : False := by
  have h : 7 ≤ a + b := by omega
  have := residual_min h
  omega

variable {V E P : Type*} [DecidableEq V] [DecidableEq P]

/-- Edges at a given block in the disjointness graph. -/
def star (edges : Finset E) (ends : E → Finset V) (v : V) :=
  edges.filter fun e => v ∈ ends e

/-- Each exterior consumes at least four excess units. At a fixed block, the
exteriors intersect in at most one site, so their internal pair sets are disjoint. -/
theorem pack (T : Finset E) (pairs : Finset P) (inside : E → Finset P)
    (cost : P → ℕ) (sub : ∀ e ∈ T, inside e ⊆ pairs)
    (disj : Set.PairwiseDisjoint (↑T) inside)
    (large : ∀ e ∈ T, 4 ≤ ∑ p ∈ inside e, cost p) :
    4 * T.card ≤ ∑ p ∈ pairs, cost p := by
  calc
    _ = ∑ _e ∈ T, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ T, ∑ p ∈ inside e, cost p := sum_le_sum large
    _ = ∑ p ∈ T.biUnion inside, cost p := (sum_biUnion disj).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨e, he, hp⟩ := mem_biUnion.mp hp
      exact sub e he hp

/-- A noncrossing meets at least one anchor in zero or one site. In the sum
over disjoint anchors, each block's one-site count is used at most `d` times. -/
theorem count_endpoints (blocks : Finset V) (edges : Finset E) (ends : E → Finset V)
    (single : V → ℕ) (d : ℕ) (sub : ∀ e ∈ edges, ends e ⊆ blocks)
    (two : ∀ e ∈ edges, (ends e).card = 2)
    (bound : ∀ v ∈ blocks, (star edges ends v).card ≤ d)
    (localCount : ∀ e ∈ edges, 7 ≤ ∑ v ∈ ends e, (single v + (star edges ends v).card)) :
    (7 - 2 * d) * edges.card ≤ d * ∑ v ∈ blocks, single v := by
  have edge : ∀ e ∈ edges, 7 - 2 * d ≤ ∑ v ∈ ends e, single v := by
    intro e he
    have h := localCount e he
    rw [sum_add_distrib] at h
    have h' : ∑ v ∈ ends e, (star edges ends v).card ≤ ∑ _v ∈ ends e, d :=
      sum_le_sum fun v hv => bound v (sub e he hv)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, two e he] at h'
    omega
  calc
    _ = ∑ _e ∈ edges, (7 - 2 * d) := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ edges, ∑ v ∈ ends e, single v := sum_le_sum edge
    _ = ∑ e ∈ edges, ∑ v ∈ blocks, if v ∈ ends e then single v else 0 := by
      refine sum_congr rfl fun e he => ?_
      rw [← sum_filter]
      have hf : (blocks.filter fun v => v ∈ ends e) = ends e := by
        ext v
        exact mem_filter.trans ⟨And.right, fun hv => ⟨sub e he hv, hv⟩⟩
      rw [hf]
    _ ≤ _ := by
      rw [sum_comm, Finset.mul_sum]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ (bound v hv)

/-- Supplied census. Vertices are blocks, edges are unordered disjoint block
pairs, and `pairs` indexes site pairs. The values `e` and `s` count block pairs
meeting in three and one sites respectively. The values `a` and `b` count sites
of populations eight and nine. For a site pair `p`, the endpoint populations
are `r p` and `t p`, and `d p` is the number of blocks containing the pair.

Write `o` for the number of edges and `h = e - s - 2o` in integer arithmetic.
Summing `(r - 8)(r - 9)` over the 16 sites gives `2h - 36`. Every site counted
by neither `a` nor `b` contributes at least two. This gives the population bound.
For the residual identity, expand the squares using the population sums 132
and 330, sums of squares `1056 + 2h` and `792 + 4e - 2s - 2o`, and the fact
that the pair counts incident to each site sum to five times its population.
The excess bound uses `(d - 3)₊ ≤ (d - 2)(d - 3)/2` for integer populations.

For each disjoint edge the histogram records the
numbers of blocks with zero, one and two exterior marks, together with bounds
from the eight available triple intersections and the six exterior site pairs.
-/
structure Census (blocks : Finset V) (edges : Finset E) (pairs : Finset P)
    (ends : E → Finset V) (inside : E → Finset P) (single : V → ℕ)
    (r t d : P → ℕ) (F : E → ℕ) (e s a b : ℕ) : Prop where
  triple : e ≤ 44
  ones : ∑ v ∈ blocks, single v = 2 * s
  sub : ∀ q ∈ edges, ends q ⊆ blocks
  two : ∀ q ∈ edges, (ends q).card = 2
  inner : ∀ q ∈ edges, inside q ⊆ pairs
  separated : ∀ v ∈ blocks, Set.PairwiseDisjoint (↑(star edges ends v)) inside
  excess : (∑ p ∈ pairs, (d p - 3)) + s + edges.card + 69 ≤ 2 * e
  population : 34 + s + 2 * edges.card ≤ a + b + e
  eights : 2 * (pairs.filter fun p => r p = 8 ∧ t p = 8).card = a * (a - 1)
  nines : 2 * (pairs.filter fun p => r p = 9 ∧ t p = 9).card = b * (b - 1)
  mixed : a * b ≤ (pairs.filter fun p => r p + t p = 17).card
  squares : (∑ p ∈ pairs, residual (r p) (t p) (d p) * residual (r p) (t p) (d p)) +
    28 * 396 = 28 * (3 * e + 11 * s + 36 * edges.card)
  histogram : ∀ q ∈ edges, ∃ n₀ n₁ n₂ : ℕ,
    F q = n₀ + n₁ + n₂ ∧ 2 * n₀ + n₁ ≤ 8 ∧
    3 * (20 - F q) + n₂ ≤ ∑ p ∈ inside q, d p
  six : ∀ q ∈ edges, (inside q).card = 6
  missed : ∀ q ∈ edges, 22 ≤ F q + ∑ v ∈ ends q, (single v + (star edges ends v).card)

/-- Some disjoint pair of anchors is crossed by at least sixteen other blocks,
conditional on the displayed incidence statistics. -/
theorem sixteen_crossings {blocks : Finset V} {edges : Finset E} {pairs : Finset P}
    {ends : E → Finset V} {inside : E → Finset P} {single : V → ℕ}
    {r t d : P → ℕ} {F : E → ℕ} {e s a b : ℕ}
    (C : Census blocks edges pairs ends inside single r t d F e s a b) :
    ∃ q ∈ edges, 16 ≤ F q := by
  have hr : 18 * (a * (a - 1)) + 8 * (b * (b - 1)) + a * b + 28 * 396 ≤
      28 * (3 * e + 11 * s + 36 * edges.card) := by
    have h := sum_le_sum (s := pairs) fun p _ => residual_cost (r p) (t p) (d p)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at h
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at h
    rw [← C.squares, ← C.eights, ← C.nines]
    have hm := C.mixed
    omega
  by_contra h
  have few : ∀ q ∈ edges, F q ≤ 15 := by
    intro q hq
    exact Nat.le_of_not_gt fun hgt => h ⟨q, hq, hgt⟩
  have large : ∀ q ∈ edges, 4 ≤ ∑ p ∈ inside q, (d p - 3) := by
    intro q hq
    obtain ⟨x, y, z, hf, hxy, hz⟩ := C.histogram q hq
    have upper : ∑ p ∈ inside q, d p ≤ ∑ p ∈ inside q, ((d p - 3) + 3) :=
      sum_le_sum fun p _ => by omega
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, C.six q hq] at upper
    have := few q hq
    omega
  let W := ∑ p ∈ pairs, (d p - 3)
  have hw : W + s + edges.card + 69 ≤ 2 * e := C.excess
  have he := C.triple
  have hd : ∀ v ∈ blocks, 4 * (star edges ends v).card ≤ W := by
    intro v hv
    exact pack _ pairs inside (fun p => d p - 3)
      (fun q hq => C.inner q (mem_filter.mp hq).1) (C.separated v hv)
      (fun q hq => large q (mem_filter.mp hq).1)
  have count : ∀ k : ℕ, W < 4 * (k + 1) → (7 - 2 * k) * edges.card ≤ k * (2 * s) := by
    intro k hk
    rw [← C.ones]
    refine count_endpoints blocks edges ends single k C.sub C.two ?_ ?_
    · intro v hv
      have := hd v hv
      omega
    · intro q hq
      have := few q hq
      have := C.missed q hq
      omega
  apply census_contradiction he hw C.population hr
  by_cases h8 : 8 ≤ W
  · have := count 2 (by omega)
    right
    constructor
    · exact h8
    · omega
  · have := count 1 (by omega)
    left
    constructor
    · by_contra h4
      have := count 0 (by omega)
      omega
    · omega

#print axioms residual_cost
#print axioms census_contradiction
#print axioms pack
#print axioms count_endpoints
#print axioms sixteen_crossings

end ProximityGap.FifteenCrossings
