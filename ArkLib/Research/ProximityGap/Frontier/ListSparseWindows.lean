/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Sparse errors on a sample of fibres

Projecting away a span of missed-site contributions kills their syndrome.
For the remaining labels a proportionality after projection implies a
relation modulo that span. The accounting lemma bounds the combined
population from a window budget and three incidence counts. The geometric
pencil bound supplying that budget is a separate input.
-/

set_option autoImplicit false
namespace ProximityGap.ListSparseWindows
open Finset

section Quotient

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A locator kills all residuals outside the selected sites.
Inside, their contributions belong to the erased subspace. -/
theorem projected_sum (U : Submodule K V) (s : Finset A) (r : A → V) (c : A → K)
    (h : ∀ i ∈ s, c i = 0 ∨ r i ∈ U) :
    U.mkQ (∑ i ∈ s, c i • r i) = 0 := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  apply Submodule.sum_mem
  intro i hi
  rcases h i hi with hc | hr
  · rw [hc, zero_smul]
    exact U.zero_mem
  exact U.smul_mem _ hr

/-- Coincident directions in a quotient yield an edge in the original
graph whenever all combinations in the erased span are counted. -/
theorem projected_relation (U : Submodule K V) (a b : V) (u v : K)
    (h : u • U.mkQ a = v • U.mkQ b) :
    u • a - v • b ∈ U := by
  rw [← U.ker_mkQ, LinearMap.mem_ker, map_sub, map_smul, map_smul, h, sub_self]

end Quotient

/-- A linear lower bound on wedges, tight at degrees 24 and 25. -/
theorem degree_cost (d : ℕ) : 24 * d ≤ d.choose 2 + 300 := by
  rw [Nat.choose_two_right]
  have e : 48 * d ≤ d * (d-1) + 600 := by
    have t : (48:ℤ) * d ≤ (d:ℤ) * ((d:ℤ) - 1) + 600 := by
      by_cases h : (d:ℤ) ≤ 24
      · nlinarith [mul_nonneg (show 0 ≤ 24-(d:ℤ) by omega) (show 0 ≤ 25-(d:ℤ) by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-24 by omega) (show 0 ≤ (d:ℤ)-25 by omega)]
    cases d with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one]
      push_cast at t
      have a : (48:ℤ) * (↑k+1) ≤ ((k:ℤ)+1)*k + 600 := by linarith
      exact_mod_cast a
  omega

/-- Weights multiplied by 5355, indexed by the induced edge count. -/
def credit (j : ℕ) : ℕ := if j = 0 then 5355 else if j = 3 then 51 else 630

/-- Charging per edge and refunding per wedge is valid for each triple. -/
theorem triple_cost (j : ℕ) (bound : j ≤ 3) :
    5355 + 2957 * j.choose 2 ≤ credit j + 4725 * j := by
  interval_cases j <;> decide

/-- A vertex whose residual can disappear is adjacent to every other
vertex. Its excess degree pays for discarding its incident triples. -/
theorem marked_degree (d : ℕ) (z : Bool) (h : z = true → d = 222) :
    24 * d + 19000 * z.toNat ≤ d.choose 2 + 300 := by
  cases z with
  | false => simpa using degree_cost d
  | true =>
    rw [h rfl, Nat.choose_two_right]
    decide

/-- Triples touching any such vertex have at least two edges. -/
theorem marked_triple (j : ℕ) (z : Bool) (bound : j ≤ 3) (h : z = true → 2 ≤ j) :
    5355 + 2957 * j.choose 2 ≤
      (if z then 0 else credit j) + 4725 * j + 51 * z.toNat := by
  cases z with
  | false => simpa using triple_cost j bound
  | true =>
    have hj := h rfl
    interval_cases j <;> decide

/-- Aggregate over any family of graphs on 223 vertices. Here V indexes
the disjoint union of their vertices, T the disjoint union of triples.
The three incidence identities count ends, edges in triples and wedges. -/
theorem population_bound {V T : Type*} (vertices : Finset V) (triples : Finset T)
    (deg : V → ℕ) (edges : T → ℕ) (size total : ℕ)
    (marked : V → Bool) (drop : T → Bool)
    (high : ∀ i ∈ vertices, marked i = true → deg i = 222)
    (two : ∀ i ∈ triples, drop i = true → 2 ≤ edges i)
    (discard : ∑ i ∈ triples, (drop i).toNat ≤ 24531 * ∑ i ∈ vertices, (marked i).toNat)
    (nv : vertices.card = 223 * size) (nt : triples.card = 1823471 * size)
    (small : ∀ t ∈ triples, edges t ≤ 3)
    (ends : ∑ v ∈ vertices, deg v = 2 * total)
    (pairs : ∑ t ∈ triples, edges t = 221 * total)
    (wedges : ∑ t ∈ triples, (edges t).choose 2 = ∑ v ∈ vertices, (deg v).choose 2)
    (budget : ∑ t ∈ triples, (if drop t then 0 else credit (edges t)) ≤
      5355 * 203841376613121628669095696171762977247005256)
    (sparse : total ≤ 2752 * size) :
    size ≤ 154094699209435107900114994603637113949 := by
  have v := sum_le_sum (s := vertices) (fun i hi => marked_degree (deg i) (marked i) (high i hi))
  have t := sum_le_sum (s := triples)
    (fun i hi => marked_triple (edges i) (drop i) (small i hi) (two i hi))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nv, ends] at v
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nt, pairs, wedges] at t
  omega

/-- The margin is small enough to warrant an integer check. -/
theorem below_budget :
    154094699209435107900114994603637113949 <
      (52435875175126190479447740508185965837690552500527637822603658699938581184513 : ℕ)
      / 2^128 := by decide

#print axioms projected_sum
#print axioms projected_relation
#print axioms degree_cost
#print axioms triple_cost
#print axioms marked_degree
#print axioms marked_triple
#print axioms population_bound
#print axioms below_budget
end ProximityGap.ListSparseWindows
