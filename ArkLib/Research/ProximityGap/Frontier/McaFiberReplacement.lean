/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Linarith

/-! # Preserving genuineness when adding new quotient channels

Each projection onto a fresh block is known on all but one nominal
value. Interpolation after applying an extra-site functional makes
every projected contribution vanish at that extra site.
-/

set_option autoImplicit false
namespace ProximityGap.McaFiberReplacement
open Finset Polynomial
variable {F V X Y J : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Prescribe all the coefficients needed at target sites while
keeping the multiplier zero on a disjoint set of protected sites. -/
theorem multiplier (T S : Finset F) (dis : Disjoint S T) (d : ℕ)
    (size : S.card + T.card = d) (v : F → F) :
    ∃ p : F[X], p.degree < d ∧ (∀ x ∈ T, p.eval x = v x) ∧ (∀ x ∈ S, p.eval x = 0) := by
  classical
  let f (x : F) := if x ∈ S then (0 : F) else v x
  have inj : Set.InjOn (id : F → F) ↑(S ∪ T) := Set.injOn_id _
  refine ⟨Lagrange.interpolate (S ∪ T) id f, ?_, ?_, ?_⟩
  · simpa only [card_union_of_disjoint dis, size] using Lagrange.degree_interpolate_lt f inj
  · intro x hx
    have hn : x ∉ S := fun h => Finset.disjoint_left.mp dis h hx
    simpa only [f, id_eq, ite_eq_right hn] using
      Lagrange.eval_interpolate_at_node f inj (mem_union_right S hx)
  · intro x hx
    simpa only [f, id_eq, ite_eq_left hx] using
      Lagrange.eval_interpolate_at_node f inj (mem_union_left T hx)

/-- A row of the new word fits on the retained sites, including the
old extras. Removing fresh coordinates recovers a fit to the old row.
Here R and S are the old and retained mask kernels inside each fiber. -/
theorem removeFresh [Fintype J] (I : Finset Y) (ell : ℕ) (large : ell + 1 ≤ I.card)
    (source : J → Y) (π : J → V →ₗ[F] V) (test : X → V →ₗ[F] F) (fiber : X → Y)
    (R S : Y → Submodule F V) (u v : Y → V) (code : (Y → V) → Prop)
    (drop : ∀ p, code p → code (fun y => p y - ∑ j, π j (p y)))
    (project : ∀ y ∈ I, ∀ p : V, v y - p ∈ S y →
      u y - (p - ∑ j, π j p) ∈ R y)
    (away : ∀ j y, y ∈ I → y ≠ source j → ∀ p : V, v y - p ∈ S y → π j p = π j (v y))
    (invisible : ∀ x j y, test x (π j (v y)) = 0)
    (agree : ∀ x, test x (v (fiber x)) = test x (u (fiber x)))
    (interp : ∀ p, code p → ∀ L : V →ₗ[F] F, ∀ A : Finset Y, ell ≤ A.card →
      (∀ y ∈ A, L (p y) = 0) → ∀ y, L (p y) = 0)
    (fit : ∃ p, code p ∧ (∀ y ∈ I, v y - p y ∈ S y) ∧
      ∀ x, test x (p (fiber x)) = test x (v (fiber x))) :
    ∃ q, code q ∧ (∀ y ∈ I, u y - q y ∈ R y) ∧
      ∀ x, test x (q (fiber x)) = test x (u (fiber x)) := by
  classical
  obtain ⟨p, hp, nominal, extra⟩ := fit
  refine ⟨_, drop p hp, fun y hy => project y hy _ (nominal y hy), ?_⟩
  intro x
  have zero (j : J) (y : Y) : test x (π j (p y)) = 0 := by
    apply interp p hp ((test x).comp (π j)) (I.erase (source j)) _ _ y
    · by_cases hy : source j ∈ I
      · rw [Finset.card_erase_of_mem hy]
        omega
      · rw [Finset.erase_eq_of_notMem hy]
        omega
    · intro z hz
      obtain ⟨ne, hz'⟩ := mem_erase.mp hz
      rw [LinearMap.comp_apply, away j z hz' ne _ (nominal z hz'), invisible]
  rw [map_sub, map_sum, Finset.sum_eq_zero (fun j _ => zero j (fiber x)), sub_zero,
    extra, agree]

/-- The price of preserving the population at a maximum. -/
theorem comparison [Fintype X] [Fintype J] (old new gain : X → ℕ)
    (lost : X → J → ℕ) (cost : J → ℕ)
    (change : ∀ i, old i + gain i ≤ new i + ∑ j, lost i j)
    (sumCost : ∀ j, ∑ i, lost i j ≤ cost j)
    (maximal : ∑ i, new i ≤ ∑ i, old i) :
    ∑ i, gain i ≤ ∑ j, cost j := by
  have cmp := Finset.sum_le_sum (s := Finset.univ) (fun i _ => change i)
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := lost)] at cmp
  have costle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => sumCost j)
  omega

/-- Simultaneous size conditions and minimum remaining score. -/
theorem capacity (h b : ℕ) (small : b ≤ 2450) (defect : h ≤ 1 + 49 * b) :
    h + b + (80000 + b) ≤ 4194304 ∧
    h + 49 * (80000 + b) ≤ 4194304 ∧
    132 * 4194304 + 34203 + h + 49 * (80000 + b) ≤ 133 * 4194304 := by
  omega

/-- Lower bound on a single basis cost for equal nominal mask sizes. -/
theorem equalSize (L N C m : ℕ)
    (pop : 11626764440437983931573923101766351606 ≤ L)
    (sparse : 256 * N ≤ 133 * L)
    (charge : 80000 * (L - N) ≤ 82450 * C) (basis : C ≤ 49 * m) :
    46619 * L < 100000 * C ∧ 951 * L < 100000 * m ∧
    110000000000000000000000000000000000 < m := by
  omega

/-- The weaker count uses only the population estimate and the cap
on scores above the Johnson threshold. -/
theorem varying (L N C m : ℕ)
    (pop : 11626764440437983931573923101766351606 ≤ L)
    (sparse : 1073741824 * N ≤ (759260000 + 120051) * L +
      684 * 1073741824 ^ 2 * 10 ^ 18)
    (charge : 80000 * (L - N) ≤ 82450 * C) (basis : C ≤ 49 * m) :
    28407 * L < 100000 * C ∧ 579 * L < 100000 * m := by
  omega

end ProximityGap.McaFiberReplacement

#print axioms ProximityGap.McaFiberReplacement.multiplier
#print axioms ProximityGap.McaFiberReplacement.removeFresh
#print axioms ProximityGap.McaFiberReplacement.comparison
#print axioms ProximityGap.McaFiberReplacement.capacity
#print axioms ProximityGap.McaFiberReplacement.equalSize
#print axioms ProximityGap.McaFiberReplacement.varying
