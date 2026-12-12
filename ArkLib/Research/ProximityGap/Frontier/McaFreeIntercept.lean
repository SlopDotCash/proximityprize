/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Selecting an intercept and bounding concentration on fibers

Rule out one list of polynomial coincidences entirely and sparsify a
second list simultaneously. A separate deletion average converts a
bound on the template discrepancies on 129 fibers into a bound on the
number of hits outside an arbitrary set of 133 fibers.
-/

set_option autoImplicit false
namespace ProximityGap.McaFreeIntercept
open Finset Polynomial

variable {F I J : Type*} [Field F] [DecidableEq F]

/-- Each nonzero cubic forbids at most three choices, even when restricted
to a set of parameters surviving earlier exclusions. -/
theorem count (S : Finset F) (p : F[X]) (hn : p ≠ 0) (hd : p.natDegree ≤ 3) :
    (S.filter fun x => p.eval x = 0).card ≤ 3 := by
  refine le_trans ?_ hd
  exact card_le_degree_of_subset_roots
    (fun x hx => (mem_roots hn).mpr (mem_filter.mp hx).2)

/-- In the application the first family tests pairs of constraints.
The second compares a constraint to a prescribed label on an extra line.
Identical equations must be dealt with separately. -/
theorem select [Fintype F] (S : Finset F) (A : Finset I) (B : Finset J)
    (p : I → F[X]) (q : J → F[X]) (b : ℕ)
    (hp : ∀ i ∈ A, p i ≠ 0 ∧ (p i).natDegree ≤ 3)
    (hq : ∀ j ∈ B, q j ≠ 0 ∧ (q j).natDegree ≤ 3)
    (room : B.card * 3 < (Fintype.card F - (S.card + A.card * 3)) * b) :
    ∃ x : F, x ∉ S ∧ (∀ i ∈ A, (p i).eval x ≠ 0) ∧
      (B.filter fun j => (q j).eval x = 0).card < b := by
  classical
  let bad (i : I) := univ.filter fun x : F => (p i).eval x = 0
  let V := S ∪ A.biUnion bad
  have hv : V.card ≤ S.card + A.card * 3 := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    exact card_biUnion_le_card_mul _ _ _ fun i hi =>
      count univ (p i) (hp i hi).1 (hp i hi).2
  let T := univ \ V
  have ht : T.card = Fintype.card F - V.card := by
    rw [show T = univ \ V from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
  have bound : ∑ x ∈ T, (B.filter fun j => (q j).eval x = 0).card ≤ B.card * 3 := by
    calc
      _ = ∑ x ∈ T, ∑ j ∈ B, if (q j).eval x = 0 then 1 else 0 := by
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ j ∈ B, (T.filter fun x => (q j).eval x = 0).card := by
        rw [sum_comm]
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _j ∈ B, 3 := sum_le_sum fun j hj => count T (q j) (hq j hj).1 (hq j hj).2
      _ = _ := by simp
  by_contra hn
  have low : T.card * b ≤ B.card * 3 := by
    refine le_trans ?_ bound
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have h := (mem_sdiff.mp hx).2
    apply le_of_not_gt
    intro hsmall
    apply hn
    refine ⟨x, fun hs => h (mem_union_left _ hs), ?_, hsmall⟩
    intro i hi he
    exact h (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, he⟩⟩))
  rw [ht] at low
  exact (not_le_of_gt room) ((Nat.mul_le_mul_right b (Nat.sub_le_sub_left hv _)).trans low)

/-- Raise the number of fibers by one by summing the erasure bounds. -/
theorem raise (S : Finset I) (d : I → ℕ) {r a b : ℕ}
    (arith : ∀ u : ℕ, u + (r+1)*a ≤ (r+1)*u → b ≤ u)
    (prev : ∀ T ⊆ S, T.card = r → a ≤ ∑ x ∈ T, d x) :
    ∀ T ⊆ S, T.card = r + 1 → b ≤ ∑ x ∈ T, d x := by
  classical
  intro T hT hc
  apply arith
  have h : ∑ x ∈ T, (d x + a) ≤ ∑ _x ∈ T, ∑ y ∈ T, d y := by
    apply sum_le_sum
    intro x hx
    have hprev := prev (T.erase x) ((erase_subset _ _).trans hT)
      (by rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel])
    exact (Nat.add_le_add_left hprev (d x)).trans_eq (add_sum_erase T d hx)
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, hc] using h

/-- A single repair at one coordinate can cost one template miss. -/
theorem dispersion (S : Finset I) (d : I → ℕ) (outside : ℕ) (hs : S.card = 133)
    (localBound : ∀ T ⊆ S, T.card = 129 → 4194301 ≤ ∑ x ∈ T, d x)
    (hits : (∑ x ∈ S, d x) + 132 * 4194304 + 1 ≤ 133 * 4194304 + 1 + outside) :
    130053 ≤ outside := by
  have h1 := raise S d (b := 4226815) (by intro u; omega) localBound
  have h2 := raise S d (b := 4259329) (by intro u; omega) h1
  have h3 := raise S d (b := 4291843) (by intro u; omega) h2
  have h4 := raise S d (b := 4324357) (by intro u; omega) h3 S (Subset.refl S) hs
  omega

#print axioms count
#print axioms select
#print axioms raise
#print axioms dispersion
end ProximityGap.McaFreeIntercept
