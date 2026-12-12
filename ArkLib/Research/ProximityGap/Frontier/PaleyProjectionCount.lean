/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.LinearAlgebra.Lagrange

/-!
# Reciprocal charts and projection counts

The pole test extends the numerator argument of ReciprocalTupleEnergy
to arbitrary nonzero coefficient vectors and arbitrary prescribed levels.
The double count allows a different projectivity in each direction.
-/

namespace ProximityGap.PaleyProjectionCount

open Polynomial Finset Lagrange

variable {F I : Type*} [Field F] [DecidableEq I]

/-- If a tuple satisfies a nontrivial affine relation after an inversion,
the pole is one of at most as many candidates as there are sites.
The level may be nonzero because the rows can have prescribed offsets. -/
theorem poles (W : Finset I) (x : I ↪ F) (c : I → F) (b : F) (Z : Finset F)
    (hc : ∃ i ∈ W, c i ≠ 0)
    (free : ∀ t ∈ Z, ∀ i ∈ W, t ≠ x i)
    (level : ∀ t ∈ Z, ∑ i ∈ W, c i * (t-x i)⁻¹ = b) :
    Z.card ≤ W.card := by
  classical
  let P : F[X] := (∑ i ∈ W, C (c i)*nodal (W.erase i) x) - C b*nodal W x
  obtain ⟨i, hi, hci⟩ := hc
  have hp : P ≠ 0 := by
    have he : P.eval (x i) = c i*(nodal (W.erase i) x).eval (x i) := by
      simp only [P, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_nodal_at_node hi,
        mul_zero, sub_zero]
      rw [sum_eq_single i]
      · intro j _ hji
        rw [eval_nodal_at_node (mem_erase.mpr ⟨Ne.symm hji, hi⟩), mul_zero]
      · exact fun h => (h hi).elim
    intro h
    rw [h, eval_zero] at he
    apply (mul_ne_zero hci _) he.symm
    exact eval_nodal_not_at_node fun j hj eq => (mem_erase.mp hj).1 (x.injective eq).symm
  apply (card_le_degree_of_subset_roots (p := P) ?_).trans
  · apply (natDegree_sub_le ..).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro j _
      apply (natDegree_C_mul_le ..).trans
      rw [natDegree_nodal]
      exact card_le_card (erase_subset j W)
    · apply (natDegree_C_mul_le ..).trans
      rw [natDegree_nodal]
  · intro t ht
    have ht' : t ∈ Z := ht
    apply (mem_roots hp).mpr
    change P.eval t = 0
    simp only [P, eval_sub, eval_finsetSum, eval_mul, eval_C, sub_eq_zero]
    rw [← level t ht', sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [nodal_eq_mul_nodal_erase hj, eval_mul, eval_sub, eval_X, eval_C,
      mul_assoc, ← mul_assoc (t - x j)⁻¹, inv_mul_cancel₀ (sub_ne_zero.mpr (free t ht' j hj)),
      one_mul]

/-- A lower bound on witnesses per direction and an upper bound on
directions per witness give a bound on the number of directions. -/
theorem incidence {V T : Type*} (directions : Finset V) (tuples : Finset T)
    (R : V → T → Prop) [∀ v a, Decidable (R v a)] (L U : ℕ)
    (hl : ∀ v ∈ directions, L ≤ (tuples.filter (R v)).card)
    (hu : ∀ a ∈ tuples, (directions.filter fun v => R v a).card ≤ U) :
    directions.card * L ≤ tuples.card * U := by
  calc
    _ = ∑ _v ∈ directions, L := by simp
    _ ≤ ∑ v ∈ directions, ∑ a ∈ tuples, if R v a then 1 else 0 := by
      refine sum_le_sum fun v hv => ?_
      simpa using hl v hv
    _ = ∑ a ∈ tuples, ∑ v ∈ directions, if R v a then 1 else 0 := sum_comm
    _ ≤ ∑ _a ∈ tuples, U := by
      refine sum_le_sum fun a ha => ?_
      simpa using hu a ha
    _ = _ := by simp

#print axioms poles
#print axioms incidence

end ProximityGap.PaleyProjectionCount
