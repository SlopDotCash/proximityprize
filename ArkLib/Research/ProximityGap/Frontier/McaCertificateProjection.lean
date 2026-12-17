/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-! # Projections from two-variable locator certificates

Keep the locator and the message in separate variables. Interpolation
in the locator variable followed by diagonal evaluation produces a
projection formula for all polynomials one degree shorter.
-/

set_option autoImplicit false
namespace ProximityGap.McaCertificateProjection
open Finset Polynomial Lagrange

variable {F I J : Type} [Field F]

/-- Specialize only the first factor of a sum of pure tensors. -/
noncomputable def slice (T : Finset J) (L f : J → F[X]) (x : F) : F[X] :=
  ∑ j ∈ T, C ((L j).eval x) * f j

/-- Project a word back to a polynomial using the specified columns. -/
noncomputable def project (S : Finset I) (p : I → F[X]) (v : I → F) : F[X] :=
  ∑ i ∈ S, C (v i) * p i

theorem projectDegree (S : Finset I) (p : I → F[X]) (v : I → F) (m : ℕ)
    (bound : ∀ i ∈ S, (p i).natDegree ≤ m) :
    (project S p v).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (bound i hi)

variable [DecidableEq I]

/-- A zero on the diagonal gives a genuine divided polynomial at every node. -/
theorem columns (S : Finset I) (x : I → F) (T : Finset J)
    (L f : J → F[X]) (m : ℕ) (hf : ∀ j ∈ T, (f j).natDegree ≤ m + 1)
    (diag : ∑ j ∈ T, L j * f j = nodal S x) :
    ∃ p : I → F[X], ∀ i ∈ S, (p i).natDegree ≤ m ∧
      (X - C (x i)) * p i = C (nodalWeight S x i) * slice T L f (x i) := by
  classical
  have ex (i : I) : ∃ q : F[X], i ∈ S → q.natDegree ≤ m ∧
      (X - C (x i)) * q = C (nodalWeight S x i) * slice T L f (x i) := by
    by_cases hi : i ∈ S
    · let b := C (nodalWeight S x i) * slice T L f (x i)
      have zero : b.eval (x i) = 0 := by
        have eq := congrArg (eval (x i)) diag
        simp only [eval_finsetSum, eval_mul, eval_nodal_at_node hi] at eq
        simp only [b, slice, eval_mul, eval_finsetSum, eval_C, eq, mul_zero]
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show b.IsRoot (x i) from zero)
      refine ⟨q, fun _ => ⟨?_, hq.symm⟩⟩
      have deg : b.natDegree ≤ m + 1 := by
        refine (natDegree_C_mul_le _ _).trans ?_
        apply natDegree_sum_le_of_forall_le
        intro j hj
        exact (natDegree_C_mul_le _ _).trans (hf j hj)
      by_cases z : q = 0
      · simp [z]
      rw [hq, natDegree_mul (X_sub_C_ne_zero _) z, natDegree_X_sub_C] at deg
      omega
    · exact ⟨0, fun h => (hi h).elim⟩
  choose p hp using ex
  exact ⟨p, hp⟩

/-- The grid vanisher cancels after interpolating each weighted locator.
This is a polynomial identity over the original field, including finite fields. -/
theorem reproduce (S : Finset I) (x : I → F) (inj : Set.InjOn x S) (T : Finset J)
    (L f : J → F[X]) (p : I → F[X])
    (diag : ∑ j ∈ T, L j * f j = nodal S x)
    (col : ∀ i ∈ S, (X - C (x i)) * p i = C (nodalWeight S x i) * slice T L f (x i))
    (h : F[X]) (deg : ∀ j ∈ T, (h * L j).degree < S.card) :
    project S p (fun i => h.eval (x i)) = h := by
  apply mul_right_cancel₀ (nodal_ne_zero (s := S) (v := x))
  calc
    project S p (fun i => h.eval (x i)) * nodal S x =
        ∑ i ∈ S, C (h.eval (x i)) * Lagrange.basis S x i * slice T L f (x i) := by
      rw [project, Finset.sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [basis_eq_prod_sub_inv_mul_nodal_div hi, ← nodal_erase_eq_nodal_div hi]
      calc
        _ = C (h.eval (x i)) * nodal (S.erase i) x * ((X - C (x i)) * p i) := by
          rw [nodal_eq_mul_nodal_erase hi]
          ring
        _ = _ := by rw [col i hi]; ring
    _ = ∑ j ∈ T, (h * L j) * f j := by
      simp only [slice, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j hj => ?_
      conv_rhs => rw [eq_interpolate inj (deg j hj), interpolate_apply, Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_mul, map_mul]
      ring
    _ = h * nodal S x := by rw [← diag, Finset.mul_sum]; simp only [mul_assoc]

/-- Complete projection theorem. A separated polynomial of bidegree
at most (n-m-1,m+1) with the prescribed diagonal gives a retraction
onto polynomials of degree at most m and hence an idempotent on words. -/
theorem projection (S : Finset I) (x : I → F) (inj : Set.InjOn x S)
    (T : Finset J) (L f : J → F[X]) (m : ℕ)
    (hl : ∀ j ∈ T, m + (L j).natDegree < S.card)
    (hf : ∀ j ∈ T, (f j).natDegree ≤ m + 1)
    (diag : ∑ j ∈ T, L j * f j = nodal S x) :
    ∃ p : I → F[X], (∀ i ∈ S, (X - C (x i)) * p i =
        C (nodalWeight S x i) * slice T L f (x i)) ∧
      (∀ v, (project S p v).natDegree ≤ m) ∧
      (∀ h : F[X], h.natDegree ≤ m → project S p (fun i => h.eval (x i)) = h) ∧
      ∀ v, project S p (fun i => (project S p v).eval (x i)) = project S p v := by
  obtain ⟨p, hp⟩ := columns S x T L f m hf diag
  have col := fun i hi => (hp i hi).2
  have bound := fun v => projectDegree S p v m fun i hi => (hp i hi).1
  have rep (h : F[X]) (hh : h.natDegree ≤ m) :
      project S p (fun i => h.eval (x i)) = h := by
    apply reproduce S x inj T L f p diag col
    intro j hj
    have lt : (h * L j).natDegree < S.card :=
      (natDegree_mul_le.trans (Nat.add_le_add_right hh _)).trans_lt (hl j hj)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast lt)
  exact ⟨p, col, bound, rep, fun v => rep _ (bound v)⟩

/-- The converse construction on the diagonal. -/
theorem recoverDiagonal (S : Finset I) (x : I → F) (p : I → F[X])
    (unit : project S p (fun _ => 1) = 1) :
    ∑ i ∈ S, nodal (S.erase i) x * ((X - C (x i)) * p i) = nodal S x := by
  simp only [project, map_one, one_mul] at unit
  calc
    _ = ∑ i ∈ S, nodal S x * p i := by
      apply sum_congr rfl
      intro i hi
      rw [nodal_eq_mul_nodal_erase hi]
      ring
    _ = _ := by rw [← Finset.mul_sum, unit, mul_one]

omit [DecidableEq I] in
/-- Consecutive reproduced monomials give precisely the vanishing
moments used to bound the first degree in the converse. -/
theorem recoverMoment (S : Finset I) (x : I → F) (p : I → F[X]) (j : ℕ)
    (lo : project S p (fun i => x i ^ j) = X ^ j)
    (hi : project S p (fun i => x i ^ (j + 1)) = X ^ (j + 1)) :
    ∑ i ∈ S, C (x i ^ j) * ((X - C (x i)) * p i) = 0 := by
  calc
    _ = X * project S p (fun i => x i ^ j) -
        project S p (fun i => x i ^ (j + 1)) := by
      rw [project, project, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ, map_mul]
      ring
    _ = _ := by rw [lo, hi, pow_succ, mul_comm, sub_self]

/-- Commuting the projection with multiplication by the grid coordinate
recovers precisely the two-variable slices with their nodal weights. -/
theorem displace (S : Finset I) (x : I → F) (T : Finset J)
    (L f : J → F[X]) (p : I → F[X]) (v : I → F)
    (col : ∀ i ∈ S, (X - C (x i)) * p i = C (nodalWeight S x i) * slice T L f (x i)) :
    X * project S p v - project S p (fun i => x i * v i) =
      ∑ i ∈ S, C (v i) * (C (nodalWeight S x i) * slice T L f (x i)) := by
  rw [project, project, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← col i hi, map_mul]
  ring

omit [DecidableEq I] in
/-- On an individual complete fiber, agreement on the off-diagonal
entries determines a smaller column, even at the missing point. -/
theorem restrictionUnique (S : Finset I) (x : I → F) (inj : Set.InjOn x S)
    (p q : F[X]) (i : I) (hi : i ∈ S)
    (dp : p.natDegree + 1 < S.card) (dq : q.natDegree + 1 < S.card)
    (off : ∀ j ∈ S, j ≠ i → p.eval (x j) = q.eval (x j)) : p = q := by
  classical
  apply eq_of_degrees_lt_of_eval_index_eq (S.erase i)
    (inj.mono (coe_subset.mpr (erase_subset i S)))
  · apply degree_le_natDegree.trans_lt
    rw [card_erase_of_mem hi]
    exact_mod_cast (show p.natDegree < S.card - 1 by omega)
  · apply degree_le_natDegree.trans_lt
    rw [card_erase_of_mem hi]
    exact_mod_cast (show q.natDegree < S.card - 1 by omega)
  · exact fun j hj => off j (mem_erase.mp hj).2 (mem_erase.mp hj).1

/-- A finite rank calculation for the contribution of short relations. -/
theorem rankAtScale (c s v : ℕ)
    (pivot : c * (16779667 - 2531 + 1) ≤ 2 * (536870912 - 2531 + 1))
    (annihilator : s + 2 ≤ v + c) :
    c ≤ 63 ∧ min 2533 (s - 61) ≤ min (2531 + 2) v := by
  omega

end ProximityGap.McaCertificateProjection

#print axioms ProximityGap.McaCertificateProjection.columns
#print axioms ProximityGap.McaCertificateProjection.reproduce
#print axioms ProximityGap.McaCertificateProjection.projection
#print axioms ProximityGap.McaCertificateProjection.recoverDiagonal
#print axioms ProximityGap.McaCertificateProjection.recoverMoment
#print axioms ProximityGap.McaCertificateProjection.displace
#print axioms ProximityGap.McaCertificateProjection.restrictionUnique
#print axioms ProximityGap.McaCertificateProjection.rankAtScale
