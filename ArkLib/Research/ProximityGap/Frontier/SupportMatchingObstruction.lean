/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.SplitIfs

/-! # The limit of matrix-rank estimates using only allowed nonzero positions

A matching of size `r` in an allowed support gives a matrix of rank exactly
`r` over every field. Thus an upper rank bound valid for every matrix on that
support cannot be smaller. This does not assert the rank of a particular
Taylor matrix: its coefficient identities can lower its rank further.
-/
set_option autoImplicit false
namespace ProximityGap.SupportMatchingObstruction
open Finset Matrix

/-- Every support matching is attained by a partial permutation matrix. -/
theorem exists_rank_matching {I J F : Type*} [Finite I] [Fintype J] [Field F]
    {r : ℕ} (rows : Fin r ↪ I) (cols : Fin r ↪ J) (allowed : I → J → Prop)
    (hallowed : ∀ a, allowed (rows a) (cols a)) :
    ∃ M : Matrix I J F, M.rank = r ∧ ∀ i j, ¬ allowed i j → M i j = 0 := by
  classical
  let _ := Fintype.ofFinite I
  let U : Matrix I (Fin r) F := Matrix.of fun i a => if rows a = i then 1 else 0
  let V : Matrix (Fin r) J F := Matrix.of fun a j => if cols a = j then 1 else 0
  let M := U * V
  have entry (a : Fin r) (j : J) : M (rows a) j = V a j := by
    change (U * V) (rows a) j = V a j
    rw [Matrix.mul_apply]
    simp only [U, Matrix.of_apply]
    rw [sum_eq_single a]
    · simp
    · intro b _ hba
      rw [ite_eq_right (fun h => hba (rows.injective h)), zero_mul]
    · simp
  have diagonal : M.submatrix rows cols = (1 : Matrix (Fin r) (Fin r) F) := by
    ext a b
    rw [Matrix.submatrix_apply, entry]
    simp [V, Matrix.one_apply, cols.injective.eq_iff, eq_comm]
  have lower : r ≤ M.rank := by
    have h := Matrix.rank_submatrix_le M rows cols
    rw [diagonal, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have upper : M.rank ≤ r :=
    (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)
  refine ⟨M, le_antisymm upper lower, ?_⟩
  intro i j h
  change (U * V) i j = 0
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro a _
  dsimp [U, V]
  split_ifs with hr hc hc
  · exact False.elim (h (hr ▸ hc ▸ hallowed a))
  all_goals simp

/-- A universally valid support-only rank ceiling must pay for every matching. -/
theorem universal_ceiling_ge_matching {I J F : Type*} [Finite I] [Fintype J] [Field F]
    {r bound : ℕ} (rows : Fin r ↪ I) (cols : Fin r ↪ J) (allowed : I → J → Prop)
    (hallowed : ∀ a, allowed (rows a) (cols a))
    (hbound : ∀ M : Matrix I J F, (∀ i j, ¬ allowed i j → M i j = 0) → M.rank ≤ bound) :
    r ≤ bound := by
  obtain ⟨M, hr, hs⟩ := exists_rank_matching (F := F) rows cols allowed hallowed
  simpa [hr] using hbound M hs

#print axioms exists_rank_matching
#print axioms universal_ceiling_ge_matching
end ProximityGap.SupportMatchingObstruction
