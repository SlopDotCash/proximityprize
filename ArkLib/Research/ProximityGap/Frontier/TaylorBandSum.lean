/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Nonnegative block counts for the Taylor rank

The weighted-prefix pivots are encoded by a height J on the set of
compressed exponents. The only compression inputs needed here are the
band cardinalities and, for the empty case, a pointwise height bound.
The construction of the pivots is in all-order-taylor.md.
-/

namespace ProximityGap.TaylorBandSum
open Finset
variable {ι : Type*} (s : Finset ι) (q J : ι → ℕ)

/-- The block at positive band index M is the number of pivots below
M whose original weight lies on or above the other threshold. -/
def block (m t M : ℕ) :=
  (s.filter fun e => J e < M ∧ M + t ≤ m + q e).card

/-- The correction cancels precisely the negative part in the two-projection
count. Written with natural numbers to retain the sign of the difference. -/
theorem projection (m t M : ℕ)
    (tails : (s.filter fun e => M ≤ J e).card = (s.filter fun e => M ≤ q e).card) :
    (s.filter fun e => q e < M).card +
        (s.filter fun e => M ≤ J e ∧ m + q e < M + t).card =
      (s.filter fun e => m + q e < M + t).card + block s q J m t M := by
  have a := card_filter_add_card_filter_not (s := s) (p := fun e => M ≤ J e)
  have b := card_filter_add_card_filter_not (s := s) (p := fun e => M ≤ q e)
  have c := card_filter_add_card_filter_not (s := s.filter fun e => m + q e < M + t)
    (p := fun e => M ≤ J e)
  have d := card_filter_add_card_filter_not (s := s.filter fun e => J e < M)
    (p := fun e => m + q e < M + t)
  unfold block
  simp only [filter_filter, not_le, not_lt, and_comm] at a b c d ⊢
  omega

/-- The scalar interval on which an exponent contributes. The bound on W
is needed only to ensure that no interval is truncated at the right. -/
theorem interval (m t w j W : ℕ) (hw : w ≤ W) :
    ((range (W + m + 1)).filter fun M => j < M ∧ M + t ≤ m + w).card =
      m + w - (t + j) := by
  have eq : ((range (W + m + 1)).filter fun M => j < M ∧ M + t ≤ m + w) =
      Ico (j + 1) (m + w - t + 1) := by
    ext M
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [eq, Nat.card_Ico]
  omega

/-- Sum all the blocks by exponent. This is the positive-part formula,
including when t exceeds m. -/
theorem sum_blocks (m t W : ℕ) (hw : ∀ e ∈ s, q e ≤ W) :
    ∑ M ∈ range (W + m + 1), block s q J m t M =
      ∑ e ∈ s, (m + q e - (t + J e)) := by
  unfold block
  have expand (p : ι → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ e ∈ s, if p e then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
  simp only [expand]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e he
  rw [sum_boole]
  simpa using interval m t (q e) (J e) W (hw e he)

/-- No block survives a nonpositive reduced multiplicity. The individual
projection terms need not vanish. -/
theorem empty_block (m t X M : ℕ) (small : m + X ≤ t)
    (height : ∀ e ∈ s, q e ≤ J e + X) : block s q J m t M = 0 := by
  unfold block
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨hs, h, h'⟩ := mem_filter.mp he
  have := height e hs
  omega

#print axioms projection
#print axioms sum_blocks
#print axioms empty_block

end ProximityGap.TaylorBandSum
