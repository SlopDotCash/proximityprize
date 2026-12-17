/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Init

/-! # Summing the shifted ranks for an integral spacing

V is the prefix sum of the dimensions of the deficit spaces, extended
constantly beyond the last deficit. M is the prefix sum of the shifted
monomial counts. The pointwise hypothesis compares increments additively,
so no subtraction of ranks or monomial counts is truncated.
-/
set_option autoImplicit false
namespace ProximityGap.FocusedGradeBudget

/-- Group the positive deficits into whole blocks of size g. The bound on
the deficit u uses only the quotient estimate at shift ⌈u/g⌉. -/
theorem massBound {g S mass blocks : Nat} {V M : Nat → Nat}
    (hg : 0 < g) (hzero : V 0 = 0)
    (hv : S ≤ V (blocks * g)) (hm : M blocks ≤ mass)
    (step : ∀ u l : Nat, 0 < u → u ≤ blocks * g → l = (u + g - 1) / g →
      V u + M (l - 1) ≤ V (u - 1) + M l) :
    S ≤ g * mass := by
  have block (i : Nat) (hi : i < blocks) (r : Nat) (hr : r ≤ g) :
      V (i * g + r) + r * M i ≤ V (i * g) + r * M (i + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have prev := ih (by omega)
      have endBlock : i.succ * g ≤ blocks * g := Nat.mul_le_mul_right g hi
      rw [Nat.succ_mul] at endBlock
      have idx : (i * g + r.succ + g - 1) / g = i + 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.succ_mul]
          omega
        · rw [Nat.succ_mul, Nat.succ_mul]
          omega
      have nextStep := step (i * g + r.succ) (i + 1) (by omega) (by omega) idx.symm
      rw [Nat.succ_mul, Nat.succ_mul]
      have eq : i * g + r.succ - 1 = i * g + r := by omega
      rw [eq, Nat.add_sub_cancel, Nat.succ_eq_add_one r] at nextStep
      omega
  have allBlocks (i : Nat) (hi : i ≤ blocks) : V (i * g) ≤ g * M i := by
    induction i with
    | zero =>
      rw [Nat.zero_mul, hzero]
      exact Nat.zero_le _
    | succ i ih =>
      have prev := ih (by omega)
      have one := block i hi g (Nat.le_refl g)
      rw [Nat.succ_mul]
      omega
  exact Nat.le_trans hv (Nat.le_trans (allBlocks blocks (Nat.le_refl blocks))
    (Nat.mul_le_mul_left g hm))

#print axioms massBound

end ProximityGap.FocusedGradeBudget
