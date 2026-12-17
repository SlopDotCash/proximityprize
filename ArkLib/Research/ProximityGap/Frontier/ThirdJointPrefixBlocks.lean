/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixCount

/-! # Memory-bounded kernel checks of joint-prefix rows

A production row may contain about 100,000 scalar-prefix evaluations. Split
its second-jet range into arbitrary blocks and assemble checked block values.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixBlocks
open Finset ThirdJointPrefixCount ThirdJointPrefixArithmetic
noncomputable section

/-- One fixed pair of second and third positive-jet exponents. -/
def cell (m W K n l j : ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (fun i =>
    slice m (n-i-j-l) (allowance i j (W-i-2*j-3*l) (K-j-l)) (K-j-l))
    (W+1-3*l-2*j)

/-- A half-open block of the second-jet exponent within one prefix row. -/
def block (m W K n l a b : ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (fun r => cell m W K n l (a+r)) (b-a)

/-- Blocks are exactly finite intervals, including empty or reversed ones. -/
theorem block_eq (m W K n l a b : ℕ) :
    block m W K n l a b = ∑ j ∈ Ico a b, cell m W K n l j := by
  rw [block,ThirdOrderAllWidthLists.sumTo_eq,sum_Ico_eq_sum_range]

/-- Adjacent blocks add exactly. -/
theorem block_add (m W K n l a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    block m W K n l a b + block m W K n l b c = block m W K n l a c := by
  simp only [block_eq]
  exact sum_Ico_consecutive _ hab hbc

/-- Convert the canonical executable row to a sequence of interval blocks. -/
theorem row_eq_block (m W K n l : ℕ) :
    row m W K n l = block m W K n l 0 (min (K-l) ((W-3*l)/2)+1) := by
  simp only [row,block,cell,Nat.sub_zero,Nat.zero_add]

/-- Assemble two already checked values without normalizing their summands. -/
theorem advance {m W K n l a b x y : ℕ} (hab : a ≤ b)
    (prev : block m W K n l 0 a = x) (next : block m W K n l a b = y) :
    block m W K n l 0 b = x+y := by
  rw [← block_add m W K n l 0 a b (Nat.zero_le _) hab,prev,next]

#print axioms block_eq
#print axioms block_add
#print axioms row_eq_block
#print axioms advance
end
end ProximityGap.ThirdJointPrefixBlocks
