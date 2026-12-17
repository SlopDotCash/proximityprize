/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LowDegreeCenterListRigidity

/-! # A kernel-checked accident inside the rigidity band (swarm 2026-12-16, lane 24)

On `μ_64 ⊂ F_641` (generator `77`), the 16-element set
`S = {2, 5, 15, 18, 23, 27, 28, 32, 33, 39, 43, 46, 52, 57, 58, 63}` (exponents) has no
antipodal pair and its odd power sums `p_1, p_3, p_5, p_7, p_9` vanish. Hence the signed
indicator `b = 1_S − 1_{S+32}` (a difference of two disjoint 16-sets) has all power sums
`u = 1, …, 10` equal to zero, yet `b` is not of characteristic-zero type: the
characteristic-zero conclusion for a window of 10 is period `4`
(`64 / 2^(⌊log₂ 10⌋+1)`), and `b` is antiperiodic with period 32.

Where this sits. For `(n, p, K) = (64, 641, 10)`, `K/n = 0.156`. The norm edge
`log₂(2n)/(2 log₂ p)` is `0.375` and the pigeonhole edge `1/log₂ p` is `0.107`, so the window is
inside the band at this size. The counting law (`log₂ 3/log₂ p = 0.17`) predicts accidents
here too; `641` is in addition a Fermat-number divisor (`ord_641 2 = 64`). It was found by the
exact census `scripts/probes/s16_l24_band_census.gp` (minimum ternary weight 16 at `z = 5`).

This is a toy-size counterexample to extending `window_period` below its norm hypothesis at a
specific prime. It says nothing about `n = 2^30`.
-/

set_option autoImplicit false
namespace ProximityGap.S16L24BandAccident
open ProximityGap.LowDegreeCenterListRigidity (eval)

/-- Exponents of the set `S ⊂ μ_64 ⊂ F_641`. -/
def S : List ℕ := [2, 5, 15, 18, 23, 27, 28, 32, 33, 39, 43, 46, 52, 57, 58, 63]

/-- The signed indicator `1_S − 1_{S+32}` on exponents `0..63`. -/
def b (i : ℕ) : ℤ :=
  if i ∈ S then 1 else if (i + 32) % 64 ∈ S then -1 else 0

/-- `77` has order `64` modulo `641`. -/
theorem order_77 : IsPrimitiveRoot (77 : ZMod 641) 64 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
  intro l hl hl64 h
  interval_cases l <;> revert h <;> decide

theorem no_antipodal : ∀ j ∈ S, (j + 32) % 64 ∉ S := by decide

theorem card_S : S.length = 16 := by decide

/-- The odd power sums `p_1, p_3, p_5, p_7, p_9` of `S` vanish in `F_641`. -/
theorem odd_power_sums : ∀ u ∈ [1, 3, 5, 7, 9],
    (S.map (fun j => (77 : ZMod 641) ^ (u * j))).sum = 0 := by decide

set_option maxRecDepth 200000 in
/-- The window statement: all ten power sums of `b` vanish. -/
theorem window_ten : ∀ u, 0 < u → u ≤ 10 → eval b 64 ((77 : ZMod 641) ^ u) = 0 := by
  intro u hu hu'
  interval_cases u <;> decide

/-- `b` is ternary. -/
theorem ternary : ∀ i < 64, -1 ≤ b i ∧ b i ≤ 1 := by decide

/-- `b` is not of characteristic-zero type for the window ten (period four). -/
theorem not_period_four : ¬ ∀ i < 64, b i = b (i % 4) := by decide

#print axioms order_77
#print axioms odd_power_sums
#print axioms window_ten
#print axioms not_period_four

end ProximityGap.S16L24BandAccident
