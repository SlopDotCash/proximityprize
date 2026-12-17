/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A coefficient that vanishes on the constant fibers

On an ordinary fiber one specified value is required. When nonconstant
restrictions take this value only a few times, the total agreement forces
every positive-residue coefficient of the indicated degree to vanish.
-/

set_option autoImplicit false
namespace ProximityGap.McaFiberValues
open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- The use of the root bound does not depend on the chosen set of
constant fibers. The function `h` counts ordinary hits. -/
theorem force_zero (Y : Finset F) (h : F → ℕ) (p : F[X])
    {m r d : ℕ} (hr : r ≤ m) (hd : p.natDegree ≤ d)
    (cap : ∀ y ∈ Y, h y ≤ m)
    (sparse : ∀ y ∈ Y, p.eval y ≠ 0 → h y ≤ r)
    (many : Y.card * r + d * (m - r) < ∑ y ∈ Y, h y) : p = 0 := by
  classical
  by_contra hn
  let Z := Y.filter fun y => p.eval y = 0
  have hz : Z.card ≤ d := by
    refine le_trans ?_ hd
    exact card_le_degree_of_subset_roots
      (fun y hy => (mem_roots hn).mpr (mem_filter.mp hy).2)
  have hsum : ∑ y ∈ Y, h y ≤ ∑ y ∈ Y, (r + if p.eval y = 0 then m-r else 0) := by
    apply sum_le_sum
    intro y hy
    have hc := cap y hy
    split
    · omega
    · next hne => simpa using sparse y hy hne
  apply (not_le_of_gt many)
  refine hsum.trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (m-r) hz) _

/-- In the two-pole model the ordinary sites exclude one puncture.
Both error thresholds give more than enough hits for this estimate. -/
theorem ordinary (Y : Finset F) (h : F → ℕ) (p : F[X])
    (hY : Y.card = 254) (hd : p.natDegree ≤ 127)
    (cap : ∀ y ∈ Y, h y ≤ 4194304)
    (sparse : ∀ y ∈ Y, p.eval y ≠ 0 → h y ≤ 99096)
    (many : 132 * 4194304 + 2290 ≤ (∑ y ∈ Y, h y) + 2 * 4194304 + 1) :
    p = 0 := by
  refine force_zero Y h p (by decide : 99096 ≤ 4194304) hd cap sparse ?_
  rw [hY]
  omega

/-- A quadratic local numerator and three exceptional points can instead
be accommodated by allowing a smaller residual degree per fiber. -/
theorem ordinary_quadratic (Y : Finset F) (h : F → ℕ) (p : F[X])
    (hY : Y.card = 254) (hd : p.natDegree ≤ 128)
    (cap : ∀ y ∈ Y, h y ≤ 4194304)
    (sparse : ∀ y ∈ Y, p.eval y ≠ 0 → h y ≤ 66576)
    (many : 132 * 4194304 + 1 ≤ (∑ y ∈ Y, h y) + 2 * 4194304 + 3) :
    p = 0 := by
  refine force_zero Y h p (by decide : 66576 ≤ 4194304) hd cap sparse ?_
  rw [hY]
  omega

#print axioms force_zero
#print axioms ordinary
#print axioms ordinary_quadratic
end ProximityGap.McaFiberValues
