/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# A one-coordinate recurrence for high-agreement lists

After deleting the site x, an interior syndrome component is v - x * u.
Two distinct exceptional deletions force both moments to vanish.
We also record the incidence inequality and the arithmetic at length 16.
The transposition and product-class bounds are separate inputs.
-/

namespace ProximityGap.PunctureProduct

open Finset

/-- Two successful deletions force the adjacent moments to vanish. -/
theorem vanish_pair {F : Type*} [Field F] {x y u v : F}
    (h : x ≠ y) (hx : v - x * u = 0) (hy : v - y * u = 0) :
    u = 0 ∧ v = 0 := by
  have eq : (x - y) * u = 0 := by
    rw [sub_mul, ← sub_eq_zero.mp hx, ← sub_eq_zero.mp hy, sub_self]
  have hu := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hu, by rw [sub_eq_zero.mp hx, hu, mul_zero]⟩

/-- Bound the whole list using smaller lists and the excess allowance
on the exceptional children. A word may survive more than e times. -/
theorem puncture_count {α β : Type*} (words : Finset α) (sites : Finset β)
    (survives : α → β → ℕ) (extra : β → ℕ) (e cap allowance : ℕ)
    (retain : ∀ f ∈ words, e ≤ ∑ x ∈ sites, survives f x)
    (bound : ∀ x ∈ sites, ∑ f ∈ words, survives f x ≤ cap + extra x)
    (budget : ∑ x ∈ sites, extra x ≤ allowance) :
    e * words.card ≤ sites.card * cap + allowance := by
  calc
    e * words.card = ∑ _f ∈ words, e := by simp [Nat.mul_comm]
    _ ≤ ∑ f ∈ words, ∑ x ∈ sites, survives f x := sum_le_sum retain
    _ = ∑ x ∈ sites, ∑ f ∈ words, survives f x := sum_comm
    _ ≤ ∑ x ∈ sites, (cap + extra x) := sum_le_sum bound
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left budget (sites.card * cap)

/-- The profile used after the first non-product triple step. -/
def step (e cap pureCap : ℕ) : ℕ :=
  ((8 + e) * cap + max cap pureCap) / e

/-- The four product-class inputs come from direct subset counting. -/
theorem half_sixteen :
    let c3 := ((12 - 2) * 3 + 2 * 5) / 3
    let c4 := step 4 c3 17
    let c5 := step 5 c4 47
    let c6 := step 6 c5 127
    let c7 := step 7 c6 315
    c3 = 13 ∧ c4 = 43 ∧ c5 = 121 ∧ c6 = 303 ∧ c7 = 694 ∧ c7 < 715 := by
  decide +kernel

#print axioms vanish_pair
#print axioms puncture_count
#print axioms half_sixteen

end ProximityGap.PunctureProduct
