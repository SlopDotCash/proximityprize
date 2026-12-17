/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Five-site planes on 32 points

The point price, its equality case and the strict global rounding are checked
here. The hypotheses on the total charge and on equality come from the
geometric argument and finite plane certificate in `affine-direction-prices.md`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ProximityGap.AffineDirectionPrices

/-- Three times the point's contribution in units of 1 / 7000000. -/
def cost (a b : ℕ) : ℤ :=
  29 * 373590 * (a : ℤ) + 21 * 2700000 * b - 1991850 * a -
    3 * (8036000 * ((b - 1 : ℕ) : ℤ) + 3626000 * (b * (b-1) / 2 : ℕ) +
      906290 * (a * b : ℕ) + 162820 * (a * (a-1) / 2 : ℕ) +
      242340 * (if b = 0 then 0 else (a : ℤ)))

private theorem point_table : ∀ a : Fin 16, ∀ b : Fin 11,
    2*a.val + 3*b.val ≤ 31 →
    cost a.val b.val ≤ 89250000 ∧
    (cost a.val b.val = 89250000 → a.val = 0 ∧ b.val = 3) := by
  decide

/-- The unique maximizing degree pair has no three-line and three four-lines. -/
theorem point_price (a b : ℕ) (capacity : 2*a+3*b ≤ 31) :
    cost a b ≤ 89250000 ∧ (cost a b = 89250000 → a = 0 ∧ b = 3) :=
  point_table ⟨a, by omega⟩ ⟨b, by omega⟩ capacity

/-- At equality a four-line intersection count of 96 would have to be a
multiple of 36. The hypotheses separate the geometric inputs. -/
theorem strict_cap (M : ℕ) (a b : Fin 32 → ℕ)
    (capacity : ∀ i, 2 * a i + 3 * b i ≤ 31)
    (total : 21000000 * (M : ℤ) ≤ 21000000 * 496 + ∑ i, cost (a i) (b i))
    (tight : 21000000 * (M : ℤ) = 21000000 * 496 + ∑ i, cost (a i) (b i) →
       36 ∣ ∑ i, b i * (b i - 1) / 2) :
    M ≤ 631 := by
  have pt (i : Fin 32) := point_price (a i) (b i) (capacity i)
  have mx : ∑ i : Fin 32, (89250000 : ℤ) = 2856000000 := by norm_num
  have le : (∑ i, cost (a i) (b i)) ≤ 2856000000 :=
    (Finset.sum_le_sum fun i _ => (pt i).1).trans mx.le
  by_contra! h
  have eql : 21000000 * (M : ℤ) = 21000000 * 496 + ∑ i, cost (a i) (b i) := by omega
  have eqs : ∑ i, ((89250000 : ℤ) - cost (a i) (b i)) = 0 := by
    rw [Finset.sum_sub_distrib, mx]
    omega
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 32))) => sub_nonneg.mpr (pt i).1)).mp eqs
  have hb (i : Fin 32) : b i = 3 :=
    ((pt i).2 (sub_eq_zero.mp (zero i (Finset.mem_univ i))).symm).2
  have impossible := tight eql
  norm_num [hb] at impossible

/-- There are at most six sites of four-line degree five in the sixteen-point
union once no line carries three of them. -/
theorem sixteen_high (h b : ℕ) (pairs : h * (h-1) ≤ 2*b) (capacity : 4*b ≤ 16*5) :
    h ≤ 6 ∧ b ≤ 20 := by
  have h6 : h ≤ 6 := by
    by_contra! bad
    have := Nat.mul_le_mul bad (show 6 ≤ h-1 by omega)
    omega
  omega

/-- The maximum number of four-lines follows from the degree sum. -/
theorem sixteen_lines (h b : ℕ) (pairs : h * (h-1) ≤ 2*b)
    (capacity : 4*b ≤ 16*5) (degree : 4*b ≤ 16*4+h) : b ≤ 17 := by
  have := sixteen_high h b pairs capacity
  omega

#print axioms point_price
#print axioms strict_cap
#print axioms sixteen_high
#print axioms sixteen_lines
end ProximityGap.AffineDirectionPrices
