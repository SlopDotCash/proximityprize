/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Branch orders for cubic slope predictions

The change of variables is written in Hasse coordinates. This file
checks its cancellation, the local truncations under multiplication
and numerical implications of the profile counts and recovery estimates.
The local image dimensions and the geometry are written inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaCubicSlopes
open Finset

/-- Invert the first three Taylor columns, retaining all higher terms
as multiples of the third power of the local parameter. -/
theorem chart {R : Type*} [CommRing R] (z p q r a b c : R) :
    let x := p + q * z + r * z ^ 2 + a * z ^ 3
    let y := p + 2 * q * z + 3 * r * z ^ 2 + b * z ^ 3
    let w := q * z + 3 * r * z ^ 2 + c * z ^ 3
    3 * x - 2 * y + w = p + (3 * a - 2 * b + c) * z ^ 3 ∧
    -3 * x + 3 * y - 2 * w = q * z + (-3 * a + 3 * b - 2 * c) * z ^ 3 ∧
    x - y + w = r * z ^ 2 + (a - b + c) * z ^ 3 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Equality of the kernel conditions at two successive stages. The
per-branch order increment can vary across the irreducible factors. -/
theorem step {I : Type*} (g v : I → ℕ) (m i : ℕ) :
    (∀ j, m - i * g j ≤ g j + v j) ↔
    (∀ j, m - (i + 1) * g j ≤ v j) := by
  simp only [Nat.succ_mul]
  exact forall_congr' fun _ => by omega

/-- Output cost after dividing by a power of the cubic. -/
theorem output (h b q : ℕ) (h₁ : q ≤ b) (h₂ : b ≤ h) :
    (b + 1) * (2 * h + 2 - b) =
    (b - q + 1) * (2 * (h - q) + 2 - (b - q)) + q * (2 * h + 3 - q) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h₂
  rw [ht, hs, Nat.add_sub_cancel_left,
    show q + s + t - q = s + t by omega,
    show 2 * (q + s + t) + 2 - (q + s) = q + s + 2 * t + 2 by omega,
    show 2 * (s + t) + 2 - s = s + 2 * t + 2 by omega,
    show 2 * (q + s + t) + 3 - q = q + 2 * s + 2 * t + 3 by omega]
  ring

/-- The two strict dimension tests from the enumerated counts. -/
theorem profiles :
    (400 : ℕ) * 553600000 * 119031095033 =
      536870911 * 30829212694636 + 1073741824 * (4815178465670 + 4317591684279) +
        700900346533099628 ∧
    (3000 : ℕ) * 553600000 * 277567550276480 =
      536870911 * 539635470241580206 +
        1073741824 * (84421211083556653 + 73754945734463136) +
          1429245847576824416257198 := by
  norm_num

/-- Upper volume endpoint and the sum of the costs of all nonempty
positive stages when the product of caps exceeds 191 to the fourth. -/
theorem division :
    (180001 : ℕ) * 3094 * (5 * 1830 + 17) ^ 2 < 25 * 6578 ^ 4 ∧
      5 * (2 * 553600000 - 536870911) *
        (∑ j ∈ range 34, (6578 - (j + 1) * 191) ^ 4) <
          24 * 1429245847576824416257198 := by
  constructor
  · norm_num
  · decide +kernel

/-- Clear the denominator of the cubic recovery charge. -/
theorem recovery :
    let a : ℕ := 553600000
    let z : ℕ := 2 ^ 60
    let B : ℕ := 154095187621958656428822154526901524485
    8 * (4 * 32000 * a ^ 3 + (415 * 3336429600000 + 7884217703700000) *
      z ^ 2 * a + 8 * 191 ^ 4 * z ^ 3) < 5 * B * a ^ 3 := by
  norm_num

end ProximityGap.McaCubicSlopes

#print axioms ProximityGap.McaCubicSlopes.chart
#print axioms ProximityGap.McaCubicSlopes.step
#print axioms ProximityGap.McaCubicSlopes.output
#print axioms ProximityGap.McaCubicSlopes.profiles
#print axioms ProximityGap.McaCubicSlopes.division
#print axioms ProximityGap.McaCubicSlopes.recovery
