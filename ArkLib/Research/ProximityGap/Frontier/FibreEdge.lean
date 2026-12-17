/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedFibreJohnson
import ArkLib.Research.ProximityGap.Frontier.FibreShift

/-! # Two observations on one fibre

Each value pays its squared vote count once. When the two observations
coincide, the second scalar bound accounts for the extra charge.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.WeightedFibreJohnson

/-- Charge two observations against the vote energy of their common fibre. -/
theorem edgeBound {Y K : Type*} [Fintype K] [DecidableEq K] {L d c e : ℕ}
    (G : Fin L → Y → K) (y : Y) (v w : K)
    (h1 : ∀ t : ℕ, d * t + t ≤ t ^ 2 + c)
    (h2 : ∀ t : ℕ, 2 * d * t + t ≤ t ^ 2 + (2 * c + e)) :
    d * (votes G y v + votes G y w) + L ≤
      (∑ z, (votes G y z) ^ 2) + (2 * c + if v = w then e else 0) := by
  have mass : (∑ z, votes G y z) = L := by
    unfold votes
    rw [sum_comm]
    simp
  have base (t : ℕ) : t ≤ t ^ 2 := by
    by_cases ht : t = 0
    · simp [ht]
    · simpa only [sq, Nat.mul_one] using Nat.mul_le_mul_left t (Nat.pos_of_ne_zero ht)
  have point (z : K) :
      (if z = v then d * votes G y v else 0) +
        (if z = w then d * votes G y w else 0) + votes G y z ≤
      (votes G y z) ^ 2 + ((if z = v then c else 0) + (if z = w then c else 0) +
        (if z = v then (if v = w then e else 0) else 0)) := by
    by_cases hz : z = v
    · subst z
      by_cases hv : v = w
      · subst w
        simpa [two_mul, add_mul] using h2 (votes G y v)
      · simpa [hv] using h1 (votes G y v)
    · by_cases hw : z = w
      · subst z
        simpa [hz] using h1 (votes G y w)
      · simpa [hz, hw] using base (votes G y z)
  have total := sum_le_sum (s := univ) fun z _ => point z
  simp only [sum_add_distrib] at total
  rw [mass] at total
  simpa [mul_add, two_mul] using total

#print axioms edgeBound
end ProximityGap.WeightedFibreJohnson
