/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListSixChords

/-!
# Small witnesses after the last sites are known

Five free labels can force a collision. A fixed reservoir of even labels
then supplies a suitable completion. The passage from pair to triple sums
uses contraction modulo a power of two.
-/

set_option autoImplicit false
namespace ProximityGap.ListFiveRows
open Finset

/-- At a pair of siblings the two leaf counts determine the two selection
bits and the contribution inherited from higher up the tree. -/
theorem siblings (a b c d x y : ℕ) (h : a + b ≤ 1) (k : c + d ≤ 1)
    (one : x + a = y + c) (two : x + b = y + d) :
    a = c ∧ b = d ∧ x = y := by
  omega

/-- A basis of distinct pair sums modulo 128 is also a basis of distinct
triple sums. Iteration of z ↦ s - 2z for seven steps reaches a fixed point. -/
theorem triples (P : Finset (ZMod 128))
    (pairs : ∀ s : ZMod 128, ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ a + b = s)
    (s : ZMod 128) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = s := by
  by_contra! h
  have closed (z : ZMod 128) (hz : z ∈ P) : s - 2 * z ∈ P := by
    obtain ⟨a, ha, b, hb, ab, eq⟩ := pairs (s - z)
    have sum : a + b + z = s := (eq_add_of_sub_eq eq.symm).symm
    by_cases az : a = z
    · rw [show s - 2 * z = b by rw [← sum, az]; ring]
      exact hb
    by_cases bz : b = z
    · rw [show s - 2 * z = a by rw [← sum, bz]; ring]
      exact ha
    exact (h a ha b hb z hz ab az bz sum).elim
  obtain ⟨x, hx, _⟩ := pairs 0
  let f := fun z => s - 2 * z
  let z := f (f (f (f (f (f (f x))))))
  have hz : z ∈ P :=
    closed _ (closed _ (closed _ (closed _ (closed _ (closed _ (closed _ hx))))))
  have fixed : s = 3 * z := by
    have nul : (128 : ZMod 128) = 0 := by decide
    dsimp [z, f]
    linear_combination (3 * x - s) * nul
  obtain ⟨a, ha, b, hb, ab, eq⟩ := pairs (2 * z)
  have az : a ≠ z := fun e => ab (by linear_combination -eq + 2 * e)
  have bz : b ≠ z := fun e => ab (by linear_combination eq - 2 * e)
  exact h a ha b hb z hz ab az bz (by rw [eq, fixed]; ring)

set_option maxRecDepth 4000 in
/-- The numbers of moving choices for the two parities. -/
theorem five_count :
    (Nat.choose 32 3 * Nat.choose 16 2 + Nat.choose 32 5) * 4 ^ 5 = 815693824 ∧
    (Nat.choose 32 2 * Nat.choose 16 3 + Nat.choose 32 4 * 16) * 4 ^ 5 = 873594880 ∧
    7 * 56 * 112 + 124 * 112 ≤ 16 * 56 * (124 : ℕ) := by
  decide +kernel

/-- Deduplicate using the bound on the number of ordered collisions and
apply the centroid price summed over all exponents of the given parity. -/
theorem five_values (n rep coll cost groups price : ℤ)
    (enough : 815693824 ≤ n) (repeats : 7 * coll ≤ n)
    (retained : 2 * (n - rep) ≤ coll)
    (energy : cost ≤ 32 * n) (bins : 122 * (rep - groups) ≤ cost)
    (maximum : groups ≤ 128 * price) :
    4245918 ≤ price ∧ 2 ^ 22 < price := by
  omega

/-- A chosen pair of new labels of the same parity can always be exchanged
for their two antipodes if both of the latter occur in the original row. -/
theorem antipodes (a b : ZMod 256) : a + 128 + (b + 128) = a + b := by
  have nul : (256 : ZMod 256) = 0 := by decide
  linear_combination nul

#print axioms siblings
#print axioms triples
#print axioms five_count
#print axioms five_values
#print axioms antipodes
end ProximityGap.ListFiveRows
