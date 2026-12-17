/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The first step of the odd-degree chain at depth two (swarm 2026-12-16, lane 08)

For a set `G` of field elements the depth-two linear system is `a + b = c + d` and the
`{1, 3}` system adds `a³ + b³ = c³ + d³`.  In any field where `3 ≠ 0` the `{1, 3}` system has
only the trivial solutions: `(c, d)` is a permutation of `(a, b)`, or `a + b = 0 = c + d`.

## What is proved

* `cubic_pair_classification` : `a + b = c + d`, `a³ + b³ = c³ + d³` and `(3 : F) ≠ 0` give
  `(c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (a + b = 0 ∧ c + d = 0)`.
* `linear_pair_violates_cubic` : a solution of the linear equation that is not of these three
  shapes violates the cubic equation.

## Consequence (stated, not formalized here)

For a symmetric set `G = -G` with `0 ∉ G` and `char F ∉ {2, 3}`, the trivial solutions number
`3|G|^2 - 3|G|`, which is the characteristic-zero energy `E0_2` of `μ_n`.  So at depth two the
`{1, 3}` count equals `E0_2` in every such field, and the whole wraparound excess
`E_2 - E0_2` consists of linear solutions that violate the cubic equation.  The probe
`scripts/probes/s16_l08_cubic_twist.py` confirms this numerically (`W2 = 0` at `r = 2` in every
cell) and shows the same at depths 3 and 4 up to a share below `4 · 10^-4`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L08CubicTwistDepthTwo

variable {F : Type*} [Field F]

/-- **Depth-two `{1, 3}` solutions are trivial** when `3 ≠ 0`. -/
theorem cubic_pair_classification {a b c d : F} (h3 : (3 : F) ≠ 0)
    (h1 : a + b = c + d) (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (a + b = 0 ∧ c + d = 0) := by
  -- `x³ + y³ = s³ - 3 s x y` with `s = x + y`
  have hprod : 3 * (a + b) * (a * b - c * d) = 0 := by
    have hd : d = a + b - c := by linear_combination (-1 : F) * h1
    subst hd
    linear_combination (-1 : F) * hc
  rcases mul_eq_zero.mp hprod with hs | hp
  · rcases mul_eq_zero.mp hs with h | h
    · exact absurd h h3
    · exact Or.inr (Or.inr ⟨h, by rw [← h1]; exact h⟩)
  · have hab : a * b = c * d := by linear_combination hp
    have hd : d = a + b - c := by linear_combination (-1 : F) * h1
    have hq : (c - a) * (c - b) = 0 := by
      rw [hd] at hab
      linear_combination hab
    rcases mul_eq_zero.mp hq with h | h
    · left
      have hca : c = a := by linear_combination h
      exact ⟨hca, by rw [hd, hca]; ring⟩
    · right; left
      have hcb : c = b := by linear_combination h
      exact ⟨hcb, by rw [hd, hcb]; ring⟩

/-- A solution of the depth-two linear equation that is not trivial violates the cubic one. -/
theorem linear_pair_violates_cubic {a b c d : F} (h3 : (3 : F) ≠ 0)
    (h1 : a + b = c + d)
    (hnt : ¬ ((c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (a + b = 0 ∧ c + d = 0))) :
    a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3 :=
  fun hc => hnt (cubic_pair_classification h3 h1 hc)

end ArkLib.ProximityGap.Frontier.S16L08CubicTwistDepthTwo

section AxiomAudit

open ArkLib.ProximityGap.Frontier.S16L08CubicTwistDepthTwo

#print axioms cubic_pair_classification
#print axioms linear_pair_violates_cubic

end AxiomAudit
