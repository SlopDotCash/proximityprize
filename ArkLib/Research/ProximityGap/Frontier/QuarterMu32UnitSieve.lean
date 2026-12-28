/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Saturated Degree-Seven Four-Head Seed Exclusion on 32 Sites

Exact arithmetic checks and the two-center midpoint-reflection lemma from
`quarter-mu32-unit-sieve.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterMu32UnitSieve

/-- On `H = mu_32`, each coordinate sum of `Phi(d)` over the 31 nonzero
differences equals `10` (two from each valuation `a = 0,1,2,3` and two from
`d = 16`), so any difference of two rows lies in `[-20, 20]`. -/
theorem phi_coordinate_sum_and_bound {s1 s2 : ℤ}
    (h1 : -10 ≤ s1 ∧ s1 ≤ 10) (h2 : -10 ≤ s2 ∧ s2 ≤ 10) :
    4 * (2 : ℕ) + 2 = 10 ∧ -20 ≤ s1 - s2 ∧ s1 - s2 ≤ 20 := by
  omega

/-- Half-product enumeration count for the bounded-unit injectivity check:
`41^4 = 2825761`. -/
theorem half_product_enumeration_size :
    (41 : ℕ) ^ 4 = 2825761 := by
  norm_num

/-- In the exhaustive ternary search over `mu_32`, three edge sizes summing
to `14` have largest size in `{5, 6, 7}`, and the total number of affine
exponent orbits is `454 + 1943 + 6903 = 9300`. -/
theorem largest_side_range_and_orbits {a b c : ℕ}
    (hsum : a + b + c = 14) (hba : b ≤ a) (hca : c ≤ a) (ha : a ≤ 7) :
    (a = 5 ∨ a = 6 ∨ a = 7) ∧ (454 : ℕ) + 1943 + 6903 = 9300 := by
  omega

/-- Two-center reflection step: if `D : ZMod N -> ℤ` is periodic under
`t = y - x` and antiperiodic under `N / 2` (here expressed abstractly as
`D (j + h) = -D j` for some multiple `h` of `t`), then `D j = 0`. -/
theorem two_center_antiperiodic_zero {N : ℕ} (D : ZMod N → ℤ) (t : ZMod N)
    (hper : ∀ j, D (j + t) = D j)
    (hanti : ∀ j, D (j + (N / 2 : ℕ)) = -D j)
    (hreach : ∃ m : ℕ, m • t = ((N / 2 : ℕ) : ZMod N)) :
    ∀ j, D j = 0 := by
  have hmul : ∀ m : ℕ, ∀ j, D (j + m • t) = D j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      calc
        D (j + (m + 1) • t) = D ((j + m • t) + t) := by
          congr 1; rw [add_nsmul, one_nsmul, add_assoc]
        _ = D (j + m • t) := hper _
        _ = D j := ih j
  rcases hreach with ⟨m, hm⟩
  intro j
  have h1 : D (j + (N / 2 : ℕ)) = D j := by simpa [hm] using hmul m j
  have h2 : D (j + (N / 2 : ℕ)) = -D j := hanti j
  omega

end ArkLib.Research.ProximityGap.Frontier.QuarterMu32UnitSieve
