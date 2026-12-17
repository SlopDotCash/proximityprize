/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.Tactic

/-!
# S16 lane 13: two bookkeeping no-go lemmas for curve-based routes

Swarm 2026-12-16, lane 13, item 3 ("curves with explicit genus bookkeeping at prize shape").
Both statements are elementary integer inequalities; they record why two curve-theoretic routes
cannot decide a production integer.  They are obstructions, not progress on a threshold.

* `weil_error_exceeds_budget`: for every field size `0 < q < 2^258` (so in the whole sponsor
  range `q < 2^256`), the integer budget `B = ⌊q / 2^128⌋` satisfies `B² < 4 q`, i.e.
  `B < 2 √q`.  A Hasse–Weil estimate `|#C(𝔽_q) - (q + 1)| ≤ 2 g √q` has error term at least
  `2 √q` as soon as `g ≥ 1`, which already exceeds the whole bad-scalar or list budget.  Hence no
  point count of a positive-genus curve over the prize field can certify a count `≤ B`, and a
  bad set that contains the image of the rational points of any curve under a map of degree
  `D` has at least `(q + 1 - 2 g √q) / D` elements, far above `B` unless `D` or `g` is of order
  `√q`.
* `split_pencil_delta_budget`: let `f` be a rational function of degree `d` with three
  fibres of `d` distinct sites in `μ_N`.  The image of `x ↦ (f x, x^N)` is a rational curve of
  bidegree `(N, d)` on `ℙ¹ × ℙ¹`, of arithmetic genus `(N - 1)(d - 1)`, with three ordinary
  `d`-fold points on the line `x^N = 1`, of total delta invariant `3 d (d - 1) / 2`.  The genus
  formula requires `3 d (d - 1) / 2 ≤ (N - 1)(d - 1)`; this follows from the trivial line count
  `3 d ≤ N`.  So adjunction on this curve never excludes a split pencil: it is strictly weaker
  than counting the sites on the line.

Axiom-clean (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace ProximityGap.S16L13CurveBookkeeping

/-- The Hasse–Weil error term of any positive-genus curve exceeds the whole `2^-128` budget:
`⌊q / 2^128⌋² < 4 q` for `0 < q < 2^258`. -/
theorem weil_error_exceeds_budget (q : ℕ) (hq : 0 < q) (hlt : q < 2 ^ 258) :
    (q / 2 ^ 128) ^ 2 < 4 * q := by
  have h1 : q / 2 ^ 128 * 2 ^ 128 ≤ q := Nat.div_mul_le_self q _
  have h2 : q / 2 ^ 128 < 2 ^ 130 := by
    apply Nat.div_lt_of_lt_mul
    calc q < 2 ^ 258 := hlt
      _ = 2 ^ 128 * 2 ^ 130 := by rw [← pow_add]
  rcases Nat.eq_zero_or_pos (q / 2 ^ 128) with hB | hB
  · rw [hB]; omega
  · calc (q / 2 ^ 128) ^ 2 = (q / 2 ^ 128) * (q / 2 ^ 128) := sq _
      _ < 2 ^ 130 * (q / 2 ^ 128) := Nat.mul_lt_mul_of_pos_right h2 hB
      _ = 4 * (q / 2 ^ 128 * 2 ^ 128) := by ring
      _ ≤ 4 * q := Nat.mul_le_mul_left 4 h1

/-- The delta-invariant budget of the bidegree-`(N, d)` rational curve is never exceeded by three
ordinary `d`-fold points when `3 d ≤ N`: adjunction cannot exclude a split pencil. -/
theorem split_pencil_delta_budget (d N : ℕ) (hN : 3 * d ≤ N) :
    3 * (d * (d - 1)) ≤ 2 * ((N - 1) * (d - 1)) := by
  have h : 3 * d ≤ 2 * (N - 1) := by omega
  calc 3 * (d * (d - 1)) = (3 * d) * (d - 1) := by ring
    _ ≤ (2 * (N - 1)) * (d - 1) := Nat.mul_le_mul_right _ h
    _ = 2 * ((N - 1) * (d - 1)) := by ring

end ProximityGap.S16L13CurveBookkeeping

#print axioms ProximityGap.S16L13CurveBookkeeping.weil_error_exceeds_budget
#print axioms ProximityGap.S16L13CurveBookkeeping.split_pencil_delta_budget
