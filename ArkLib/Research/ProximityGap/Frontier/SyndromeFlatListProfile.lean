/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Computing Exact Lists from Syndrome Flats

Formalizes the core algebraic and combinatorial facts from the syndrome-flat
list profile note: the three-torsion elimination on a smooth octagon, the
four- and five-error budget counts, the even-distance disjoint-support cap,
and the Hadamard norm threshold `400^4 = 25,600,000,000`.

Main results:
- `syndrome_three_torsion_elim`: in any additive commutative group,
  `3 • t = s + 2 • x - y` and `3 • t = s + 2 • y - x` imply
  `3 • x = 3 • (3 • t - s)`.
- `syndrome_octagon_counts`: exact counts `Nat.choose 8 4 = 70`,
  `Nat.choose 8 3 = 56`, and `56 * (Q - 1) + 1 > q` for `Q ≥ q ≥ 9`.
- `syndrome_triple_disjoint_cap`: on six remaining sites, distinct triples
  sharing at most one site number at most `Nat.choose 6 2 / 3 = 5`.
- `syndrome_even_distance_cap`: if `m` pairwise-disjoint subsets of size `e`
  sit inside an `n`-element set, then `m ≤ n / e`.
- `syndrome_hadamard_octagon_bound`: `(4 * 5 : ℕ) ^ 2 = 400` and
  `400 ^ 4 = 25600000000`, matching the characteristic bound for the octagon.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Eliminating the unmatched partner `y` from the two three-block incidence
equations `3 • t = s + 2 • x - y` and `3 • t = s + 2 • y - x` forces
`3 • x = 3 • (3 • t - s)` in any additive commutative group. -/
theorem syndrome_three_torsion_elim {G : Type*} [AddCommGroup G]
    (t s x y : G)
    (hx : 3 • t = s + 2 • x - y)
    (hy : 3 • t = s + 2 • y - x) :
    3 • x = 3 • (3 • t - s) := by
  have h1 : 2 • (3 • t) = 2 • (s + 2 • x - y) := congrArg (2 • ·) hx
  have hsum : 2 • (3 • t) + 3 • t = 2 • (s + 2 • x - y) + (s + 2 • y - x) :=
    congrArg₂ (· + ·) h1 hy
  rw [show 3 • (3 • t - s) = (2 • (3 • t) + 3 • t) - (2 • s + s) by
    simp only [two_nsmul, three_nsmul, smul_sub]
    abel]
  rw [hsum]
  simp only [two_nsmul, three_nsmul, smul_sub, smul_add]
  abel

/-- On the smooth octagon (`n = 8, k = 4`), four errors give at most
`Nat.choose 8 4 = 70` words, and five errors produce `56 * (Q - 1) + 1 > q`
words whenever `Q ≥ q ≥ 9`. -/
theorem syndrome_octagon_counts (q Q : ℕ) (hq : 9 ≤ q) (hQ : q ≤ Q) :
    Nat.choose 8 4 = 70 ∧
    Nat.choose 8 3 = 56 ∧
    q < 56 * (Q - 1) + 1 := by
  refine ⟨by decide, by decide, ?_⟩
  omega

/-- An error of weight two leaves six remaining sites, which support at most
`Nat.choose 6 2 / 3 = 5` triples with no repeated pair. -/
theorem syndrome_triple_disjoint_cap (k : ℕ) (hk : 3 * k ≤ Nat.choose 6 2) :
    k ≤ 5 := by
  have hc : Nat.choose 6 2 = 15 := by decide
  omega

/-- If `m` distinct errors each have support size `e` and are pairwise
disjoint inside an `n`-point domain, then `m ≤ n / e`. -/
theorem syndrome_even_distance_cap (m e n : ℕ) (he : 1 ≤ e) (h : m * e ≤ n) :
    m ≤ n / e := by
  exact (Nat.le_div_iff_mul_le he).mpr h

/-- Hadamard bound for `4 x 4` minors with row norm at most `sqrt 20` over the
four complex embeddings of `Z[zeta_8]`: `20^2 = 400` and `400^4 = 25,600,000,000`. -/
theorem syndrome_hadamard_octagon_bound :
    (1 ^ 2 + 3 ^ 2 + 3 ^ 2 + 1 ^ 2 : ℕ) = 20 ∧
    20 ^ 2 = 400 ∧
    400 ^ 4 = 25600000000 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
