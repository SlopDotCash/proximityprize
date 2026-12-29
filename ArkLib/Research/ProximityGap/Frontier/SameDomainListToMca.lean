/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Same-Domain List-to-MCA Reduction Arithmetic

Formalizes the Cauchy-Schwarz fingerprint counting bound, the `2^128` security
parameter inequalities for `k ≤ 2^40` and `q ≤ 2^216`, the strict budget
crossing lemma, and the Möbius one-site obstruction polynomial identity.

Main results:
- `same_domain_energy_cs`: from `L^2 ≤ M * E` and
  `E * (q + 1) ≤ L * (q + 1 + (L - 1) * (k - 1))`, deduce
  `L * (q + 1) ≤ M * (q + 1 + (L - 1) * (k - 1))`.
- `same_domain_security_param`: for `Q = 2^128`, `k ≤ 2^40`, `q ≤ 2^216`,
  and `B = q / Q`, we have `B * (k - 1) ≤ 2^128` and `B^2 * (k - 1) ≤ q`.
- `same_domain_list_gt_budget`: `B^2 * (k - 1) < q + 1` implies
  `B * (q + 1 + B * (k - 1)) < (B + 1) * (q + 1)`.
- `same_domain_mobius_eval`: evaluating the identity
  `(i + 1) * (i + 2) = u * (i + 1) * (n - i - 1) + v * (n - i) * (n - i - 1)`
  at `i = n - 1` forces `n * (n + 1) = 0`.
- `same_domain_k1_energy`: for `k = 1`, the energy sum simplifies to
  `L * (q + 1)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Combining Cauchy-Schwarz on evaluation fibers (`L^2 ≤ M * E`) with the
average collision-energy bound yields the cleared-denominator form of
`L * (q + 1) / (q + 1 + (L - 1) * (k - 1)) ≤ M`. -/
theorem same_domain_energy_cs (L M E q k : ℕ) (hL : 1 ≤ L)
    (hcs : L ^ 2 ≤ M * E)
    (havg : E * (q + 1) ≤ L * (q + 1) + L * (L - 1) * (k - 1)) :
    L * (q + 1) ≤ M * (q + 1 + (L - 1) * (k - 1)) := by
  have h1 : L * (L * (q + 1)) ≤ M * (E * (q + 1)) := by
    have := Nat.mul_le_mul_right (q + 1) hcs
    linarith
  have h2 : M * (E * (q + 1)) ≤ M * (L * (q + 1 + (L - 1) * (k - 1))) := by
    apply Nat.mul_le_mul_left
    linarith
  have h3 : L * (L * (q + 1)) ≤ L * (M * (q + 1 + (L - 1) * (k - 1))) := by
    linarith
  exact Nat.le_of_mul_le_mul_left h3 hL

/-- At tolerance `Q = 2^128`, any `k ≤ 2^40` and `q ≤ 2^216` satisfy
`B * (k - 1) ≤ 2^128` and `B^2 * (k - 1) ≤ q` for `B = q / Q`. -/
theorem same_domain_security_param (k q : ℕ) (hk : k ≤ 2 ^ 40) (hq : q ≤ 2 ^ 216) :
    let Q : ℕ := 2 ^ 128
    let B : ℕ := q / Q
    B * (k - 1) ≤ 2 ^ 128 ∧ B ^ 2 * (k - 1) ≤ q := by
  dsimp only
  have hB : q / 2 ^ 128 ≤ 2 ^ 88 := by
    apply Nat.div_le_of_le_mul
    have : 2 ^ 128 * 2 ^ 88 = 2 ^ 216 := by rw [← pow_add]
    omega
  have hk1 : k - 1 ≤ 2 ^ 40 := by omega
  constructor
  · calc q / 2 ^ 128 * (k - 1) ≤ 2 ^ 88 * 2 ^ 40 := Nat.mul_le_mul hB hk1
      _ = 2 ^ 128 := by rw [← pow_add]
  · have hBQ : q / 2 ^ 128 * 2 ^ 128 ≤ q := Nat.div_mul_le_self q (2 ^ 128)
    have h1 : q / 2 ^ 128 * (k - 1) ≤ 2 ^ 128 := by
      calc q / 2 ^ 128 * (k - 1) ≤ 2 ^ 88 * 2 ^ 40 := Nat.mul_le_mul hB hk1
        _ = 2 ^ 128 := by rw [← pow_add]
    calc (q / 2 ^ 128) ^ 2 * (k - 1)
        = q / 2 ^ 128 * (q / 2 ^ 128 * (k - 1)) := by ring
      _ ≤ q / 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_left _ h1
      _ ≤ q := hBQ

/-- If `B^2 * (k - 1) < q + 1`, then setting `L = B + 1` makes the rounded
reduction lower bound strictly exceed `B`. -/
theorem same_domain_list_gt_budget (B k q : ℕ) (h : B ^ 2 * (k - 1) < q + 1) :
    B * (q + 1 + B * (k - 1)) < (B + 1) * (q + 1) := by
  nlinarith

/-- Evaluating the binomial-ratio recurrence identity at `i = n - 1` yields
`n * (n + 1) = 0`, contradicting the characteristic hypothesis. -/
theorem same_domain_mobius_eval {R : Type*} [CommRing R] (n u v : R)
    (hrec : ∀ i : R,
      (i + 1) * (i + 2) =
        u * (i + 1) * (n - i - 1) + v * (n - i) * (n - i - 1)) :
    n * (n + 1) = 0 := by
  have h := hrec (n - 1)
  have hlhs : (n - 1 + 1) * (n - 1 + 2) = n * (n + 1) := by ring
  have hrhs : u * (n - 1 + 1) * (n - (n - 1) - 1) +
      v * (n - (n - 1)) * (n - (n - 1) - 1) = 0 := by ring
  rw [hlhs, hrhs] at h
  exact h

/-- When `k = 1`, distinct constants never collide, so the energy bound
reduces to `L * (q + 1)`. -/
theorem same_domain_k1_energy (L q : ℕ) :
    L * (q + 1) + L * (L - 1) * (1 - 1) = L * (q + 1) := by
  simp

end ArkLib.Research.ProximityGap.Frontier
