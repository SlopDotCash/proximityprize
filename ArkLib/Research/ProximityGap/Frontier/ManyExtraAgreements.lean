/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Reusing six errors at every agreement level above five extra hits (`many-extra-agreements.md`)

Standalone Mathlib-only formalization of the exact binomial identities behind the `15 / (k + 6)`
nonrobust probability bound and the `C(t, k + 3) / C(t, k)` factor, the `d ≥ 6` lower bound
`120 ≤ d * (d - 1) * (d - 2)`, and the large-field ratio comparison `n^2 / p^2 ≤ 1 / n` for
`n^3 ≤ p^2` from `docs/research/proximity-gap/many-extra-agreements.md`:

1. **`extra_agree_nonrobust_prob`:** for all `k : ℕ`, proves
   `5 * Nat.choose (k + 5) 2 * (k + 6) = 15 * Nat.choose (k + 6) 3` (giving the `15 / (k + 6)`
   union-bound probability for a uniform `(k + 3)`-subset hitting a set of size at most `5`).
2. **`extra_agree_excess_cubic`:** for `t k d : ℕ` with `t = k + d` and `6 ≤ d`, proves
   `3 ≤ t - k`, `(t - k) * (t - k - 1) * (t - k - 2) = d * (d - 1) * (d - 2)`, and
   `120 ≤ d * (d - 1) * (d - 2)`.
3. **`extra_agree_binom_ratio`:** for `t k : ℕ`, proves the exact identity
   `Nat.choose t (k + 3) * ((k + 1) * (k + 2) * (k + 3)) =
     Nat.choose t k * ((t - k) * (t - k - 1) * (t - k - 2))`.
4. **`extra_agree_field_regime`:** for `n p : ℕ` with `1 ≤ n` and `n ^ 3 ≤ p ^ 2`, proves
   `(n : ℚ) ^ 2 / (p : ℚ) ^ 2 ≤ 1 / (n : ℚ)` and
   `1 / ((n : ℚ) * (p : ℚ) ^ 2) ≤ 1 / (n : ℚ) ^ 4`.

This file does NOT formalize the six-error descent classification, the rational uniqueness
argument, or the three-dimensional incidence upper bound.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ManyExtraAgreements

/-! ### 1. Exact binomial identity behind the `15 / (k + 6)` bound -/

theorem extra_agree_nonrobust_prob (k : ℕ) :
    5 * Nat.choose (k + 5) 2 * (k + 6) = 15 * Nat.choose (k + 6) 3 := by
  have h := Nat.add_one_mul_choose_eq (k + 5) 2
  calc 5 * Nat.choose (k + 5) 2 * (k + 6)
      = 5 * ((k + 5 + 1) * Nat.choose (k + 5) 2) := by ring
    _ = 5 * (Nat.choose (k + 5 + 1) (2 + 1) * (2 + 1)) := by rw [h]
    _ = 15 * Nat.choose (k + 6) 3 := by ring

/-! ### 2. Excess factor lower bound `d * (d - 1) * (d - 2) ≥ 120` for `d ≥ 6` -/

theorem extra_agree_excess_cubic (t k d : ℕ) (ht : t = k + d) (hd : 6 ≤ d) :
    3 ≤ t - k ∧
    (t - k) * (t - k - 1) * (t - k - 2) = d * (d - 1) * (d - 2) ∧
    120 ≤ d * (d - 1) * (d - 2) := by
  have hsub : t - k = d := by omega
  rw [hsub]
  refine ⟨by omega, rfl, ?_⟩
  have h1 : 5 ≤ d - 1 := by omega
  have h2 : 4 ≤ d - 2 := by omega
  have h12 : 30 ≤ d * (d - 1) := by nlinarith
  nlinarith

/-! ### 3. Exact `C(t, k + 3)` to `C(t, k)` transition identity -/

theorem extra_agree_binom_ratio (t k : ℕ) :
    Nat.choose t (k + 3) * ((k + 1) * (k + 2) * (k + 3)) =
      Nat.choose t k * ((t - k) * (t - k - 1) * (t - k - 2)) := by
  have h1 : Nat.choose t (k + 1) * (k + 1) = Nat.choose t k * (t - k) :=
    Nat.choose_succ_right_eq t k
  have h2 : Nat.choose t (k + 2) * (k + 2) = Nat.choose t (k + 1) * (t - k - 1) := by
    simpa [Nat.sub_sub] using Nat.choose_succ_right_eq t (k + 1)
  have h3 : Nat.choose t (k + 3) * (k + 3) = Nat.choose t (k + 2) * (t - k - 2) := by
    simpa [Nat.sub_sub] using Nat.choose_succ_right_eq t (k + 2)
  calc Nat.choose t (k + 3) * ((k + 1) * (k + 2) * (k + 3))
      = (Nat.choose t (k + 3) * (k + 3)) * ((k + 1) * (k + 2)) := by ring
    _ = (Nat.choose t (k + 2) * (t - k - 2)) * ((k + 1) * (k + 2)) := by rw [h3]
    _ = (Nat.choose t (k + 2) * (k + 2)) * ((k + 1) * (t - k - 2)) := by ring
    _ = (Nat.choose t (k + 1) * (t - k - 1)) * ((k + 1) * (t - k - 2)) := by rw [h2]
    _ = (Nat.choose t (k + 1) * (k + 1)) * ((t - k - 1) * (t - k - 2)) := by ring
    _ = (Nat.choose t k * (t - k)) * ((t - k - 1) * (t - k - 2)) := by rw [h1]
    _ = Nat.choose t k * ((t - k) * (t - k - 1) * (t - k - 2)) := by ring

/-! ### 4. Large-field regime `n^3 ≤ p^2` comparison -/

theorem extra_agree_field_regime (n p : ℕ) (hn : 1 ≤ n) (hp : n ^ 3 ≤ p ^ 2) :
    (n : ℚ) ^ 2 / (p : ℚ) ^ 2 ≤ 1 / (n : ℚ) ∧
    1 / ((n : ℚ) * (p : ℚ) ^ 2) ≤ 1 / (n : ℚ) ^ 4 := by
  have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hpq : (n : ℚ) ^ 3 ≤ (p : ℚ) ^ 2 := by exact_mod_cast hp
  have hposn : (0 : ℚ) < (n : ℚ) := by linarith
  have hposp : (0 : ℚ) < (p : ℚ) ^ 2 := lt_of_lt_of_le (pow_pos hposn 3) hpq
  constructor
  · rw [div_le_div_iff₀ hposp hposn]
    calc (n : ℚ) ^ 2 * (n : ℚ) = (n : ℚ) ^ 3 := by ring
      _ ≤ (p : ℚ) ^ 2 := hpq
      _ = 1 * (p : ℚ) ^ 2 := by ring
  · rw [div_le_div_iff₀ (mul_pos hposn hposp) (pow_pos hposn 4)]
    calc 1 * (n : ℚ) ^ 4 = (n : ℚ) * (n : ℚ) ^ 3 := by ring
      _ ≤ (n : ℚ) * (p : ℚ) ^ 2 := mul_le_mul_of_nonneg_left hpq hposn.le
      _ = 1 * ((n : ℚ) * (p : ℚ) ^ 2) := by ring

end ArkLib.Research.ProximityGap.Frontier.ManyExtraAgreements
