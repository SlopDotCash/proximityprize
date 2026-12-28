/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# The Divisible Case at the Unique-Decoding Endpoint

Exact degree and count identities from `apolar-divisible-endpoint.md`:
when `n = k + 2 * e` and `e + 1` divides `n + 1` with `m = (n + 1) / (e + 1)`
and `s = m - 1`, the exact MCA numerator is `s * (e + 1) + 1 = n - e + 1`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.ApolarDivisibleEndpoint

/-- When `n + 1 = m * (e + 1)` and `s = m - 1` with `m >= 1`, the count
`s * (e + 1) + 1` equals `n - e + 1`. -/
theorem divisible_endpoint_count {n e m : ℕ}
    (hdiv : n + 1 = m * (e + 1)) (hm : 1 ≤ m) :
    (m - 1) * (e + 1) + 1 = n - e + 1 := by
  have h1 : (m - 1) * (e + 1) + (e + 1) = m * (e + 1) := by
    have := Nat.sub_add_cancel hm
    calc
      (m - 1) * (e + 1) + (e + 1) = (m - 1 + 1) * (e + 1) := by ring
      _ = m * (e + 1) := by rw [this]
  omega

/-- With `n = m * (e + 1) - 1`, `d = 2 * e - 1`, and `s = m - 1` (`m >= 2`,
`1 <= r <= e`), the coordinate degree satisfies
`n - s * (d + 2 - r) <= r`, with equality at `r = e` or `m = 2`. -/
theorem interpolated_coord_degree_le {n e m r : ℕ}
    (hdiv : n + 1 = m * (e + 1)) (hm : 2 ≤ m) (hr : r ≤ e) (he : 1 ≤ e) :
    n ≤ (m - 1) * (2 * e - 1 + 2 - r) + r := by
  have h2e : 2 * e - 1 + 2 - r = 2 * e + 1 - r := by omega
  rw [h2e]
  have hsub : (m - 1) * (2 * e + 1 - r) + r = n + (m - 2) * (e - r) := by
    zify [hm, hr, (by omega : r ≤ 2 * e + 1), (by omega : 1 ≤ m)]
    have hn : (n : ℤ) + 1 = (m : ℤ) * ((e : ℤ) + 1) := by exact_mod_cast hdiv
    nlinarith
  omega

/-- For `1 <= l <= r <= e`, the section bound `s * (l + 1) + 1` is at most
`s * (e + 1) + 1`. -/
theorem section_parameter_bound {s l e : ℕ} (hl : l ≤ e) :
    s * (l + 1) + 1 ≤ s * (e + 1) + 1 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left s (Nat.add_le_add_right hl 1)) 1

/-- Domain-site count for the lower construction: `s` complete fibers of
size `e + 1` plus `e` sites of one further fiber total `n`. -/
theorem lower_construction_sites {n e m : ℕ}
    (hdiv : n + 1 = m * (e + 1)) (hm : 1 ≤ m) :
    (m - 1) * (e + 1) + e = n := by
  have h1 : (m - 1) * (e + 1) + (e + 1) = m * (e + 1) := by
    have := Nat.sub_add_cancel hm
    calc
      (m - 1) * (e + 1) + (e + 1) = (m - 1 + 1) * (e + 1) := by ring
      _ = m * (e + 1) := by rw [this]
  omega

/-- For a prime `p > n` with `e >= 1`, `(e + 1) ∣ (p - 1)`, and
`(e + 1) ∣ (n + 1)`, the nonzero multiplicative group has at least `n + 1`
elements, i.e., `n + 1 <= p - 1`. -/
theorem prime_fibers_suffice {p n e : ℕ}
    (he : 1 ≤ e) (hp : n < p) (hdvd : (e + 1) ∣ (p - 1)) (hn : (e + 1) ∣ (n + 1)) :
    n + 1 ≤ p - 1 := by
  by_contra hlt
  have heq : p - 1 = n := by omega
  rw [heq] at hdvd
  have h1 : (e + 1) ∣ (n + 1 - n) := Nat.dvd_sub hn hdvd
  have h2 : (e + 1) ∣ 1 := by simpa using h1
  have := Nat.le_of_dvd (by norm_num) h2
  omega

end ArkLib.Research.ProximityGap.Frontier.ApolarDivisibleEndpoint
