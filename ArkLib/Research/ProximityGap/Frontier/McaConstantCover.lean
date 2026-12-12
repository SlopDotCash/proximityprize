/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith

/-! # Counting the base points of a constant cover

Arithmetic consequences of the two rulings on the product of a line with
the scalar curve. The geometric intersection and descent estimates in
§§2–5 of mca-constant-cover.md are inputs to these lemmas.
-/

namespace ProximityGap.McaConstantCover

/-- With r = j - d, the base locus has length q*j + (D+q)*r.
Every parameter contributes q and every rich site contributes r.
At most one is lost per miss. -/
theorem simultaneous {n M A D j r s q misses : ℕ}
    (hits : M * A + misses + j * s ≤ j * n + M * s)
    (both : M * q + s * r ≤ q * j + (D + q) * r + misses) :
    M * A + (j + r) * s + M * q ≤ j * n + M * s + (j + r) * q + D * r := by
  nlinarith only [hits, both]

/-- When the number of rich sites is at most D+q, all the excess
over D hits per parameter can be charged to the other sites. -/
theorem few_rich {n M A D j r s q misses : ℕ}
    (hits : M * A + misses + j * s ≤ j * n + M * s)
    (both : M * q + s * r ≤ q * j + (D + q) * r + misses)
    (many : j + r ≤ M) (rich : s ≤ D + q) :
    M * A + j * D ≤ M * D + j * n := by
  have h := Nat.mul_le_mul_left (M - (j + r)) rich
  rw [Nat.sub_mul, Nat.sub_mul] at h
  have a := Nat.mul_le_mul_right s many
  have b := Nat.mul_le_mul_right (D + q) many
  have hh : M * s + (j + r) * (D + q) ≤ M * (D + q) + (j + r) * s := by
    omega
  nlinarith only [simultaneous hits both, hh]

/-- The two conjugate functions agree on at most D+2q rich sites.
Using the row bound as well gives M(A-D) ≤ j*n - d*D. -/
theorem population {n M A D j r d s q misses : ℕ}
    (hits : M * A + misses + j * s ≤ j * n + M * s)
    (both : M * q + s * r ≤ q * j + (D + q) * r + misses)
    (rows : M * q ≤ q * j + (D + q) * r)
    (deg : d + r = j) (many : j + r ≤ M) (rich : s ≤ D + 2*q) :
    M * A + d * D ≤ M * D + j * n := by
  have hx := Nat.mul_le_mul_left (M - (j + r)) rich
  rw [Nat.sub_mul, Nat.sub_mul] at hx
  have a := Nat.mul_le_mul_right s many
  have b := Nat.mul_le_mul_right (D + 2*q) many
  have hh : M * s + (j + r) * (D + 2*q) ≤ M * (D + 2*q) + (j + r) * s := by
    omega
  nlinarith only [simultaneous hits both, hh, rows, congrArg (· * D) deg]

/-- The surplus E over j(n-D), using both the lifted exceptional
fibres and the lower bound on misses. Here m = M-2j+d, r = j-d,
u = s-D-q and b counts the exceptional labels. The exceptional
contribution d-1 is relaxed to one in each input. -/
theorem lifted {E j m r D q u e b : ℕ}
    (paired : E + e ≤ m * u)
    (incidence : E + j * u ≤ (m + r) * q + e)
    (small : e ≤ b * q)
    (rows : (m + b) * q ≤ D * r) :
    (m + j) * E ≤ (m + r) * (D * r) := by
  have h : (m + j) * E ≤ m * ((m + r) * q) + m * e := by
    nlinarith only [Nat.mul_le_mul_left j paired, Nat.mul_le_mul_left m incidence,
      Nat.zero_le (j * e)]
  have extra : m * e ≤ (m + r) * (b * q) :=
    Nat.mul_le_mul (Nat.le_add_right m r) small
  nlinarith only [h, extra, Nat.mul_le_mul_left (m + r) rows]

#print axioms lifted
#print axioms simultaneous
#print axioms few_rich
#print axioms population

end ProximityGap.McaConstantCover
