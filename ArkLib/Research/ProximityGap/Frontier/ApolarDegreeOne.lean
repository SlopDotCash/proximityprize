/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra

/-! # Numerical and local order constraints for a degree-one syndrome section

These lemmas start with intersection lengths and local orders. The passage
from apolar locators to those data is in the degree-one note.
-/
set_option autoImplicit false
namespace ProximityGap.ApolarDegreeOne

/-- At `e = 3*l+1`, an overrun in the cubic bound forces the length of
the zero scheme of the syndrome section to be exactly one. -/
theorem one_zero {l r u M : ℕ} (hl : 2 ≤ l) (hr : r ≤ 3 * l + 1)
    (hdegree : (2 * (3 * l + 1 - r) + 3) * u ≤ r) (hcubic : M ≤ 3 * (u + 1)) (hm : 3 * l + 3 ≤ M) :
    u = l ∧ r = 3 * l + 1 ∧ M = 3 * l + 3 ∧ r - (2 * (3 * l + 1 - r) + 3) * u = 1 := by
  have hu : l ≤ u := by omega
  have h3 : 3*u ≤ r :=
    le_trans (Nat.mul_le_mul_right u (show 3 ≤ 2*(3*l+1-r)+3 by omega)) hdegree
  have he : r = 3*l+1 := by
    by_contra h
    have h5 : 5*u ≤ r :=
      le_trans (Nat.mul_le_mul_right u (show 5 ≤ 2*(3*l+1-r)+3 by omega)) hdegree
    omega
  rw [he, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  omega

/-- At a simple zero of `W`, let `i,j` be the parameter and coordinate
orders. The two squarefree divisors contribute indicators `σ,δ`.
The identity `W^3 K = S B` and divisibility of `B` by `W^2` force
a higher coordinate multiplicity in `B` than in `K`. -/
theorem excess {i j σ δ β : ℕ} (hreg : i = 1 ∨ j = 1) (hσ : σ ≤ 1) (hδ : δ ≤ 1)
    (hdiv : 2 ≤ β * j) (heq : 3 + δ * j = σ * i + β * j) : δ < β := by
  by_contra! h
  have hb : β = 1 := by
    by_contra hh
    have hz : β = 0 := by omega
    rw [hz, Nat.zero_mul] at hdiv
    omega
  have hd : δ = 1 := by omega
  rw [hb, Nat.one_mul] at hdiv
  have hi : i = 1 := by omega
  rw [hb, hd, hi, Nat.one_mul, Nat.mul_one] at heq
  omega

/-- The coordinate fiber has length `l`. If the order `j` accounts
for less than this length, another point in the fiber gives `β ≤ δ`.
Only the marked double fiber and unmarked triple fiber survive. -/
theorem alternatives {i j l σ δ β : ℕ} (hl : 2 ≤ l)
    (hreg : i = 1 ∨ j = 1) (hσ : σ ≤ 1) (hδ : δ ≤ 1)
    (hdiv : 2 ≤ β * j) (heq : 3 + δ * j = σ * i + β * j)
    (hj : j ≤ l) (hother : j < l → β ≤ δ) :
    j = l ∧ i = 1 ∧ β = δ + 1 ∧ ((l = 2 ∧ σ = 1) ∨ (l = 3 ∧ σ = 0)) := by
  have h := excess hreg hσ hδ hdiv heq
  have hjl : j = l := by omega
  have hi : i = 1 := by omega
  rw [hi, Nat.mul_one] at heq
  have hb : β = δ + 1 := by
    by_contra hne
    have ht := Nat.mul_le_mul_right j (show δ + 2 ≤ β by omega)
    rw [Nat.add_mul] at ht
    omega
  rw [hb, Nat.add_mul, Nat.one_mul] at heq
  omega

/-- The earlier steps of the cubic curve are below the spike bound. -/
theorem interior {t s : ℕ} (ht : 2 ≤ t) (hs : 5 ≤ s) :
    3*(1+t/s) ≤ t+1 := by
  have h : t/s ≤ t/5 := Nat.div_le_div_left hs (by decide)
  omega

#print axioms one_zero
#print axioms alternatives
#print axioms interior

end ProximityGap.ApolarDegreeOne
