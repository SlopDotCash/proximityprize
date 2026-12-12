/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Ramification away from a small set of target values

The geometric hypotheses come from half-branch-escape.md. These lemmas check
the local coefficient identities and the counting steps after interpolation.
-/

set_option autoImplicit false

namespace ProximityGap.HalfBranchEscape

/-- Adding a multiple of the diagonal preserves the diagonal restriction. -/
theorem lift {K : Type*} [CommRing K] (z w r a G A P k : K) :
    (z-r)*G + z*k*(a-r)*P^2 - w*((z-r)*A+k*(a-r)*P^2) =
      (z-r)*(G-w*A)+(z-w)*k*(a-r)*P^2 := by ring

/-- The term of order e cancels at the tuned value, for every moving value r. -/
theorem tune {K : Type*} [CommRing K] (e r a D A P k : K)
    (h : (e-1)*D+2*e*(A+k*P^2) = 0) :
    (e-1)*((a-r)*D)+2*e*((a-r)*A+k*(a-r)*P^2) = 0 := by
  calc
    _ = (a-r)*((e-1)*D+2*e*(A+k*P^2)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- Specializing the moving parameter at any other root detects a nonzero slope. -/
theorem other {K : Type*} [Field K] (e a b D A P k : K)
    (he : 2*e ≠ 0) (hab : a ≠ b) (hp : P ≠ 0) (hk : k ≠ 0) :
    (e-1)*((b-b)*D)+2*e*((b-b)*A+k*(a-b)*P^2) ≠ 0 := by
  rw [sub_self, zero_mul, zero_mul, mul_zero, zero_add, zero_add]
  exact mul_ne_zero he (mul_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hab)) (pow_ne_zero 2 hp))

/-- Three exceptional fibers cannot all have few sites of index below four.
The other sites in those fibers cost at least four units of degree apiece. -/
theorem no_identity {d small large : ℕ} (hd : d = 268435455)
    (hsmall : small ≤ 3 * (3*2 + 2 + 5 + 2))
    (hdeg : small + 4*large ≤ 3*d)
    (hram : 3*d ≤ (2*d-2) + (small+large)) : False := by omega

/-- Common zero budget for the degree-six lift. R and u count weight
and distinct off-grid critical sites outside the triple. -/
theorem three {d ρ δ c R u : ℕ} (hd : d = 268435455) (hρ : ρ ≤ 2)
    (hδ : δ ≤ 1) (hR : R ≤ 2*d-2) (hu : u ≤ R) (hc : u ≤ c)
    (h : 9*d+(d-δ)+(2*d-2-R)+(c-u) ≤ 6*d+(5*d+4+c)+ρ) :
    d ≤ 6 + ρ + δ + R + u ∧ 134217723 ≤ R := by omega

/-- The degree-seven lift buys one additional order at each of N sites. -/
theorem seven {d ρ δ c R u N : ℕ} (hd : 2 ≤ d) (hδ : δ ≤ 1)
    (hR : R ≤ 2*d-2) (hu : u ≤ R) (hc : u ≤ c)
    (h : 9*d+(d-δ)+(2*d-2-R)+(c-u)+N ≤ 7*d+(5*d+4+c)+ρ) :
    N ≤ 6 + ρ + δ + R + u := by omega

/-- Sum the four leave-one-out estimates. Lost distinct sites include
the excess over index two and the critical sites on the grid or boundary. -/
theorem excess {d b c R u E G : ℕ} (hd : 2 ≤ d) (hu : u ≤ R)
    (hsum : 4*d ≤ 4*b + (2*d-2) + c + 3*(R+u))
    (hlost : c + E + G ≤ 2*d-2) :
    E + G + 4 ≤ 4*b + 6*R := by omega

/-- E counts excess, G the grid and boundary critical sites inside,
and N the other index-two sites inside. -/
theorem escape {d b R u E G N : ℕ} (hd : 2 ≤ d) (hu : u ≤ R)
    (hlost : E + G + 4 ≤ 4*b + 6*R)
    (hindex : N ≤ 4*(b + R + u))
    (hweight : 2*d-2 ≤ R + N + G + 2*E) :
    2*d+6 ≤ 21*R + 12*b := by omega

/-- Integer rounding for the three permitted markings. -/
theorem endpoint {ρ δ R S : ℕ} (hρ : 1 ≤ ρ ∧ ρ ≤ 2) (hδ : δ ≤ 1)
    (h3 : 268435455 ≤ 6 + ρ + δ + 2*S)
    (h4 : 2*268435455+6 ≤ 21*R + 12*(6+ρ+δ)) :
    25565277 ≤ R ∧ 134217723 ≤ S ∧
      (δ = 0 → 25565278 ≤ R ∧ 134217724 ≤ S) := by omega

#print axioms lift
#print axioms tune
#print axioms other
#print axioms no_identity
#print axioms three
#print axioms seven
#print axioms excess
#print axioms escape
#print axioms endpoint

end ProximityGap.HalfBranchEscape
