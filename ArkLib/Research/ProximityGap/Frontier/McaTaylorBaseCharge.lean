/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Taylor numerators at the regular MCA base locus

The linear case uses generators S, R, A, B. The quadratic case uses
S, F₀, T₀, Q₀ after adjoining u. This proves the filtration shift and
the resulting numerator estimate for either system. The geometric
degree argument is in `docs/research/proximity-gap/mca-taylor-base-charge.md`.
-/

set_option autoImplicit false

namespace ProximityGap.McaTaylorBaseCharge

variable {K : Type*} [CommRing K]

/-- The multiplicative filtration generated in weights three, two, one and one. -/
inductive Weight (S R A B : K) : ℕ → K → Prop
  | coeff (x : K) : Weight S R A B 0 x
  | first : Weight S R A B 3 S
  | second : Weight S R A B 2 R
  | third : Weight S R A B 1 A
  | fourth : Weight S R A B 1 B
  | lower {i j x} : i ≤ j → Weight S R A B j x → Weight S R A B i x
  | sub {i x y} : Weight S R A B i x → Weight S R A B i y → Weight S R A B i (x-y)
  | mul {i j x y} : Weight S R A B i x → Weight S R A B j y → Weight S R A B (i+j) (x*y)

variable {S R A B : K} {V : K → K}

/-- For the quadratic generator F₀ use the coefficient T₀ + Q₀ in the second rule. -/
structure Rules (S R A B : K) (V : K → K) : Prop where
  sub : ∀ x y, V (x-y) = V x - V y
  mul : ∀ x y, V (x*y) = V x*y + x*V y
  coeff : ∀ x, ∃ y z, V x = S*y - R*z
  first : V S = S*A
  second : ∃ x y, V R = S*x - R*y ∧ Weight S R A B 1 y

private theorem coefficient (rules : Rules S R A B V) (x : K) : Weight S R A B 2 (V x) := by
  obtain ⟨y,z,h⟩ := rules.coeff x
  rw [h]
  exact .sub (.lower (by decide : 2 ≤ 3) (.mul .first (.coeff y))) (.mul .second (.coeff z))

/-- Every application of V raises the vanishing filtration by one or more. -/
theorem raises (rules : Rules S R A B V) {i : ℕ} {x : K}
    (hx : Weight S R A B i x) : Weight S R A B (i+1) (V x) := by
  induction hx with
  | coeff x => exact .lower (by decide : 1 ≤ 2) (coefficient rules x)
  | first => rw [rules.first]; exact .mul .first .third
  | second =>
    obtain ⟨x,y,h,hy⟩ := rules.second
    rw [h]
    exact .sub (.mul (i := 3) (j := 0) .first (.coeff x)) (.mul .second hy)
  | third => exact coefficient rules _
  | fourth => exact coefficient rules _
  | lower h _ ih => exact .lower (Nat.add_le_add_right h 1) ih
  | sub _ _ ihx ihy => rw [rules.sub]; exact .sub ihx ihy
  | @mul i j x y hx hy ihx ihy =>
    rw [rules.mul, show V x*y + x*V y = V x*y - x*(-V y) by ring]
    have hneg : Weight S R A B (j+1) (-V y) := by
      simpa using Weight.mul (Weight.coeff (-1 : K)) ihy
    exact .sub (.lower (by omega : i+j+1 ≤ i+1+j) (.mul ihx hy))
      (.mul (i := i) (j := j+1) hx hneg)

/-- The quadratic second rule follows from V(F₀) modulo the separant. -/
theorem quadratic_second (x : K) (h : V R = S * x - (A + B) * R) :
    ∃ y z, V R = S*y - R*z ∧ Weight S R A B 1 z := by
  refine ⟨x, A+B, h.trans (by ring), ?_⟩
  have hb : Weight S R A B 1 (-B) := by
    have hb₀ : Weight S R A B 1 B := .fourth
    simpa using Weight.mul (Weight.coeff (-1 : K)) hb₀
  simpa using Weight.sub Weight.third hb

/-- The first numerator has weight two by the coefficient rule. -/
theorem numerator (rules : Rules S R A B V) (N : ℕ → K)
    (step : ∀ i : ℕ, N (i+1) = V (N i) - (i : K)*A*N i) (i : ℕ) :
    Weight S R A B (i+2) (N (i+1)) := by
  induction i with
  | zero =>
    simpa [step 0] using coefficient rules (N 0)
  | succ i ih =>
    rw [step (i+1)]
    exact .sub (raises rules ih)
      (.lower (by omega : i+1+2 ≤ 0+1+(i+2)) (.mul (.mul (.coeff _) .third) ih))

/-- The multiplier q keeps the scalar coordinates in the required vanishing order
for k a power of two, where k is nonzero modulo three. -/
theorem persistence_order (k a : ℕ) (ha : 1 ≤ a) (hk : k % 3 ≠ 0) :
    k - a - 1 ≤ 3 * ((k-3+2)/3) := by omega

/-- Clear denominators for T = t/b and J = j/c. -/
def price (k a t b j c : ℕ) : ℕ :=
  (6*c*(k+2)^4*t - b*(k-a-1)^4*j + (6*b*c-1)) / (6*b*c)

/-- Arithmetic at the three proposed shapes, given their normalized mixed volumes. -/
theorem charge :
    price (2^27) 1 3573025 8 4386521 8 = 115282718335872448338277821101482534223 ∧
    price (2^26) 2 524715875 72 250680410 27 = 116427353016181800195975831607471290029 ∧
    price (2^26) 2 522365035 72 249557324 27 = 115905731404308491931513742811125910829 := by
  decide

end ProximityGap.McaTaylorBaseCharge
