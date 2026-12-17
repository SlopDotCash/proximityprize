/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Local algebra for exact marked agreements

The three-colour multiplication, origin normalization, signed addition
chain and final two-label step in mca-exact-supports.md. The incidence
design and the realization by locator polynomials are separate inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaExactSupports

variable {K : Type*} [Field K]

/-- In a chart common to the three labels, eliminate both local translations. -/
theorem triple {a b h x y z r s t : K} (hb : b ≠ 0)
    (hx : a + b*r = h*x) (hy : a + b*s = h*y) (hz : a + b*t = h*z) :
    (y-z)*r + (z-x)*s + (x-y)*t = 0 := by
  apply (mul_eq_zero.mp (show b * ((y-z)*r + (z-x)*s + (x-y)*t) = 0 by
    linear_combination (y-z)*hx + (z-x)*hy + (x-y)*hz)).resolve_left hb

/-- Two independent covectors force a pair of values, including when one
of the covectors represents the projective point at infinity. -/
theorem two_labels {a b c d u v x y : K} (h : a*d-b*c ≠ 0)
    (h₁ : a*u+b*v = a*x+b*y) (h₂ : c*u+d*v = c*x+d*y) : u = x ∧ v = y := by
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a*d-b*c)*(u-x) = 0 by
      linear_combination d*h₁ - b*h₂)).resolve_left h)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a*d-b*c)*(v-y) = 0 by
      linear_combination a*h₂ - c*h₁)).resolve_left h)

/-- A lone exceptional colour in a collapsed triple has to annihilate the
common direction. The coefficient h is the common locator at this site. -/
theorem exceptional {h x z u : K} (hh : h ≠ 0) (hx : x ≠ z)
    (hu : h*x*u = h*z*u) : u = 0 := by
  exact (mul_eq_zero.mp (show (h*(x-z))*u = 0 by
    linear_combination hu)).resolve_left (mul_ne_zero hh (sub_ne_zero.mpr hx))

theorem origin {a b c x y z : K} (h : a+b+c = 0) (h₀ : x+y+z = 0) :
    (a-x)+(b-y)+(c-z) = 0 := by
  linear_combination h - h₀

/-- The six oriented unit triples after origin subtraction. -/
theorem units {a b c x y z : K}
    (hay : a+y = 0) (haz : a+z = 0) (hbx : b+x = 0)
    (hbz : b+z = 0) (hcx : c+x = 0) (hcy : c+y = 0) :
    b = a ∧ c = a ∧ x = -a ∧ y = -a ∧ z = -a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hbz - haz
  · linear_combination hcy - hay
  · linear_combination hbx - hbz + haz
  · linear_combination hay
  · linear_combination haz

/-- Three permutations at each signed doubling step. -/
theorem powers {N : ℕ} {a b c : ℕ → K} {d : K}
    (ha : a 0 = d) (hb : b 0 = d) (hc : c 0 = d)
    (steps : ∀ i < N, a (i+1) + b i + c i = 0 ∧
      a i + b (i+1) + c i = 0 ∧ a i + b i + c (i+1) = 0)
    (i : ℕ) (hi : i ≤ N) :
    a i = (-2)^i * d ∧ b i = (-2)^i * d ∧ c i = (-2)^i * d := by
  induction i with
  | zero => simp [ha, hb, hc]
  | succ j ih =>
    obtain ⟨hu, hv, hw⟩ := ih (by omega)
    obtain ⟨hs, ht, hr⟩ := steps j (by omega)
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hs - hv - hw
    · linear_combination ht - hu - hw
    · linear_combination hr - hu - hv

/-- Each pair of remaining additions advances the integer accumulator by
the difference of the two inputs. -/
theorem accumulator {N : ℕ} {r s P Q : ℕ → K} {L : ℕ → ℤ} {d : K}
    (h₀ : r 0 = (L 0 : K)*d)
    (step : ∀ i < N, r i + P i + s i = 0 ∧ s i + Q i + r (i+1) = 0 ∧
      P i - Q i = ((L (i+1) : K) - (L i : K))*d) :
    r N = (L N : K)*d := by
  induction N with
  | zero => exact h₀
  | succ i ih =>
    obtain ⟨h, g, f⟩ := step i (Nat.lt_succ_self i)
    have prev := ih (fun j hj => step j (by omega))
    linear_combination g - h + f + prev

theorem close {p : ℕ} {d : K} (hd : d ≠ 0)
    (h : 0 = ((-(p : ℤ) : ℤ) : K)*d) : (p : K) = 0 := by
  have he := (mul_eq_zero.mp h.symm).resolve_right hd
  simpa using he

/-- The common zero set meets the two reserved fibres. All other reserved
sites are active and each auxiliary name uses four tests. -/
theorem counts :
    let m := 2^22
    let g := 2452
    let z := m - 1389 + 1388
    z + 127*m = 2^29 - 1 ∧
    253*m + z + 3419*g + 2448 + 2773 = 2^30 ∧
    131*m + z + 2448 + 4 = 2^30 - 520091245 ∧
    131*m + z + g = 2^30 - 520091245 ∧
    1709*g + 2448 + 1388 = m ∧ 1710*g + 1384 = m ∧
    904*3 + 452*2 + 352*8 + 2*3 + 7*2 = 1613*4 := by
  decide

theorem margin :
    let M := 90140802657788561460829600967711568
    let p := 52435875175126190479447740508185965837690552500527637822603658699938581184513
    1710*M - M/2 - 3419*2000708054028772179968 =
      p / 2^128 + 514521524048967629323955318090419 ∧
    (M+109)*(3419*(M+109) + 1613 + 2773*(M+109)) < p := by
  decide

#print axioms triple
#print axioms two_labels
#print axioms exceptional
#print axioms origin
#print axioms units
#print axioms powers
#print axioms accumulator
#print axioms close
#print axioms counts
#print axioms margin

end ProximityGap.McaExactSupports
