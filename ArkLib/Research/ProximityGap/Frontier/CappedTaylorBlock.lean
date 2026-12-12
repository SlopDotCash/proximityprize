/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# A smaller spanning set for one block of third-order interpolation

Work in the ring truncated at T^m. The four successive backward Taylor
remainders, after removing powers of T, give a second set of generators.
This preserves the degree cap on the last jet. The proof expands a single
factor at a time, tracking the contact order and the block label.
-/

namespace ProximityGap.CappedTaylorBlock

open Submodule

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

/-- A target triple is live only if its contact order lies below m. -/
def live (m W z t c p q r : ℕ) : Prop :=
  p+q+r ≤ t ∧ r ≤ c ∧
  W+r ≤ z+t+p+2*q+3*r ∧ W+q+2*r ≤ z+t+p+2*q+3*r+c ∧
  z+t+p+2*q+3*r < W+m

private def term (T A B C D I J K : R) (s a p q r b d e : ℕ) :=
  T^s * A^a * B^p * C^q * D^r * I^b * J^d * K^e

set_option maxHeartbeats 800000 in
private theorem expand (U : Submodule F R) (T A B C D I J K : R)
    (hi : I = A - T*B) (hj : J = T*C - B) (hk : K = C - T*D)
    {m W z t c : ℕ} (ht : T^m = 0)
    (gen : ∀ p q r, live m W z t c p q r →
      T^(z+t+p+2*q+3*r-W) * A^(t-p-q-r) * B^p * C^q * D^r ∈ U)
    (n s a p q r b d e : ℕ) (hn : b+d+e ≤ n)
    (hdeg : a+p+q+r+b+d+e = t) (hcap : r+e ≤ c)
    (hord : s+W = z+t+p+2*q+3*r+d+2*e)
    (hs : r ≤ s) (hc : q+2*r+e ≤ s+c) :
    term T A B C D I J K s a p q r b d e ∈ U := by
  induction n generalizing s a p q r b d e with
  | zero =>
    have hb : b = 0 := by omega
    have hd : d = 0 := by omega
    have he : e = 0 := by omega
    subst b d e
    by_cases hm : s < m
    · have h := gen p q r (by unfold live; omega)
      rw [show z+t+p+2*q+3*r-W = s by omega, show t-p-q-r = a by omega] at h
      simpa [term] using h
    · have hzero : T^s = 0 := pow_eq_zero_of_le (by omega : m ≤ s) ht
      simp [term,hzero]
  | succ n ih =>
    cases b with
    | succ b =>
      have h₁ := ih s (a+1) p q r b d e (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have h₂ := ih (s+1) a (p+1) q r b d e (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      convert U.sub_mem h₁ h₂ using 1
      unfold term
      simp only [hi,pow_succ]
      ring
    | zero =>
      cases d with
      | succ d =>
        have h₁ := ih (s+1) a p (q+1) r 0 d e (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        have h₂ := ih s a (p+1) q r 0 d e (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        convert U.sub_mem h₁ h₂ using 1
        unfold term
        simp only [hj,pow_succ]
        ring
      | zero =>
        cases e with
        | zero => exact ih s a p q r 0 0 0 (by omega) hdeg hcap hord hs hc
        | succ e =>
          have h₁ := ih s a p (q+1) r 0 0 e (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          have h₂ := ih (s+1) a p q (r+1) 0 0 e (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          convert U.sub_mem h₁ h₂ using 1
          unfold term
          simp only [hk,pow_succ]
          ring

/-- Every eligible Taylor column belongs to any subspace containing the
live generators. The error variable E here includes its three powers of T
through the last summand T^4 * E of the substituted value. -/
theorem column_mem (U : Submodule F R) (T I J K E : R)
    {m W z t c : ℕ} (ht : T^m = 0)
    (gen : ∀ p q r, live m W z t c p q r →
      T^(z+t+p+2*q+3*r-W) * (I-T*J+T^2*K+T^3*E)^(t-p-q-r) *
        (-J+T*K+T^2*E)^p * (K+T*E)^q * E^r ∈ U)
    (x a b d e : ℕ) (hdeg : a+b+d+e = t) (hcap : e ≤ c)
    (hblock : x+W = z+b+2*d+3*e) :
    T^x * (T*I-T^2*J+T^3*K+T^4*E)^a * I^b * J^d * K^e ∈ U := by
  have h := expand U T (I-T*J+T^2*K+T^3*E) (-J+T*K+T^2*E) (K+T*E) E I J K
    (by ring) (by ring) (by ring) ht gen (b+d+e) (x+a) a 0 0 0 b d e
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show T*I-T^2*J+T^3*K+T^4*E = T*(I-T*J+T^2*K+T^3*E) by ring, mul_pow]
  simpa [term,pow_add,mul_assoc] using h

#print axioms column_mem

/-- Four triangular replacements for products of jet variables. After
writing U₀ = a, U₁ = a-b, U₂ = c-b and U₃ = c-d, the right sides
have minimum weights 2,3,4,3 when a,b,c,d have weights 0,1,2,3.
The identities hold in every characteristic. -/
theorem triangular (a b c d : R) :
    let u := a
    let v := a-b
    let w := c-b
    let z := c-d
    u*v - v^2 + u*w = a*c-b^2 ∧
    u*v - v^2 + v*w - u*z = a*d-b*c ∧
    u*w - v*w + w^2 + u*z - v*z = c^2-b*d ∧
    u*v^3 - v^4 + u*v^2*w + u^2*w^2 - u^2*v*z =
      2*a*b^3 - 3*a^2*b*c + a^3*d - b^4 + a*b^2*c + a^2*c^2 - a^2*b*d := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

#print axioms triangular

end ProximityGap.CappedTaylorBlock
