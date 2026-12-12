/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two truncations and the arithmetic of the Taylor profiles

The rank of a Taylor block is the rank of one projection on the kernel of
another. Exchange the projections to compute it using the smaller evaluation
problem. The arithmetic below checks the surplus and the integral form of the
tiered charge. The block ranks are inputs to those arithmetic tests.
-/

namespace ProximityGap.TaylorHilbert

open LinearMap Module

/-- The identity is stated without truncated subtraction. Take f to be the
low U coordinates and g the low V coordinates. -/
theorem swap_rank {F E A B : Type} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B] [Module.Finite F E]
    (f : E →ₗ[F] A) (g : E →ₗ[F] B) :
    finrank F (range (g.domRestrict (ker f))) + finrank F (range f) =
      finrank F (range (f.domRestrict (ker g))) + finrank F (range g) := by
  let e : ker (g.domRestrict (ker f)) ≃ₗ[F] ker (f.domRestrict (ker g)) :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := e.finrank_eq
  have h₁ := (g.domRestrict (ker f)).finrank_range_add_finrank_ker
  have h₂ := (f.domRestrict (ker g)).finrank_range_add_finrank_ker
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := g.finrank_range_add_finrank_ker
  omega

#print axioms swap_rank

def n : Nat := 2^30

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2^128

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sumBelow f i + f i

def stage (k r j : Nat) : Nat := j * (1 + 2*k*(j-1))^r

/-- Numerators after multiplying by (A-k+1)(A-k+2)(A-k+3). -/
def charge (k A v c : Nat) : Nat :=
  (n-k+1)*(n-k+2)*((n-k+3)*sumBelow (fun i => stage k 3 (v-i)) c +
    (A-k+3)*sumBelow (stage k 2) (v+1))

/-- The fast count for the unrestricted third-order slice. -/
def full (l : Nat) := (2*l^3+15*l^2+30*l+25)/72

def below (t l : Nat) : Nat :=
  if l ≤ t+1 then full l
  else if l ≤ 2*t+3 then full l - (full (l-t-1)+full (l-t-2)+full (l-t-3))
  else if l ≤ 3*t then
    full l + full (l-2*t-3)+full (l-2*t-4)+full (l-2*t-5) -
      (full (l-t-1)+full (l-t-2)+full (l-t-3))
  else (t+1)*(t+2)*(t+3)/6

def source (k A m W v c : Nat) : Nat :=
  sumBelow (fun t =>
    (below t (W+1) - if c < t then below (t-c-1) (W+1-3*(c+1)) else 0) *
    (m*A-(k-1)*t)) (v+1)

/-- R is the numerical rank upper bound to be supplied by the geometric
calculation. This test does not assert that the rank is bounded by R. -/
def fits (B den A m W v c R : Nat) : Bool :=
  let k := n/den
  decide (k ≤ A ∧ A ≤ n ∧ (k-1)*v < m*A ∧
    n*R < source k A m W v c ∧ charge k A v c ≤ B*(A-k+1)*(A-k+2)*(A-k+3))

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem bls_half : fits bls 2 728797061 111 62 149 14 28575509 = true := by decide +kernel
theorem bls_quarter : fits bls 4 482404788 104 82 186 19 47614816 = true := by decide +kernel
theorem bls_eighth : fits bls 8 319567176 101 99 238 23 69881927 = true := by decide +kernel
theorem bls_sixteenth : fits bls 16 212807565 99 117 309 25 98733800 = true := by decide +kernel
theorem big_half : fits (2^127) 2 728750990 113 63 152 14 30902117 = true := by decide +kernel
theorem big_quarter : fits (2^127) 4 482382363 107 84 191 19 53833548 = true := by decide +kernel
theorem big_eighth : fits (2^127) 8 319497470 103 101 244 23 76643914 = true := by decide +kernel
theorem big_sixteenth :
    fits (2^127) 16 212641992 99 118 311 27 102477328 = true := by decide +kernel

#print axioms bls_half
#print axioms bls_quarter
#print axioms bls_eighth
#print axioms bls_sixteenth
#print axioms big_half
#print axioms big_quarter
#print axioms big_eighth
#print axioms big_sixteenth

end ProximityGap.TaylorHilbert
