/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Std

/-!
# Affine jet weights and the singular-intersection list budget

In an order-three Taylor step h, all previous high coefficients together
use at most 2h-2 copies of the initial separant in their denominators.
These lemmas prove the exponent and weighted-degree accounting. The
numeric tests below take the geometric rank and support size as inputs.
-/

namespace ProximityGap.WeightedSeparantBudget

def exponent (a : Nat) := 2*a-1

/-- Every term other than the linear occurrence of the unknown coefficient
uses a list of high coefficients indexed by smaller positive offsets. -/
theorem denominator (h : Nat) (l : List Nat) (hs : l.sum ≤ h) (hl : ∀ a ∈ l, 0 < a ∧ a < h) :
    (l.map exponent).sum ≤ 2*h-2 := by
  have one (x : Nat) (xs : List Nat) (hx : 0 < x) :
      ((x::xs).map exponent).sum + 1 ≤ 2*(x::xs).sum := by
    have general (ys : List Nat) : (ys.map exponent).sum ≤ 2*ys.sum := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons,exponent]
        omega
    have := general xs
    simp only [List.map_cons,List.sum_cons,exponent]
    omega
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp
  · have := hl x (by simp)
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,exponent]
    omega
  · have hx := (hl x (by simp)).1
    have hy := (hl y (by simp)).1
    have := one y ys hy
    rw [List.sum_cons] at hs
    rw [List.map_cons,List.sum_cons]
    unfold exponent at *
    omega

/-- Weight after clearing to exponent 2h-2, followed by division by one
more separant. Here J = w + δ and w is the weight of the highest jet. -/
theorem step_weight (w δ b h i d : Nat) (hh : 0 < h) (hi : i ≤ h) (hd : d ≤ 2*h-2) :
    w+δ+i*b+d*δ+(2*h-2-d)*δ ≤ w+h*b+exponent h*δ := by
  have h₁ := Nat.mul_le_mul_right b hi
  have h₂ := congrArg (fun x => x*δ) (show 1+d+(2*h-2-d) = exponent h by
    unfold exponent
    omega)
  simp only [Nat.add_mul,Nat.one_mul] at h₂
  omega

/-- Comparison after clearing the three incidence denominators and
multiplying by the size of a generic fibre of the power map. -/
def fits (B den A v W b R N : Nat) : Bool :=
  let n := 2^30
  let k := n/den
  let w := 10+3*b
  let J := 10*v+b*W
  let D := w+k*b+2*k*(J-w)
  let M := 10*(10+b)*(10+2*b)*w
  let low := v*(v+1)*(1+2*k*(v-1))^2
  decide (k ≤ A ∧ A ≤ n ∧ w ≤ J ∧ n*R < N ∧
    (J*D^3+v*J^2*D^2+M*low)*(n-k+1)*(n-k+2)*(n-k+3) ≤
      B*M*(A-k+1)*(A-k+2)*(A-k+3))

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2^128

theorem bls_2 :
    fits bls 2 727003249 499 213 47 11652708492 12512000490017433735 = true := by
  decide +kernel

theorem bls_4 :
    fits bls 4 480366707 650 291 44 24033128228 25805374945201298860 = true := by
  decide +kernel

theorem bls_8 :
    fits bls 8 317884145 930 379 50 56114417545 60252397093628436048 = true := by
  decide +kernel

theorem bls_16 :
    fits bls 16 211818304 1366 483 61 131818826541 141539388415694843922 = true := by
  decide +kernel

theorem big_2 :
    fits (2^127) 2 726979832 509 219 46 13158458848 14128787633614543389 = true := by
  decide +kernel

theorem big_4 :
    fits (2^127) 4 480338724 667 298 44 27082739659 29079870308615697450 = true := by
  decide +kernel

theorem big_8 :
    fits (2^127) 8 317862098 951 389 50 63332510401 68002765636737242545 = true := by
  decide +kernel

theorem big_16 :
    fits (2^127) 16 211802240 1401 495 61 149113670919 160109586557181983676 = true := by
  decide +kernel

#print axioms denominator
#print axioms step_weight
#print axioms bls_2
#print axioms bls_4
#print axioms bls_8
#print axioms bls_16
#print axioms big_2
#print axioms big_4
#print axioms big_8
#print axioms big_16

end ProximityGap.WeightedSeparantBudget
