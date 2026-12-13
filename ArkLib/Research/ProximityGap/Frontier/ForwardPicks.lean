/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticForward

/-! # Inverting all six exponents of a forward term

The upper choices in the four binomial expansions and the two
Taylor powers are determined by a target monomial, even at the
boundary with zero exponents.
-/
set_option autoImplicit false
namespace ProximityGap.GradedChart
open TraceBands TraceBands.Forward

abbrev Picks := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def admissible (f : Key) (b : Picks) : Prop :=
  b.2.2.1 ≤ f.i ∧ b.2.2.2.1 ≤ f.j ∧ b.2.2.2.2.1 ≤ f.a ∧ b.2.2.2.2.2 ≤ f.r

def output (f : Key) : Picks → Picks
  | (u,j,i,l,a,r) =>
    (u+j+i+l+a+r, j+(f.i-i), i+(f.j-l), l+(f.a-a), a+(f.r-r), r)

def chosen (f k : Key) (q d : ℕ) : Picks :=
  let x := k.a + k.r - f.r
  let y := k.j + x - f.a
  let z := k.i + y - f.j
  (q + wt f - (d + len k + wt k), d + len k - len f, z, y, x, k.r)

def fits (f k : Key) : Prop :=
  let x := k.a + k.r - f.r
  let y := k.j + x - f.a
  let z := k.i + y - f.j
  k.r ≤ f.r ∧ f.r ≤ k.a + k.r ∧ x ≤ f.a ∧ f.a ≤ k.j + x ∧
    y ≤ f.j ∧ f.j ≤ k.i + y ∧ z ≤ f.i

def price (f : Key) : Picks → ℕ
  | (_,_,i,l,a,r) => f.r.choose r * f.a.choose a * f.j.choose l * f.i.choose i

def reaches (f k : Key) (q d : ℕ) : Prop :=
  len f ≤ d + len k ∧ d + len k + wt k ≤ q + wt f

theorem invert {f k : Key} {q d : ℕ} {b : Picks}
    (h : admissible f b) (he : output f b = (q,d,k.i,k.j,k.a,k.r)) :
    b = chosen f k q d ∧ fits f k ∧ reaches f k q d := by
  rcases b with ⟨u,j,i,l,a,r⟩
  simp only [admissible,output,chosen,Prod.mk.injEq,fits,reaches,wt,len] at *
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩

theorem chosen_valid {f k : Key} {q d : ℕ} (h : fits f k) (h' : reaches f k q d) :
    admissible f (chosen f k q d) ∧ output f (chosen f k q d) = (q,d,k.i,k.j,k.a,k.r) := by
  simp only [admissible,output,chosen,Prod.mk.injEq,fits,reaches,wt,len] at *
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,
    by omega,by omega,by omega,by omega,by omega,True.intro⟩

theorem ways_eq (f k : Key) (q d : ℕ) (h : fits f k) :
    ways k f = price f (chosen f k q d) := by
  simp only [ways,price,chosen]
  exact ite_eq_left h

theorem ways_zero (f k : Key) (h : ¬ fits f k) : ways k f = 0 := by
  unfold ways
  exact ite_eq_right h

#print axioms invert
#print axioms chosen_valid
end ProximityGap.GradedChart
