/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic

/-! # The highest total degree in the four-derivative chart

In the part of total degree d, every ordinate factor must supply T U₀.
A derivative factor of index i supplies U_{i-1} or T U_i. The record
below enumerates the two choices by multiplicity. A particular coefficient
of the resulting homogeneous sum has just one nonzero contribution.
-/
set_option autoImplicit false
namespace ProximityGap.ListTopChart
open Finset

/-- Exponents of the four positive slots. -/
structure Exponents where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Exponents.len (b : Exponents) := b.a + b.b + b.c + b.d
def Exponents.wt (b : Exponents) := b.a + 2*b.b + 3*b.c + 4*b.d

/-- The original monomial, number of second choices in each slot and
order taken in the Taylor series of the scalar coefficient. -/
structure Term where
  powers : Exponents
  raised : Exponents
  offset : ℕ
  deriving DecidableEq

def first (b : Exponents) : Term := ⟨b, ⟨0,0,0,0⟩, 0⟩

def Term.allowed (s : Term) (d w : ℕ) : Prop :=
  s.powers.len ≤ d ∧ s.powers.wt ≤ w ∧
  s.raised.a ≤ s.powers.a ∧ s.raised.b ≤ s.powers.b ∧
  s.raised.c ≤ s.powers.c ∧ s.raised.d ≤ s.powers.d

/-- Order in T, then the exponents of U₀ through U₄. -/
def key (d : ℕ) (s : Term) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (d - s.powers.len + s.raised.len + s.offset,
   d - s.powers.len + (s.powers.a - s.raised.a),
   s.raised.a + (s.powers.b - s.raised.b),
   s.raised.b + (s.powers.c - s.raised.c),
   s.raised.c + (s.powers.d - s.raised.d),
   s.raised.d)

/-- At the target exponent, equality of weights forces offset zero.
Maximal length now forces the first choice in every slot. -/
theorem unique {s : Term} {d w : ℕ} {b : Exponents}
    (ok : s.allowed d w) (len : b.len ≤ d) (weight : b.wt = w)
    (maximal : s.offset = 0 → s.powers.wt = w → s.powers.len ≤ b.len)
    (eq : key d s = key d (first b)) :
    s = first b := by
  rcases s with ⟨⟨i,j,k,l⟩,⟨u,v,x,y⟩,t⟩
  rcases b with ⟨b₁,b₂,b₃,b₄⟩
  simp only [Term.allowed, key, first, Exponents.len, Exponents.wt,
    Prod.mk.injEq, Nat.sub_zero, Nat.add_zero, Nat.zero_add] at *
  have zero : t = 0 := by omega
  have bound := maximal zero (by omega)
  have hu : u = 0 := by omega
  have hv : v = 0 := by omega
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  have hi : i = b₁ := by omega
  have hj : j = b₂ := by omega
  have hk : k = b₃ := by omega
  have hl : l = b₄ := by omega
  simp [zero, hu, hv, hx, hy, hi, hj, hk, hl]

variable {F : Type*} [CommRing F]

/-- Taylor coefficient times the four binomial multiplicities. -/
def value (c : Exponents → ℕ → F) (s : Term) : F :=
  c s.powers s.offset * s.powers.a.choose s.raised.a *
    s.powers.b.choose s.raised.b * s.powers.c.choose s.raised.c *
    s.powers.d.choose s.raised.d

/-- The coefficient can be extracted even when several original top
monomials have the same length and weight. No sign condition is needed. -/
theorem extract (S : Finset Term) {d w : ℕ} (c : Exponents → ℕ → F)
    (ok : ∀ s ∈ S, s.allowed d w) (b : Exponents) (hb : first b ∈ S)
    (weight : b.wt = w)
    (maximal : ∀ s ∈ S, s.offset = 0 → s.powers.wt = w →
      c s.powers 0 ≠ 0 → s.powers.len ≤ b.len) :
    (∑ s ∈ S, if key d s = key d (first b) then value c s else 0) = c b 0 := by
  rw [sum_eq_single_of_mem (first b) hb]
  · simp [value, first]
  intro s hs ne
  split
  · rename_i eq
    by_cases zero : c s.powers s.offset = 0
    · simp [value, zero]
    exact (ne (unique (ok s hs) (ok _ hb).1 weight
      (fun ht hw => maximal s hs ht hw (by rw [← ht]; exact zero)) eq)).elim
  · rfl

/-- A surviving full-degree, maximum-weight coefficient guarantees a
nonzero chart term by order d minus its length, even if a longer term
also survives. -/
theorem contact_order (S : Finset Term) {d w : ℕ} (c : Exponents → ℕ → F)
    (ok : ∀ s ∈ S, s.allowed d w) (b : Exponents) (hb : first b ∈ S)
    (closed : ∀ s ∈ S, first s.powers ∈ S)
    (weight : b.wt = w) (nz : c b 0 ≠ 0)
    {g : ℕ} (vanishes : ∀ t ∈ S, (key d t).1 < g →
      (∑ s ∈ S, if key d s = key d t then value c s else 0) = 0) :
    g + b.len ≤ d := by
  classical
  let H := S.filter fun s => s.offset = 0 ∧ s.powers.wt = w ∧ c s.powers 0 ≠ 0
  have mem : first b ∈ H := mem_filter.mpr ⟨hb,rfl,weight,nz⟩
  obtain ⟨z, hz, best⟩ := H.exists_max_image (fun s => s.powers.len) ⟨_,mem⟩
  obtain ⟨hzS, hoff, hw, hne⟩ := mem_filter.mp hz
  have hfirst := closed z hzS
  have le : b.len ≤ z.powers.len := best _ mem
  have len : z.powers.len ≤ d := (ok _ hzS).1
  have h := extract S c ok z.powers hfirst hw fun s hs ht hw' hn =>
    best s (mem_filter.mpr ⟨hs,ht,hw',hn⟩)
  by_contra! bad
  exact hne (h.symm.trans (vanishes _ hfirst (by
    simp only [key, first, Exponents.len, Nat.add_zero]
    unfold Exponents.len at *
    omega)))

#print axioms extract
#print axioms contact_order
end ProximityGap.ListTopChart
