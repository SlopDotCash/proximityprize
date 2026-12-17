/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Enlarged radial layers in the half-rate MCA comparison

Checks the local interval arithmetic, multiplication bounds and plane
component accounting in mca-block-intersection.md. The interpolation and
surface arguments, including the inputs to the numerical checks, are written.
-/

set_option autoImplicit false
namespace ProximityGap.McaBlockIntersection
open Finset Module

/-- A layer of total degree at most d gains no extra dimensions. -/
theorem low {q d h u : ℕ} (hd : q-h ≤ d) (hu : u ≤ d) :
    min (u+1) (q-d) = min (u+1-(u-h)) (q-d) := by omega

/-- The sum of the two interval images fills the truncated ring. The
dimension formula for the intersection then gives the excess over the
image of the common exponents. -/
theorem excess {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B O : Submodule K V) (d x h n : ℕ)
    (hn : n ≤ h) (hx : x ≤ h)
    (ha : finrank K A = min n (d+x+1)) (hb : finrank K B = min n (h+1-x))
    (ho : finrank K O = min n (min (d+1) (h+1-x)))
    (hab : finrank K (A ⊔ B : Submodule K V) = n) :
    finrank K (A ⊓ B : Submodule K V) =
      finrank K O + (min x (n-d-1) - (x-(h+1-n))) := by
  have eqn := A.finrank_sup_add_finrank_inf_eq B
  rw [hab, ha, hb] at eqn
  rw [ho]
  omega

/-- The excess in a block is the number of points on a diagonal of
the rectangle, with one index starting at one and the other at zero. -/
theorem diagonal (L S x : ℕ) :
    #(((Ioc 0 L) ×ˢ range S).filter (fun p => p.1+p.2 = x)) =
      min x L - (x-S) := by
  rw [← Nat.card_Ioc]
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨i,k⟩ hp
    simp only [mem_filter, mem_product, mem_Ioc, mem_range] at hp ⊢
    omega
  · rintro ⟨i,k⟩ hp ⟨j,l⟩ hq he
    simp only [mem_filter] at hp hq
    change i = j at he
    have h₁ : i+k = x := hp.2
    have h₂ : j+l = x := hq.2
    rw [he, show k = l by omega]
  · intro i hi
    refine ⟨(i,x-i), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Ioc, mem_range] at hi ⊢
    omega

/-- Summing the block excess over the entire derivative cap. -/
theorem rectangle (n h d : ℕ) (hn : n ≤ h) :
    (∑ x ∈ Ioc 0 h, (min x (n-d-1) - (x-(h+1-n)))) = (n-d-1)*(h+1-n) := by
  have hm : (↑((Ioc 0 (n-d-1)) ×ˢ range (h+1-n)) : Set (ℕ × ℕ)).MapsTo
      (fun p => p.1+p.2) (Ioc 0 h) := by
    rintro ⟨i,k⟩ hi
    simp only [mem_coe, mem_product, mem_Ioc, mem_range] at hi ⊢
    omega
  have hsum := card_eq_sum_card_fiberwise hm
  simp only [diagonal, card_product, Nat.card_Ioc, tsub_zero, card_range] at hsum
  exact hsum.symm

/-- Bounds on the second lift under multiplication by a factor term
of exponents (a,b) at layer t. -/
theorem product_interval {x h a b t l : ℕ} (ha : a ≤ t) (hb : b ≤ 1)
    (hl : x ≤ l) (hu : l+1 ≤ h) :
    x+a+b-t ≤ l+b ∧ l+b ≤ h := by omega

/-- The leading radial layer is the only one that can require another
coefficient of precision. Its vanishing at V = 1 supplies that order. -/
theorem precision {q h d m t : ℕ} (hm : m < q-h) (ht : m ≤ t)
    (hd : q-(m+1)-(h-1) ≤ d) (hh : 0 < h) :
    q-h ≤ d+t ∧ q-(d+t) ≤ q-(m+1)-d + (if t=m then 1 else 0) := by
  split <;> omega

/-- The quartic gives a weighted order bound from the center and discriminant. -/
theorem quartic {o n disc rho w : ℤ}
    (localSum : 11*o + 17*n ≤ 44*n + 2*disc + rho)
    (hdisc : disc + 9*n ≤ 6*w) (hrho : rho + 8*n ≤ 4*w) :
    11*o ≤ n+16*w := by omega

/-- Combining lines with the remaining value degree. -/
theorem component_bound {m J l L M : ℕ} (hl : l ≤ m)
    (hc : M ≤ l*L + max 5 (10*(m-l))*J) :
    M ≤ m * max L (10*J) + 5*J := by
  have h := Nat.mul_le_mul_right J
    (show max 5 (10*(m-l)) ≤ 5+10*(m-l) by omega)
  have hw := Nat.mul_le_mul_left l (le_max_left L (10*J))
  have ht := Nat.mul_le_mul_left (m-l) (le_max_right L (10*J))
  calc
    M ≤ l*L + (5+10*(m-l))*J := hc.trans (Nat.add_le_add_left h _)
    _ = l*L + (m-l)*(10*J) + 5*J := by ring
    _ ≤ l*max L (10*J) + (m-l)*max L (10*J) + 5*J := by omega
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hl]

/-- Rectangle volume over all layers, with the two exact integer divisions. -/
def extra (q h : ℕ) : ℕ :=
  let a := 2*h-q
  let l := a/2
  (a+1)*l*(l+1)/2 - l*(l+1)*(2*l+1)/3

/-- The input scalar powers lose a further 200 positions. -/
def gain (m : ℕ) : ℕ :=
  let q := 1000+11*m
  (31000001-1015-200)*extra (q-m-1) 1014 - (31000001-1015)*extra q 1015

theorem gains :
    gain 2 = 3936345150360 ∧ gain 3 = 7725913707000 ∧ gain 4 = 11346873778786 ∧
    gain 5 = 14817173828612 ∧ gain 6 = 18124166320190 := by decide

/-- At most one factor is left after successive eliminations in degrees
three and two. The small plane equations, specializations and constant
rows use the remaining terms. -/
def plane (m j : ℕ) : ℕ := m*max 320222025 (10*j) + 5*j

def budget : ℕ :=
  plane 360 541000 + plane 130 1000 + plane 15 600 +
  plane 2050 4600000 + plane 2050 3100000 + plane 6900 31300000 +
  202 * 2^30 + 10600

theorem prices :
    (70177*2^30+99999)/100000 = (753519800 : ℕ) ∧
    2^30+1-753519800 = (320222025 : ℕ) ∧
    budget = 3901247969673 ∧ budget < 2^42 := by decide

theorem tolerance {M p : ℕ} (hp : 2^170 ≤ p) (hm : M ≤ budget) :
    2^128*M < p := by
  have h : M < 2^42 := lt_of_le_of_lt hm prices.2.2.2
  calc
    2^128*M < 2^128*2^42 := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = 2^170 := by decide
    _ ≤ p := hp

/-- Interpolate between the three geometric estimates for arbitrary lengths.
Here all input estimates already include specialization and constant rows. -/
theorem all_lengths {M n : ℕ} (hn : 10 ≤ n)
    (short : n ≤ 1100 → M ≤ 1951713600 + 707*n + 236000*n*n)
    (mid : 1100 ≤ n → n ≤ 9500 →
      M ≤ 159840213600 + 4807*n + max (24500*n*n) (110408010600 + 7102*n))
    (long : M ≤ 2319696713600 + 11707*n) :
    M < 2^28*n := by
  by_cases hs : n ≤ 1100
  · have convex := Nat.mul_le_mul_left (n-10) hs
    have eq : (n-10)*n + 10*n = n*n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    have eq' : (n-10)*1100 + 10*1100 = n*1100 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    have h := short hs
    simp only [mul_assoc] at h
    omega
  have hl : 1100 ≤ n := by omega
  by_cases hm : n ≤ 9500
  · have convex := Nat.mul_le_mul_left (n-1100) hm
    have eq : (n-1100)*n + 1100*n = n*n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hl]
    have eq' : (n-1100)*9500 + 1100*9500 = n*9500 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hl]
    have h := mid hl hm
    simp only [mul_assoc] at h
    omega
  omega

#print axioms all_lengths
#print axioms low
#print axioms excess
#print axioms diagonal
#print axioms rectangle
#print axioms product_interval
#print axioms precision
#print axioms quartic
#print axioms component_bound
#print axioms gains
#print axioms prices
#print axioms tolerance

end ProximityGap.McaBlockIntersection
