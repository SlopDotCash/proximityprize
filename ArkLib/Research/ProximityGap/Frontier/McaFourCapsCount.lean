/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-! # Exact finite counts for the fourth cap

Starting from the finite set of six-variable monomials, this proves
the two signed corrections in mca-four-caps.md before taking any limit.
The factor two clears the denominator in the scalar and zeroth-jet count.
-/

set_option autoImplicit false
namespace ProximityGap.McaFourCapsCount
open Finset

/-- The exponents of the zeroth jet and the scalar above a fixed positive-jet degree. -/
def face (x d t : ℤ) : Finset (Sigma fun _ : ℤ => ℤ) :=
  (Icc 0 (d-t)).sigma fun u => Icc 0 (x-t-u)

/-- Twice the number of choices, extended polynomially to all signed degrees. -/
def W (x d t : ℤ) : ℤ := (d-t+1)*(2*x+2-d-t)

theorem face_count {x d t : ℤ} (hd : t ≤ d) (hx : d ≤ x) :
    2 * ((face x d t).card : ℤ) = W x d t := by
  let S := Icc (0 : ℤ) (d-t)
  let f := fun u : ℤ => x-t-u+1
  have count : ((face x d t).card : ℤ) = ∑ u ∈ S, f u := by
    unfold face
    rw [card_sigma, Nat.cast_sum]
    refine sum_congr rfl ?_
    intro u hu
    have h := mem_Icc.mp hu
    change ((Icc 0 (x-t-u)).card : ℤ) = x-t-u+1
    rw [Int.card_Icc_of_le 0 (x-t-u) (by omega), sub_zero]
  have flip : (∑ u ∈ S, f u) = ∑ u ∈ S, f (d-t-u) := by
    refine sum_bij' (fun u _ => d-t-u) (fun u _ => d-t-u) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [S, mem_Icc] at *
      omega
    · intro u hu
      simp only [S, mem_Icc] at *
      omega
    · intro u _
      omega
    · intro u _
      omega
    · intro u _
      dsimp [f]
      omega
  rw [count, two_mul]
  calc
    _ = ∑ u ∈ S, (f u + f (d-t-u)) := by
      symm
      rw [sum_add_distrib]
      rw [← flip]
    _ = ∑ _u ∈ S, (2*x+2-d-t) := by
      apply sum_congr rfl
      intro u _
      dsimp [f]
      omega
    _ = W x d t := by
      rw [sum_const, nsmul_eq_mul]
      unfold S W
      rw [Int.card_Icc_of_le 0 (d-t) (by omega), sub_zero]

abbrev Triple := ℤ × ℤ × ℤ

def box (c : ℤ) : Finset Triple := Icc 0 c ×ˢ (Icc 0 c ×ˢ Icc 0 c)

/-- First, second and third positive exponents, prior to clipping. -/
def full (c : ℤ) : Finset Triple :=
  (box c).filter fun p => p.1 + 2*p.2.1 + 3*p.2.2 ≤ c

def keep (c J : ℤ) : Finset Triple :=
  (full c).filter fun p => p.2.1 + 2*p.2.2 ≤ J

def deg (p : Triple) : ℤ := p.1 + p.2.1 + p.2.2

/-- The first exponent, index slack and positive excess. -/
def cut (c J : ℤ) : Finset Triple :=
  (box c).filter fun p =>
    0 < p.2.2 ∧ 2*p.1 + 2*p.2.1 + 3*p.2.2 ≤ 2*c - 3*J

/-- The correction has no extra dependence on the cut inequality. -/
def back (c J : ℤ) : Finset Triple :=
  (box c).filter fun p => 0 < p.2.2 ∧ p.1 + p.2.1 + 2*p.2.2 < c - 2*J

def newDeg (c J : ℤ) (p : Triple) : ℤ := c - J - p.2.1 - p.2.2

def forward (c J : ℤ) (p : Triple) : Triple :=
  (p.1, c - p.1 - 2*p.2.1 - 3*p.2.2, p.2.1 + 2*p.2.2 - J)

def reverseRow (c J : ℤ) (p : Triple) : Triple :=
  (p.1, 2*c - 3*J - 2*p.1 - 2*p.2.1 - 3*p.2.2, p.1 + p.2.1 + 2*p.2.2 + 2*J - c)

/-- The clipped sum is the full sum minus the weighted simplex and plus
the smaller simplex. The identity works with any function of jet degree. -/
theorem split_sum (c J : ℤ) (hJ : 0 ≤ J) (f : ℤ → ℤ) :
    (∑ p ∈ keep c J, f (deg p)) =
      (∑ p ∈ full c, f (deg p)) -
      (∑ p ∈ cut c J, f (newDeg c J p)) +
      (∑ p ∈ back c J, f (newDeg c J p)) := by
  let P := fun p : Triple => p.2.1 + 2*p.2.2 ≤ J
  let Q := fun p : Triple => p.1 + p.2.1 + 2*p.2.2 < c - 2*J
  have hback : back c J = (cut c J).filter Q := by
    ext p
    simp only [back, cut, mem_filter, Q]
    constructor
    · intro h
      have hv := h.1
      simp only [box, mem_product, mem_Icc] at hv
      exact ⟨⟨h.1, h.2.1, by omega⟩, h.2.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.2⟩
  have hb : (∑ p ∈ full c with ¬P p, f (deg p)) =
      ∑ p ∈ cut c J with ¬Q p, f (newDeg c J p) := by
    refine sum_bij' (fun p _ => forward c J p) (fun p _ => reverseRow c J p)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, forward, full, cut, box, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [P, Q, reverseRow, full, cut, box, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p _
      apply Prod.ext
      · rfl
      apply Prod.ext
      · dsimp [reverseRow, forward]
        ring
      · dsimp [reverseRow, forward]
        ring
    · intro p _
      apply Prod.ext
      · rfl
      apply Prod.ext
      · dsimp [reverseRow, forward]
        ring
      · dsimp [reverseRow, forward]
        ring
    · intro p _
      apply congrArg f
      dsimp [deg, newDeg, forward]
      omega
  have h₁ := sum_filter_add_sum_filter_not (full c) P (fun p => f (deg p))
  have h₂ := sum_filter_add_sum_filter_not (cut c J) Q (fun p => f (newDeg c J p))
  rw [hback, ← h₁, ← h₂, hb]
  change (∑ p ∈ full c with P p, f (deg p)) = _
  ring

/-- All monomials with the four base caps. -/
def slice (x d c J : ℤ) : Finset (Sigma fun _ : Triple => Sigma fun _ : ℤ => ℤ) :=
  (keep c J).sigma fun p => face x d (deg p)

def formula (x d c J : ℤ) : ℤ :=
  (∑ p ∈ full c, W x d (deg p)) -
  (∑ p ∈ cut c J, W x d (newDeg c J p)) +
  (∑ p ∈ back c J, W x d (newDeg c J p))

theorem slice_count (x d c J : ℤ) (hx : d ≤ x) (hd : c ≤ d) (hJ : 0 ≤ J) :
    2 * ((slice x d c J).card : ℤ) = formula x d c J := by
  unfold slice formula
  rw [card_sigma, Nat.cast_sum, mul_sum, ← split_sum c J hJ (W x d)]
  refine sum_congr rfl ?_
  intro p hp
  refine face_count ?_ hx
  simp only [keep, full, box, mem_filter, mem_product, mem_Icc] at hp
  unfold deg
  omega

/-- The exponent of the fourth derivative is the outermost coordinate. -/
def cylinder (x d c J r : ℤ) :=
  (Icc 0 r).sigma (α := fun _ => Sigma fun _ : Triple => Sigma fun _ : ℤ => ℤ)
    fun y => slice (x-y) (d-y) (c-4*y) (J-3*y)

theorem cylinder_count (x d c J r : ℤ) (hx : d ≤ x) (hd : c ≤ d) (hJ : 3*r ≤ J) :
    2 * ((cylinder x d c J r).card : ℤ) =
      ∑ y ∈ Icc 0 r, formula (x-y) (d-y) (c-4*y) (J-3*y) := by
  unfold cylinder
  rw [card_sigma, Nat.cast_sum, mul_sum]
  refine sum_congr rfl ?_
  intro y hy
  have h := mem_Icc.mp hy
  exact slice_count _ _ _ _ (by omega) (by omega) (by omega)

#print axioms face_count
#print axioms split_sum
#print axioms slice_count
#print axioms cylinder_count

end ProximityGap.McaFourCapsCount
