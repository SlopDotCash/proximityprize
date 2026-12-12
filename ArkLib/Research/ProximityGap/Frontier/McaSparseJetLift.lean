/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaSparseLift
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Restriction by scalar and total jet degree

See the third-order block obstruction. The translating factor need
only have one term in the interior strip. The exceptional-line proof
takes the appropriate derivative of a leading coefficient as input.
-/

set_option autoImplicit false
namespace ProximityGap.McaSparseLift
open Finset Polynomial
open scoped nonZeroDivisors

def jetSlice (p : Entry) : ℕ × ℕ := (p.c, p.s+p.i+p.j+p.l)

/-- Arbitrary selected slices at contact 14 cannot make a positive
discount when a translating term has total jet degree 7 through 15. -/
theorem sparse_jet_bound {q t τ : ℕ} (ht : 7 ≤ t) (ht' : t ≤ 15)
    (hτ : τ+t ≤ 781)
    (sources targets : Finset Entry) (selected paid : Set (ℕ × ℕ))
    (hs : ∀ p ∈ sources, Fits 27219 153 35 q p ∧ jetSlice p ∈ selected)
    (hp : ∀ p, Fits 28000 158 36 (q+14) p → jetSlice p ∈ paid → p ∈ targets)
    (hcover : ∀ z ∈ selected, (z.1+τ,z.2+t) ∈ paid) :
    sources.card ≤ targets.card := by
  apply Finset.card_le_card_of_injOn (shift (t-2) τ)
  · intro p h
    have hshift : jetSlice (shift (t-2) τ p) =
        ((jetSlice p).1+τ,(jetSlice p).2+t) := by
      apply Prod.ext
      · rfl
      · change p.s+(t-2)+p.i+(p.j+1)+(p.l+1) = p.s+p.i+p.j+p.l+t
        omega
    apply hp
    · exact fits_shift (h := 781) (a := 14) (u := t-2) (τ := τ)
        (by omega) (by omega) (by omega) (hs p h).1
    · rw [hshift]
      exact hcover _ (hs p h).2
  · exact (shift_injective (t-2) τ).injOn

/-- For the derivative of degree 12, absence of the nine successive
coefficients can happen at only one point of the coefficient field. -/
theorem unique_exception {K : Type*} [Field K] {P : K[X]} {u v : K}
    (hd : P.natDegree = 12)
    (hchar : ∀ m : ℕ, m ≤ 8 → m ≠ 0 → (m : K) ∈ nonZeroDivisors K)
    (hu : ∀ m ≤ 8, (derivative^[m] P).IsRoot u)
    (hv : ∀ m ≤ 8, (derivative^[m] P).IsRoot v) : u = v := by
  have hP : P ≠ 0 := by
    intro he
    simp [he] at hd
  have divs (x : K) (hx : ∀ m ≤ 8, (derivative^[m] P).IsRoot x) :
      (X - C x)^9 ∣ P := by
    have h := lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors'
      hP hx hchar
    exact (le_rootMultiplicity_iff hP).mp (by omega)
  by_contra hn
  have hc : IsCoprime ((X - C u)^9) ((X - C v)^9) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hn).isUnit).pow
  have hle := natDegree_le_of_dvd (hc.mul_dvd (divs u hu) (divs v hv)) hP
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero u))
    (pow_ne_zero _ (X_sub_C_ne_zero v)), natDegree_pow, natDegree_pow,
    natDegree_X_sub_C, natDegree_X_sub_C, hd] at hle
  omega

#print axioms sparse_jet_bound
#print axioms unique_exception
end ProximityGap.McaSparseLift
