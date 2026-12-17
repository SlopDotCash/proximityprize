/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card

/-! # Sparse scalar choices in a third-order block enlargement

The local block rank formulas are inputs. At the active five-index
shape the extra reduced tuples inject into the full tuples even after
restricting the scalar powers arbitrarily, if the loss estimate pays for
whole output slices at each shifted scalar. This compares upper bounds
on leakage and says nothing about the rank of the actual leakage map.
-/

set_option autoImplicit false

namespace ProximityGap.McaSparseLift
open Finset

/-- Positive jet exponents, displacement in the band, zeroth exponent,
and scalar exponent. -/
structure Entry where
  i : ℕ
  j : ℕ
  l : ℕ
  k : ℕ
  s : ℕ
  c : ℕ

/-- Upper endpoint of the index enlargement, in strict integer form.
The disjunction comes from the minimum of six bounds. -/
def Before (q e f : ℕ) (p : Entry) : Prop :=
  p.s + 3*e < q+p.k ∨
  p.s + 2*e+f < q+p.k ∨
  p.s + e+p.i+p.j < q+p.k ∨
  p.s + e+p.i+f < q+p.k ∨
  4*p.s + 6*e+3*p.i < 4*(q+p.k) ∨
  3*p.s + 4*e+2*p.i+f < 3*(q+p.k)

/-- An extra dimension in the local two-lift index relaxation. -/
def Fits (H W L q : ℕ) (p : Entry) : Prop :=
  let I := p.i + 2*p.j + 3*p.l
  p.c+p.s+p.i+p.j+p.l ≤ H ∧ p.l ≤ L ∧
  1 ≤ p.k ∧ I+p.k ≤ W ∧
  q+p.k ≤ 4*p.s ∧ q+p.k ≤ 3*p.s+(L-p.l) ∧
  Before q (W-I) (L-p.l) p

/-- Raising the second and third exponents leaves both slacks unchanged. -/
def shift (u τ : ℕ) (p : Entry) : Entry :=
  ⟨p.i, p.j+1, p.l+1, p.k, p.s+u, p.c+τ⟩

theorem shift_injective (u τ : ℕ) : Function.Injective (shift u τ) := by
  rintro ⟨i,j,l,k,s,c⟩ ⟨i',j',l',k',s',c'⟩ h
  simp [shift] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem before_shift {q a e f u τ : ℕ} {p : Entry}
    (hu : u < a) (hb : Before q e f p) :
    Before (q+a) e f (shift u τ p) := by
  unfold Before at *
  simp only [shift]
  rcases hb with h|h|h|h|h|h
  · exact Or.inl (by omega)
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; omega

theorem fits_shift {H W L q h a u τ : ℕ} {p : Entry}
    (hcap : τ+u+2 ≤ h) (hu : u < a) (ha : a ≤ 3*u)
    (hp : Fits H W L q p) :
    Fits (H+h) (W+5) (L+1) (q+a) (shift u τ p) := by
  obtain ⟨hc,hl,hk,hi,hs,ht,hb⟩ := hp
  simp only [Fits,shift]
  refine ⟨by omega,by omega,hk,by omega,by omega,by omega,?_⟩
  rw [show W+5-(p.i+2*(p.j+1)+3*(p.l+1)) =
        W-(p.i+2*p.j+3*p.l) by omega,
      show L+1-(p.l+1) = L-p.l by omega]
  exact before_shift (τ := τ) hu hb

/-- The scalar selection need not be an interval or even nonempty.
A single translate contained in the paid output scalars suffices. -/
theorem sparse_bound {H W L q h a u τ : ℕ}
    (hcap : τ+u+2 ≤ h) (hu : u < a) (ha : a ≤ 3*u)
    (sources targets : Finset Entry) (selected paid : Set ℕ)
    (hs : ∀ p ∈ sources, Fits H W L q p ∧ p.c ∈ selected)
    (ht : ∀ p, Fits (H+h) (W+5) (L+1) (q+a) p → p.c ∈ paid → p ∈ targets)
    (hcover : ∀ c ∈ selected, c+τ ∈ paid) :
    sources.card ≤ targets.card := by
  apply Finset.card_le_card_of_injOn (shift u τ)
  · intro p hp
    exact ht _ (fits_shift hcap hu ha (hs p hp).1) (hcover _ (hs p hp).2)
  · exact (shift_injective u τ).injOn

/-- At the production shape the same injection works throughout all
attainable contacts of at least two, including both signed orders. -/
theorem production {q a τ : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 24)
    (hτ : τ+19 ≤ 781)
    (sources targets : Finset Entry) (selected paid : Set ℕ)
    (hs : ∀ p ∈ sources, Fits 27219 153 35 q p ∧ p.c ∈ selected)
    (ht : ∀ p, Fits 28000 158 36 (q+a) p → p.c ∈ paid → p ∈ targets)
    (hcover : ∀ c ∈ selected, c+τ ∈ paid) :
    sources.card ≤ targets.card := by
  exact sparse_bound (H := 27219) (W := 153) (L := 35) (q := q)
    (h := 781) (u := (a+2)/3) (a := a) (τ := τ)
    (by omega) (by omega) (by omega) sources targets selected paid hs ht hcover

#print axioms fits_shift
#print axioms sparse_bound
#print axioms production

end ProximityGap.McaSparseLift
