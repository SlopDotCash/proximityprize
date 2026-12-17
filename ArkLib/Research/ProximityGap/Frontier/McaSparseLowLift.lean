/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaSparseLift

/-! # The low-contact slices of the third-order block obstruction

The exceptional endpoint for the ordinary shift is sent to the unused
last-jet exponent zero. See mca-block-obstruction.md for the comparison.
-/

set_option autoImplicit false
namespace ProximityGap.McaSparseLift
open Finset

/-- Reverse the choice of last exponent by encoding it in the new zeroth
exponent. The old zeroth exponent is forced by the exceptional equality. -/
def lowShift (q a τ : ℕ) (p : Entry) : Entry :=
  if p.s+154 = q+p.k+p.j+3*p.l then
    ⟨p.i,p.j,0,p.k,(q+a+p.k+2)/3+p.l,p.c+τ⟩
  else shift a τ p

theorem lowShift_injective (q a τ : ℕ) : Function.Injective (lowShift q a τ) := by
  rintro ⟨i,j,l,k,s,c⟩ ⟨i',j',l',k',s',c'⟩ h
  simp only [lowShift] at h
  split at h <;> split at h
  · simp only [Entry.mk.injEq] at h ⊢
    omega
  · simp [shift] at h
  · simp [shift] at h
  · exact shift_injective a τ h

private theorem low_before {q a e f τ : ℕ} {p : Entry}
    (htop : p.s+e+p.i+p.j+1 ≠ q+p.k)
    (hb : Before q e f p) : Before (q+a) e f (shift a τ p) := by
  unfold Before at *
  simp only [shift]
  rcases hb with h|h|h|h|h|h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; omega

theorem fits_lowShift {q a τ : ℕ} (ha : a ≤ 1) (hq : 300 ≤ q)
    (hτ : τ+19 ≤ 781) {p : Entry} (hp : Fits 27219 153 35 q p) :
    Fits 28000 158 36 (q+a) (lowShift q a τ p) := by
  simp only [Fits] at hp
  obtain ⟨hc,hl,hk,hi,hs,ht,hb⟩ := hp
  unfold lowShift
  split
  · simp only [Fits]
    refine ⟨by omega,by omega,hk,by omega,by omega,by omega,?_⟩
    simp only [Before]
    right; right; left; omega
  · simp only [Fits,shift]
    refine ⟨by omega,by omega,hk,by omega,by omega,by omega,?_⟩
    rw [show 158-(p.i+2*(p.j+1)+3*(p.l+1)) =
          153-(p.i+2*p.j+3*p.l) by omega,
        show 36-(p.l+1) = 35-p.l by omega]
    exact low_before (a := a) (τ := τ) (by omega) hb

/-- Any scalar selection at any physically possible contact at the limiting
shape, with the two adjacent orders of the signed test. -/
theorem all_contacts {q a τ : ℕ} (ha : a ≤ 24) (hτ : τ+19 ≤ 781)
    (hq : 409*177746474293 ≤ (q+a+1)*177746474293 + a*967931166993)
    (sources targets : Finset Entry) (selected paid : Set ℕ)
    (hs : ∀ p ∈ sources, Fits 27219 153 35 q p ∧ p.c ∈ selected)
    (ht : ∀ p, Fits 28000 158 36 (q+a) p → p.c ∈ paid → p ∈ targets)
    (hcover : ∀ c ∈ selected, c+τ ∈ paid) :
    sources.card ≤ targets.card := by
  by_cases hb : 2 ≤ a
  · exact production hb ha hτ sources targets selected paid hs ht hcover
  apply Finset.card_le_card_of_injOn (lowShift q a τ)
  · intro p hp
    apply ht
    · exact fits_lowShift (by omega) (by omega) hτ (hs p hp).1
    · have hc := hcover _ (hs p hp).2
      unfold lowShift
      split <;> exact hc
  · exact (lowShift_injective q a τ).injOn

#print axioms lowShift_injective
#print axioms fits_lowShift
#print axioms all_contacts
end ProximityGap.McaSparseLift
