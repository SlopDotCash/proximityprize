/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Card

/-! # A replacement equation shared by two factors

A nonmultiple of a discarded prime factor can be multiplied by its
separant to include the singular assignments. If it contains the
surviving factor, cancel that factor away from their common zeros.
Otherwise it provides a proper section on the remaining survivor.
The evaluations can take values in any integral domain.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.McaPairedRemoval

variable {R K ι : Type*} [CommRing R] [CommRing K]
variable (ev : ι → R →+* K) (A B : Finset ι)

/-- A and B are the assignments to F and G respectively. The separant
factor S may be 1 when no division was necessary. -/
theorem share [IsDomain K] (F G P S : R) (hf : Prime F) (hp : ¬ F ∣ P) (hs : ¬ F ∣ S)
    (hd : ¬ G ∣ F)
    (ha : ∀ i ∈ A, ev i F = 0)
    (hb : ∀ i ∈ B, ev i G = 0)
    (hreg : ∀ i ∈ A, ev i S ≠ 0 → ev i P = 0)
    (hoff : ∀ i ∈ B, ev i F ≠ 0 → ev i P = 0) :
    ¬ F ∣ P*S ∧ (∀ i ∈ A, ev i (P*S) = 0) ∧
    ((¬ G ∣ P*S ∧ ¬ G ∣ F ∧
      ∀ i ∈ B, ev i G = 0 ∧ (ev i F = 0 ∨ ev i (P*S) = 0)) ∨
     (∃ Q : R, P*S = G*Q ∧ ¬ F ∣ Q ∧
      ∀ i ∈ A, ev i F = 0 ∧ (ev i G = 0 ∨ ev i Q = 0))) := by
  have hnd : ¬ F ∣ P*S := fun h => (hf.dvd_or_dvd h).elim hp hs
  have hv (i : ι) (hi : i ∈ A) : ev i (P*S) = 0 := by
    rw [map_mul]
    by_cases hz : ev i S = 0
    · rw [hz,mul_zero]
    · rw [hreg i hi hz,zero_mul]
  refine ⟨hnd,hv,?_⟩
  by_cases h : G ∣ P*S
  · obtain ⟨Q,hQ⟩ := h
    refine Or.inr ⟨Q,hQ,fun hq => hnd (hQ.symm ▸ dvd_mul_of_dvd_right hq G),?_⟩
    intro i hi
    have hzero := hv i hi
    rw [hQ,map_mul] at hzero
    exact ⟨ha i hi,mul_eq_zero.mp hzero⟩
  · refine Or.inl ⟨h,hd,?_⟩
    intro i hi
    refine ⟨hb i hi,or_iff_not_imp_left.mpr fun hn => ?_⟩
    rw [map_mul,hoff i hi hn,zero_mul]

/-- Charge a common zero once, even if it also lies on the other section. -/
theorem count (X Y : R) [DecidableEq K] {c d : ℕ}
    (hc : (A.filter fun i => ev i X = 0).card ≤ c)
    (hd : (A.filter fun i => ev i X ≠ 0 ∧ ev i Y = 0).card ≤ d)
    (h : ∀ i ∈ A, ev i X = 0 ∨ ev i Y = 0) :
    A.card ≤ c + d := by
  have he : A.filter (fun i => ev i X ≠ 0) =
      A.filter (fun i => ev i X ≠ 0 ∧ ev i Y = 0) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun t => ⟨t.1,t.2,(h i t.1).resolve_left t.2⟩,fun t => ⟨t.1,t.2.1⟩⟩
  rw [← he] at hd
  have hh := card_filter_add_card_filter_not (s := A) (fun i => ev i X = 0)
  exact hh.ge.trans (Nat.add_le_add hc hd)

theorem error_count : (2^30 + 1 - 731465951 : ℕ) = 342275874 := by decide

#print axioms share
#print axioms count
#print axioms error_count
end ProximityGap.McaPairedRemoval
