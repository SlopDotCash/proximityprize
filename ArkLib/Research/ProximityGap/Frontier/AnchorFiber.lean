/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Incidences away from an anchor message

On a curve with evaluation degree s, each site either admits every
message or admits at most s. Sites admitting the anchor cost nothing.
Every other message must meet the centre at least t-D times outside
the anchor. This works for any family satisfying the same fibre bound.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.AnchorFiber

variable {A I : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]

theorem off_anchor (L : Finset A) (H : A → Finset I) (u : A) (hu : u ∈ L)
    {t D : ℕ} (hit : ∀ v ∈ L, t ≤ (H v).card)
    (pair : ∀ v ∈ L, v ≠ u → (H v ∩ H u).card ≤ D)
    (cap : I → ℕ) (bound : ∀ i ∉ H u, (L.filter fun v => i ∈ H v).card ≤ cap i) :
    (L.card - 1) * (t - D) ≤ ∑ i ∈ (univ \ H u), cap i := by
  have low (v : A) (hv : v ∈ L.erase u) :
      t - D ≤ ((univ \ H u).filter fun i => i ∈ H v).card := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    have eq : ((univ \ H u).filter fun i => i ∈ H v) = H v \ H u := by
      ext i
      simp [and_comm]
    rw [eq]
    have h := card_sdiff_add_card_inter (H v) (H u)
    have := pair v hv hne
    have := hit v hv
    omega
  calc
    _ = ∑ _ ∈ L.erase u, (t-D) := by simp [card_erase_of_mem hu]
    _ ≤ ∑ v ∈ L.erase u, ((univ \ H u).filter fun i => i ∈ H v).card := sum_le_sum low
    _ = ∑ i ∈ (univ \ H u), ((L.erase u).filter fun v => i ∈ H v).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (bound i (mem_sdiff.mp hi).2)
      exact card_le_card (filter_subset_filter _ (erase_subset u L))

theorem dichotomy (L : Finset A) (H : A → Finset I)
    {t D s : ℕ} (hit : ∀ v ∈ L, t ≤ (H v).card)
    (pair : ∀ v ∈ L, ∀ w ∈ L, v ≠ w → (H v ∩ H w).card ≤ D)
    (fib : ∀ i, (L.filter fun v => i ∈ H v).card ≤ s ∨ ∀ v ∈ L, i ∈ H v) :
    (L.card - 1) * (t - D) ≤ s * (Fintype.card I - t) := by
  rcases L.eq_empty_or_nonempty with he | ⟨u,hu⟩
  · simp [he]
  have h := off_anchor L H u hu hit (fun v hv hne => pair v hv u hu hne)
    (fun _ => s) (fun i hi => (fib i).resolve_right (fun h => hi (h u hu)))
  have eq (z : ℕ) : z • s = z*s := by simp
  rw [sum_const,eq,card_sdiff_of_subset (subset_univ _),card_univ,mul_comm _ s] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (hit u hu) _))

theorem sixteen (L : Finset A) (H : A → Finset I)
    (n : Fintype.card I = 1073741824)
    (hit : ∀ v ∈ L, 723050000 ≤ (H v).card)
    (pair : ∀ v ∈ L, ∀ w ∈ L, v ≠ w → (H v ∩ H w).card ≤ 536870911)
    (fib : ∀ i, (L.filter fun v => i ∈ H v).card ≤ 16 ∨ ∀ v ∈ L, i ∈ H v) :
    L.card ≤ 31 := by
  have h := dichotomy L H hit pair fib
  rw [n] at h
  omega

#print axioms off_anchor
#print axioms dichotomy
#print axioms sixteen
end ProximityGap.AnchorFiber
