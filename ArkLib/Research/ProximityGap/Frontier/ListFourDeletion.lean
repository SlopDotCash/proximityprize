/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Avoiding a family of forbidden four-sets

Repeatedly delete a vertex of maximum degree. The number of surviving
four-sets divided by the fourth power of the number of vertices can
only decrease. Then delete one vertex per remaining obstruction.
-/

set_option autoImplicit false
namespace ProximityGap.FourDeletion
open Finset

variable {V : Type*} [DecidableEq V]

private theorem step {n m e z : ℕ} (succ : n = m + 1) (dec : n*z + 4*e ≤ n*e) :
    n^4*z ≤ m^4*e := by
  subst n
  have h := Nat.mul_le_mul_left ((m+1)^3) dec
  have pos : 0 ≤ (6*m^2 + 8*m + 3)*e := Nat.zero_le _
  linarith only [h, pos]

private theorem thin (S : Finset V) (E : Finset (Finset V))
    (valid : ∀ a ∈ E, a ⊆ S ∧ a.card = 4)
    (m : ℕ) (hm : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧
      S.card^4 * (E.filter fun a => a ⊆ T).card ≤ m^4 * E.card := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases full : m = S.card
    · exact ⟨S, Subset.rfl, full.symm, full.symm ▸ Nat.mul_le_mul_left _ (card_filter_le _ _)⟩
    have pos : 0 < S.card := by omega
    let deg (x : V) := (E.filter fun a => x ∈ a).card
    obtain ⟨x, hx, mx⟩ := S.exists_max_image deg (card_pos.mp pos)
    have avg : 4 * E.card ≤ S.card * deg x := by
      have eq : ∑ y ∈ S, deg y = ∑ a ∈ E, (S.filter fun y => y ∈ a).card := by
        simp only [deg, card_filter]
        rw [sum_comm]
      have row : ∀ a ∈ E, (S.filter fun y => y ∈ a).card = 4 := by
        intro a ha
        have sub := (valid a ha).1
        have hs : (S.filter fun y => y ∈ a) = a := by
          ext y
          rw [mem_filter]
          exact and_iff_right_of_imp (fun h => sub h)
        rw [hs, (valid a ha).2]
      have upper := sum_le_sum mx
      rw [eq, sum_congr rfl row, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul,
        Nat.mul_comm E.card] at upper
      exact upper
    let R := E.filter fun a => x ∉ a
    have count : deg x + R.card = E.card := card_filter_add_card_filter_not _
    have ok : ∀ a ∈ R, a ⊆ S.erase x ∧ a.card = 4 := by
      intro a ha
      obtain ⟨he, out⟩ := mem_filter.mp ha
      exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => out (eq ▸ hy), (valid a he).1 hy⟩,
        (valid a he).2⟩
    have er := card_erase_add_one hx
    obtain ⟨T, ht, ht', h⟩ := ih (S.erase x) (erase_ssubset hx) R ok (by omega)
    have heq : E.filter (fun a => a ⊆ T) = R.filter (fun a => a ⊆ T) := by
      ext a
      simp only [R, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, fun ha => notMem_erase _ _ (ht (h.2 ha))⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    have dec : S.card * R.card + 4*E.card ≤ S.card*E.card := by
      have hc := congrArg (S.card * ·) count
      rw [Nat.mul_add] at hc
      omega
    have ratio := step er.symm dec
    refine ⟨T, ht.trans (erase_subset _ _), ht', ?_⟩
    rw [heq]
    by_cases small : m = 0
    · have zeroT : T.card = 0 := ht'.trans small
      have zero : (R.filter fun a => a ⊆ T) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨r, s⟩ := mem_filter.mp ha
        have := card_le_card s
        have := (ok a r).2
        omega
      simp [zero]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (S.erase x).card^4 from
      pow_pos (by omega) 4)
    linarith only [Nat.mul_le_mul_left (S.card^4) h, Nat.mul_le_mul_left (m^4) ratio]

private theorem remove (S : Finset V) (E : Finset (Finset V))
    (large : ∀ a ∈ E, a.Nonempty) :
    ∃ T ⊆ S, S.card ≤ T.card + E.card ∧ ∀ a ∈ E, ¬a ⊆ T := by
  induction E using Finset.induction_on with
  | empty => exact ⟨S, Subset.rfl, by simp, by simp⟩
  | @insert a E ha ih =>
    obtain ⟨x, hx⟩ := large a (mem_insert_self _ _)
    obtain ⟨T, ht, hc, avoid⟩ := ih fun b hb => large b (mem_insert_of_mem hb)
    refine ⟨T.erase x, (erase_subset _ _).trans ht, ?_, ?_⟩
    · rw [card_insert_of_notMem ha, card_erase_eq_ite]
      split <;> omega
    intro b hb sub
    rcases mem_insert.mp hb with rfl | h
    · exact notMem_erase _ _ (sub hx)
    exact avoid b h (sub.trans (erase_subset _ _))

/-- With a budget of b further deletions the surviving set has at least m-b
vertices, and contains none of the original forbidden four-sets. -/
theorem avoid_four (S : Finset V) (E : Finset (Finset V))
    (valid : ∀ a ∈ E, a ⊆ S ∧ a.card = 4)
    {m b : ℕ} (hm : m ≤ S.card) (pos : 0 < S.card)
    (budget : m^4 * E.card ≤ S.card^4 * b) :
    ∃ T ⊆ S, m ≤ T.card + b ∧ ∀ a ∈ E, ¬a ⊆ T := by
  obtain ⟨U, hu, size, count⟩ := thin S E valid m hm
  have cap := Nat.le_of_mul_le_mul_left (count.trans budget) (pow_pos pos 4)
  obtain ⟨T, ht, hc, avoid⟩ := remove U (E.filter fun a => a ⊆ U) (by
    intro a ha
    exact card_pos.mp (by rw [(valid a (mem_filter.mp ha).1).2]; decide))
  exact ⟨T, ht.trans hu, by omega, fun a ha sub =>
    avoid a (mem_filter.mpr ⟨ha, sub.trans ht⟩) sub⟩

#print axioms avoid_four
end ProximityGap.FourDeletion
