/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! # Choosing a prescribed number of fibres by averaging -/
set_option autoImplicit false
namespace ProximityGap.McaAnchorLift
open Finset

/-- Retain at most k labels out of at most n without losing more than the
proportional share of a finite set. Delete a smallest fibre at each step. -/
theorem best_part {α β : Type} (S : Finset α) (P : Finset β) (f : α → β)
    (hf : ∀ x ∈ S, f x ∈ P) {n k : ℕ} (hp : P.card ≤ n) (hk : k ≤ n) :
    ∃ T : Finset α, ∃ Q : Finset β, T ⊆ S ∧ Q.card ≤ k ∧ k * S.card ≤ n * T.card ∧
      ∀ x ∈ T, f x ∈ Q := by
  classical
  induction n generalizing S P with
  | zero => exact ⟨S,P,Subset.rfl,by omega,Nat.mul_le_mul_right _ hk,hf⟩
  | succ n ih =>
    by_cases h : P.card ≤ k
    · exact ⟨S,P,Subset.rfl,h,Nat.mul_le_mul_right _ hk,hf⟩
    have hk' : k ≤ n := by omega
    by_cases h' : P.card ≤ n
    · obtain ⟨T,Q,hT,hQ,hc,hf'⟩ := ih S P hf h' hk'
      exact ⟨T,Q,hT,hQ,hc.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),hf'⟩
    have he : P.card = n+1 := by omega
    obtain ⟨y,hy,hmin⟩ := exists_card_fiber_lt_of_card_lt_mul (s := S) (t := P)
      (f := f) (n := S.card / (n+1) + 1) (by
        rw [he,Nat.mul_add,Nat.mul_one,Nat.mul_comm]
        have := Nat.mod_lt S.card (show n+1 > 0 by omega)
        have hdiv := Nat.mod_add_div S.card (n+1)
        rw [Nat.mul_comm (n+1)] at hdiv
        omega)
    let U := S.filter fun x => f x ≠ y
    have hmap : ∀ x ∈ U, f x ∈ P.erase y := fun x hx =>
      mem_erase.mpr ⟨(mem_filter.mp hx).2,hf x (mem_filter.mp hx).1⟩
    obtain ⟨T,Q,hT,hQ,hc,hf'⟩ := ih U (P.erase y) hmap (by rw [card_erase_of_mem hy,he];omega) hk'
    refine ⟨T,Q,hT.trans (filter_subset _ _),hQ,?_,hf'⟩
    by_cases hn : n = 0
    · simp [show k = 0 by omega]
    have hsum : (S.filter fun x => f x = y).card + U.card = S.card :=
      card_filter_add_card_filter_not (fun x => f x = y)
    have hsmall : (S.filter fun x => f x = y).card * (n+1) ≤ S.card :=
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hmin)).trans (Nat.div_mul_le_self _ _)
    have hkeep : n * S.card ≤ (n+1) * U.card := by
      rw [← hsum,Nat.mul_add,Nat.succ_mul]
      rw [Nat.mul_succ,Nat.mul_comm _ n] at hsmall
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    calc
      n * (k * S.card) = k * (n * S.card) := by ring
      _ ≤ k * ((n+1) * U.card) := Nat.mul_le_mul_left _ hkeep
      _ = (n+1) * (k * U.card) := by ring
      _ ≤ (n+1) * (n * T.card) := Nat.mul_le_mul_left _ hc
      _ = n * ((n+1) * T.card) := by ring

#print axioms best_part
end ProximityGap.McaAnchorLift
