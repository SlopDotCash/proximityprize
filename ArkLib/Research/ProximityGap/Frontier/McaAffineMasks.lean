/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Private endpoints of swaps in a mask family

At one chosen mask the edges are the available two-bit moves. The joint
explanation coming from a move covers every retained site. Incident
moves give the same explanation when their triple intersection is large
enough for uniqueness. No explanation covers the entire central mask.

The affine rank induction and the finite arithmetic are separate from
these local lemmas.
-/

set_option autoImplicit false
namespace ProximityGap.McaAffineMasks

open Finset

variable {E V X C : Type*} [Fintype E]

/-- A joint explanation misses a central site. The bit of that site
belongs to every move giving that explanation. This bit must therefore
be private to the move, since different moves have different endpoints. -/
theorem starBound [Fintype V] [Nonempty V] (edge : E → Finset V) (head : E → C)
    (site : X → V) (covers : C → X → Prop)
    (two : ∀ e, (edge e).card = 2)
    (distinct : Function.Injective edge)
    (bad : ∀ e, ∃ x, ¬ covers (head e) x)
    (loss : ∀ e x, ¬ covers (head e) x → site x ∈ edge e)
    (agree : ∀ e f v, v ∈ edge e → v ∈ edge f → head e = head f) :
    Fintype.card E < Fintype.card V := by
  classical
  have priv (e : E) : ∃ v ∈ edge e, ∀ f, v ∈ edge f → e = f := by
    obtain ⟨x, hx⟩ := bad e
    have hx' := loss e x hx
    obtain ⟨v, hv, hvx⟩ : ∃ v ∈ edge e, v ≠ site x := by
      by_contra! hh
      have sub : edge e ⊆ {site x} := fun a ha => mem_singleton.mpr (hh a ha)
      have := card_le_card sub
      simp [two] at this
    refine ⟨v, hv, fun f hf => distinct ?_⟩
    have xf := loss f x (by rwa [← agree e f v hv hf])
    have eq (g : E) (vg : v ∈ edge g) (xg : site x ∈ edge g) :
        ({v, site x} : Finset V) = edge g := by
      apply eq_of_subset_of_card_le
      · exact insert_subset vg (singleton_subset_iff.mpr xg)
      · simp [two, hvx]
    exact (eq e hv hx').symm.trans (eq f hf xf)
  choose mark mem only using priv
  refine Fintype.card_lt_of_injective_not_surjective mark
    (fun e f h => only e f (h.symm ▸ mem f)) ?_
  intro surj
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e, _⟩ := surj v
  have sub : edge e ⊆ {mark e} := by
    intro a ha
    obtain ⟨f, rfl⟩ := surj a
    rw [only f e ha]
    exact mem_singleton_self _
  have := card_le_card sub
  simp [two] at this

/-- Use one-flip neighborhoods to convert a bound on the number of
two-flip moves into a density bound. Each row is a selected mask. The
columns are the possible centers of its one-flip neighborhoods. -/
theorem neighborBound {I Y : Type*} [Fintype I] [Fintype Y]
    (t : ℕ) (a : I → Y → ℕ)
    (one : ∀ i, ∑ y, a i y = t)
    (shared : ∀ i, ∑ j, ∑ y, a i y * a j y ≤ 3 * t - 2) :
    Fintype.card I * t ^ 2 ≤ Fintype.card Y * (3 * t - 2) := by
  classical
  by_cases empty : Fintype.card I = 0
  · simp [empty]
  let L := fun y => ∑ i, a i y
  have total : ∑ y, L y = Fintype.card I * t := by
    unfold L
    rw [sum_comm]
    simp [one]
  have sqs : ∑ y, L y ^ 2 ≤ Fintype.card I * (3 * t - 2) := by
    calc
      _ = ∑ y, ∑ i, ∑ j, a i y * a j y := by simp_rw [L, sq, sum_mul, mul_sum]
      _ = ∑ i, ∑ j, ∑ y, a i y * a j y := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _i : I, (3 * t - 2) := sum_le_sum fun i _ => shared i
      _ = _ := by simp
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := L)
  rw [total, card_univ, Nat.cast_id] at cs
  have bound := cs.trans (Nat.mul_le_mul_left _ sqs)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero empty)
  nlinarith only [bound]

/-- At one selected vertex a center with many neighbors determines a
joint explanation off a single block. Two such explanations would agree
off two blocks. The central failure therefore identifies the block. -/
theorem uniqueAxis (block : X → V) (covers : C → X → Prop)
    (i j : V) (a b : C) (bad : ∃ x, ¬ covers a x)
    (ha : ∀ x, block x ≠ i → covers a x)
    (hb : ∀ x, block x ≠ j → covers b x)
    (uniq : (∀ x, block x ≠ i → block x ≠ j → covers a x ∧ covers b x) → a = b) :
    i = j := by
  have eq := uniq fun x xi xj => ⟨ha x xi, hb x xj⟩
  subst b
  obtain ⟨x, hx⟩ := bad
  have hi : block x = i := by by_contra h; exact hx (ha x h)
  have hj : block x = j := by by_contra h; exact hx (hb x h)
  exact hi.symm.trans hj

/-- Mark selected centers and centers with at least three neighbors.
If each row meets at most one marked center and the unmarked part
has at most two incidences per center, we get the sharp local count.
Only the centers in the specified support need be counted. -/
theorem richBound {I Y : Type*} [Fintype I]
    (t : ℕ) (a : I → Y → ℕ) (marked rest : Finset Y)
    (one : ∀ i, (∑ y ∈ marked, a i y) + (∑ y ∈ rest, a i y) = t)
    (unique : ∀ i, ∑ y ∈ marked, a i y ≤ 1)
    (small : ∀ y ∈ rest, ∑ i, a i y ≤ 2) :
    Fintype.card I * t ≤ Fintype.card I + 2 * rest.card := by
  have left := sum_le_sum (s := univ) fun i _ => unique i
  have right := sum_le_sum small
  rw [sum_comm] at right
  have both := Nat.add_le_add left right
  rw [← sum_add_distrib] at both
  simpa only [one, sum_const, card_univ, smul_eq_mul, mul_one, mul_comm rest.card] using both

/-- When a normalized rank bound has been obtained, compare it directly
to the BLS budget. No logarithms or floating-point arithmetic are needed. -/
theorem budget (m : ℕ) (h : 80 * m ≤ 9 * 2 ^ 130) :
    m ≤ 154095187621958656428822154526901524485 := by omega

end ProximityGap.McaAffineMasks

#print axioms ProximityGap.McaAffineMasks.starBound
#print axioms ProximityGap.McaAffineMasks.neighborBound
#print axioms ProximityGap.McaAffineMasks.uniqueAxis
#print axioms ProximityGap.McaAffineMasks.richBound
#print axioms ProximityGap.McaAffineMasks.budget
