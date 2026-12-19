/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# A random two-coordinate projection after a three-coordinate test

Count masks which kill two given triples. Except when both triples are
zero there is at most one mask, and a projective relation is necessary.
The curve bounds on relations and on the two-zero event are separate.
-/

namespace ProximityGap.DeepBatch.Paired
open Finset
open scoped Classical

variable {F : Type*} [Field F]

/-- Project by the matrix with identity first two columns and last column u. -/
def hit (y : F × F × F) (u : F × F) : Prop :=
  y.1 + u.1*y.2.2 = 0 ∧ y.2.1 + u.2*y.2.2 = 0

/-- Each projective relation tests one nonzero input combination. -/
def relation (y t : F × F × F) : Option F → Prop
  | none => t = 0
  | some a => y.1 = a*t.1 ∧ y.2.1 = a*t.2.1 ∧ y.2.2 = a*t.2.2

theorem last_ne {y : F × F × F} {u : F × F} (h : hit y u) (hn : y ≠ 0) :
    y.2.2 ≠ 0 := by
  intro hz
  simp [hit, hz] at h
  exact hn (Prod.ext h.1 (Prod.ext h.2 hz))

theorem unique {y : F × F × F} {u v : F × F}
    (h : hit y u) (h' : hit y v) (hn : y ≠ 0) : u = v := by
  have hz := last_ne h hn
  exact Prod.ext (mul_right_cancel₀ hz (add_left_cancel (h.1.trans h'.1.symm)))
    (mul_right_cancel₀ hz (add_left_cancel (h.2.trans h'.2.symm)))

theorem dependent {y t : F × F × F} {u : F × F}
    (hy : hit y u) (ht : hit t u) : ∃ a, relation y t a := by
  by_cases he : t = 0
  · exact ⟨none, he⟩
  have hm := div_mul_cancel₀ y.2.2 (last_ne ht he)
  let a := y.2.2 / t.2.2
  have heq (v w r : F) (hv : v + r*y.2.2 = 0) (hw : w + r*t.2.2 = 0) :
      v = a*w := by
    apply add_right_cancel (b := r*y.2.2)
    calc
      _ = a * (w + r*t.2.2) := by rw [hv, hw, mul_zero]
      _ = a*w + r*(a*t.2.2) := by ring
      _ = _ := by rw [show a*t.2.2 = y.2.2 from hm]
  exact ⟨some a, heq _ _ _ hy.1 ht.1, heq _ _ _ hy.2 ht.2, hm.symm⟩

variable [Fintype F]

theorem one_seed (y t : F × F × F) (masks : Finset (F × F)) :
    #{u ∈ masks | hit y u ∧ hit t u} ≤
      (if y = 0 ∧ t = 0 then #masks else 0) +
      #{a : Option F | relation y t a} := by
  by_cases h : y = 0 ∧ t = 0
  · simp only [h]
    exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_right _ _)
  simp only [h, ↓reduceIte, zero_add]
  by_cases ha : ∃ u ∈ masks, hit y u ∧ hit t u
  · obtain ⟨u, _, hy, ht⟩ := ha
    obtain ⟨a, had⟩ := dependent hy ht
    have hrel : 0 < #{a : Option F | relation y t a} :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, had⟩⟩
    apply le_trans _ hrel
    apply card_le_one.mpr
    intro v hv w hw
    have h₁ := (mem_filter.mp hv).2
    have h₂ := (mem_filter.mp hw).2
    by_cases he : y = 0
    · exact unique h₁.2 h₂.2 (fun hh => h ⟨he,hh⟩)
    · exact unique h₁.1 h₂.1 he
  · have hz : #{u ∈ masks | hit y u ∧ hit t u} = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact ha ⟨u, mem_filter.mp hu⟩
    rw [hz]
    exact Nat.zero_le _

/-- Joint bound with an arbitrary space of intermediate seeds. -/
theorem paired {S : Type*} (seeds : Finset S) (masks : Finset (F × F))
    (y t : S → F × F × F) (both single : ℕ)
    (hb : #{s ∈ seeds | y s = 0 ∧ t s = 0} ≤ both)
    (hs : ∀ a, #{s ∈ seeds | relation (y s) (t s) a} ≤ single) :
    ∑ s ∈ seeds, #{u ∈ masks | hit (y s) u ∧ hit (t s) u} ≤
      both * #masks + Fintype.card (Option F) * single := by
  apply le_trans (sum_le_sum (fun s _ => one_seed (y s) (t s) masks))
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · apply le_trans _ (Nat.mul_le_mul_right #masks hb)
    simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]
    exact le_rfl
  · simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : Option F, single := by
        apply sum_le_sum
        intro a _
        simpa only [card_filter] using hs a
      _ = _ := by simp

def q : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def root : ℕ := 228988810152649578064853576960394133504

/-- The estimate for q^4 times the joint probability against the
fourth power budget after both projections and the two-flat term. -/
def certificate (k e L a : ℕ) : Prop :=
  let m := 6 * (k / 4)
  let c := 2^30 - e - k + 1
  let num := (q-1)^2 * c - 2^128*q*2^30*(2^30-k+1)
  let den := 2^128*q*c*L
  let single := q + 8*m^2 + 2 + 6*m^4*root
  let both := k*(m^2 + 1)
  0 < num ∧ q < root^2 ∧ 2^a < q ∧ k < 2^30-e ∧
  den^4 * (single*(q+1)*2^a + q^2*both) < num^4*q^2*2^a

theorem half : certificate 536870912 347262783
    152897994896295316042862945298145660764 94 := by
  unfold certificate
  decide +kernel

theorem quarter : certificate 268435456 594075856
    153418452727377499823100066641222991503 92 := by
  unfold certificate
  decide +kernel

theorem eighth : certificate 134217728 756446318
    154005882061731594184717194011971870019 91 := by
  unfold certificate
  decide +kernel

theorem sixteenth : certificate 67108864 862745373
    153607481441334012659822955558440096177 86 := by
  unfold certificate
  decide +kernel

#print axioms paired
#print axioms half
#print axioms quarter
#print axioms eighth
#print axioms sixteenth
end ProximityGap.DeepBatch.Paired
