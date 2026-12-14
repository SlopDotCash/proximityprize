/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small sets of anchors for corrected Paley edges

A capped incidence objective produces a small seed set deterministically.
The application to rational lifts uses an external rational point estimate.
-/

namespace ProximityGap.PaleySeedCompression

open Finset

variable {α : Type*} [DecidableEq α]

/-- Count covered incidences, capping the contribution at each vertex. -/
def credit (V : Finset α) (N : α → Finset α) (r : ℕ) (s : Finset α) : ℕ :=
  ∑ x ∈ V, min r ((N x) ∩ s).card

/-- Undercovered vertices still needing a fresh neighbor. -/
def missing (V : Finset α) (N : α → Finset α) (r : ℕ) (s : Finset α) : Finset α :=
  V.filter fun x => ((N x) ∩ s).card < r

omit [DecidableEq α] in
private theorem count_filter (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then (1 : ℕ) else 0 := by
  rw [← sum_filter]
  simp

/-- Adding a new vertex increases the credit by its number of undercovered neighbors. -/
theorem add_credit (V : Finset α) (N : α → Finset α) (r : ℕ) (s : Finset α)
    (y : α) (hy : y ∉ s) :
    credit V N r (insert y s) =
      credit V N r s + ((missing V N r s).filter fun x => y ∈ N x).card := by
  unfold credit missing
  rw [filter_filter, count_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : y ∈ N x
  · have he : N x ∩ insert y s = insert y (N x ∩ s) := by
      ext z
      by_cases hz : z = y <;> simp [hz, h]
    rw [he, card_insert_of_notMem (by simp [hy])]
    simp only [h, and_true]
    split <;> omega
  · have he : N x ∩ insert y s = N x ∩ s := by
      ext z
      by_cases hz : z = y <;> simp [hz, h]
    simp [he, h]

/-- A minimum degree of d²+r allows r distinct anchors per unrecorded vertex.
The seed set costs at most (r+1)/d of the original vertices. -/
theorem anchors (V : Finset α) (N : α → Finset α) (r d : ℕ) (hd : 0 < d)
    (hs : ∀ x ∈ V, N x ⊆ V) (hdeg : ∀ x ∈ V, d * d + r ≤ (N x).card) :
    ∃ s ⊆ V, d * s.card ≤ (r + 1) * V.card ∧
      ∀ x ∈ V, x ∉ s → r ≤ (N x ∩ s).card := by
  let score := fun s : Finset α => credit V N r s + d * (V.card - s.card)
  obtain ⟨s, hsV, hmax⟩ := V.powerset.exists_max_image score
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hsub := mem_powerset.mp hsV
  have hc := card_le_card hsub
  have hcost : d * s.card ≤ r * V.card := by
    have h := hmax ∅ (mem_powerset.mpr (empty_subset _))
    have hub : credit V N r s ≤ V.card * r := by
      simpa [credit] using sum_le_sum (s := V) (fun i _ => min_le_left r (N i ∩ s).card)
    simp only [score, card_empty, Nat.sub_zero] at h
    rw [Nat.mul_sub] at h
    rw [mul_comm r]
    have := Nat.mul_le_mul_left d hc
    omega
  let W := missing V N r s
  have hW : W ⊆ V := filter_subset _ _
  have hgain (y : α) (hy : y ∈ V \ s) : (W.filter fun x => y ∈ N x).card ≤ d := by
    obtain ⟨hyV, hys⟩ := mem_sdiff.mp hy
    have hin : insert y s ⊆ V := insert_subset hyV hsub
    have h := hmax _ (mem_powerset.mpr hin)
    have hi := card_le_card hin
    rw [card_insert_of_notMem hys] at hi
    simp only [score, add_credit V N r s y hys, card_insert_of_notMem hys] at h
    change credit V N r s + (W.filter fun x => y ∈ N x).card +
      d * (V.card - (s.card + 1)) ≤ _ at h
    rw [show V.card - s.card = V.card - (s.card + 1) + 1 by omega, Nat.mul_add,
      Nat.mul_one] at h
    omega
  have hleft (x : α) (hx : x ∈ W) : d * d ≤ ((V \ s).filter fun y => y ∈ N x).card := by
    have hxV := hW hx
    have hlt : (N x ∩ s).card < r := (mem_filter.mp hx).2
    have he : (V \ s).filter (fun y => y ∈ N x) = N x \ s := by
      ext y
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs x hxV h.1, h.2⟩, h.1⟩⟩
    rw [he]
    have := card_sdiff_add_card_inter (N x) s
    have := hdeg x hxV
    omega
  have hcount : d * W.card ≤ V.card := by
    apply le_of_mul_le_mul_left _ hd
    calc
      d * (d * W.card) = ∑ _ ∈ W, d * d := by simp; ring
      _ ≤ ∑ x ∈ W, ((V \ s).filter fun y => y ∈ N x).card := sum_le_sum hleft
      _ = ∑ y ∈ V \ s, (W.filter fun x => y ∈ N x).card := by
        simp_rw [count_filter]
        exact sum_comm
      _ ≤ ∑ _ ∈ V \ s, d := sum_le_sum hgain
      _ = d * (V \ s).card := by simp [mul_comm]
      _ ≤ d * V.card := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
  refine ⟨s ∪ W, union_subset hsub hW, ?_, ?_⟩
  · have hu := Nat.mul_le_mul_left d (card_union_le s W)
    rw [Nat.mul_add] at hu
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro x hx h
    have hn : x ∉ W := fun h' => h (mem_union_right _ h')
    have hr : r ≤ (N x ∩ s).card :=
      le_of_not_gt fun h' => hn (mem_filter.mpr ⟨hx, h'⟩)
    exact hr.trans (card_le_card (inter_subset_inter (Subset.refl _) subset_union_left))

/-- Two parity vectors with the same relative signs differ by a global flip. -/
theorem complement {I G : Type*} [AddCommGroup G] (v w : I → G) (i : I)
    (h : ∀ j, v j - v i = w j - w i) :
    ∀ j, v j - w j = v i - w i := by
  intro j
  calc
    _ = (v j - v i) - (w j - w i) + (v i - w i) := by abel
    _ = _ := by rw [h j, sub_self, zero_add]

/-- Recover a ratio of successive linear forms from a point of the square cover. -/
theorem ratio {F : Type*} [Field F] (a b D z : F)
    (ha : a ≠ 0) (h : D * z ^ 2 = a * b) :
    D * (z / a) ^ 2 = b / a := by
  field_simp
  simpa [mul_comm] using h

/-- The number of choices per query is bounded by the size of the kernel.
Here the entire group can be infinite. -/
theorem fiber {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H)
    (K s : Finset G) (hK : ∀ x, f x = 1 → x ∈ K) (c : H)
    (hs : ∀ x ∈ s, f x = c) : s.card ≤ K.card := by
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  refine card_le_card_of_injOn (fun x => x / a) ?_ ?_
  · intro x hx
    apply hK
    simp [hs x hx, hs a ha]
  · intro x _ y _ h
    exact div_left_inj.mp h

omit [DecidableEq α] in
/-- Degree weights bounded by the row-pair count control the second moment
when sampling partner columns. -/
theorem second (s : Finset α) (w : α → ℕ) (M : ℕ) (h : ∀ i ∈ s, w i ≤ M) :
    ∑ i ∈ s, w i ^ 2 ≤ M * ∑ i ∈ s, w i := by
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [sq]
  exact Nat.mul_le_mul_right _ (h i hi)

omit [DecidableEq α] in
/-- Count the directed incidences recorded while peeling. -/
theorem charge (s : Finset α) (links : α → Finset α) (E : α → α → ℕ)
    (D L : ℕ) (hc : ∀ i ∈ s, (links i).card ≤ L)
    (he : ∀ i ∈ s, ∀ j ∈ links i, E i j ≤ D) :
    ∑ i ∈ s, ∑ j ∈ links i, E i j ≤ s.card * L * D := by
  rw [mul_assoc]
  calc
    _ ≤ ∑ i ∈ s, L * D := by
      refine sum_le_sum fun i hi => ?_
      refine (sum_le_sum (he i hi)).trans ?_
      simpa using Nat.mul_le_mul_right D (hc i hi)
    _ = _ := by simp

#print axioms complement
#print axioms ratio
#print axioms fiber
#print axioms second
#print axioms charge
#print axioms add_credit
#print axioms anchors

end ProximityGap.PaleySeedCompression
