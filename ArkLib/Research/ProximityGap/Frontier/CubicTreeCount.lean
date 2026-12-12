/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Uniform selection counts for the cubic locator construction

Each node of an ordered complete binary tree carries a selection bit.
A balanced selection has the same number of selected nodes on every path.
The recurrence packs the number of balanced selections of each size into
one natural number. The arithmetic at nine levels uses kernel reduction.
Identifying the nodes with roots of unity is a separate step.
-/

namespace ProximityGap.CubicTreeCount

open Finset

/-- A selection of nodes on a complete tree with `d` levels. -/
def Tree : ℕ → Type
  | 0 => Unit
  | d + 1 => Bool × Tree d × Tree d

instance treeFintype : (d : ℕ) → Fintype (Tree d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 =>
    let _ := treeFintype d
    inferInstanceAs (Fintype (Bool × Tree d × Tree d))

/-- Total number of selected nodes. -/
def size : (d : ℕ) → Tree d → ℕ
  | 0, _ => 0
  | d + 1, t => t.1.toNat + (size d t.2.1 + size d t.2.2)

/-- A direction at each node, including a redundant last choice at a leaf. -/
def Path : ℕ → Type
  | 0 => Unit
  | d + 1 => Bool × Path d

/-- Number of selected nodes visited by a path. -/
def pathCount : (d : ℕ) → Tree d → Path d → ℕ
  | 0, _, _ => 0
  | d + 1, t, p =>
    t.1.toNat + pathCount d (if p.1 then t.2.1 else t.2.2) p.2

/-- Check each root-to-leaf count against target `u`, given `x` selected ancestors. -/
def accepted (u : ℕ) : (d : ℕ) → ℕ → Tree d → Bool
  | 0, x, _ => decide (x = u)
  | d + 1, x, t =>
    accepted u d (x + t.1.toNat) t.2.1 && accepted u d (x + t.1.toNat) t.2.2

theorem accepted_iff (u d x : ℕ) (t : Tree d) :
    accepted u d x t = true ↔ ∀ p : Path d, x + pathCount d t p = u := by
  induction d generalizing x with
  | zero =>
    change decide (x = u) = true ↔ ∀ _ : Unit, x + 0 = u
    simp
  | succ d ih =>
    change _ ↔ ∀ p : Bool × Path d,
      x + (t.1.toNat + pathCount d (if p.1 then t.2.1 else t.2.2) p.2) = u
    rw [accepted, Bool.and_eq_true, ih, ih]
    constructor
    · rintro ⟨hl, hr⟩ ⟨b, p⟩
      rw [← Nat.add_assoc]
      cases b
      · exact hr p
      · exact hl p
    · intro h
      exact ⟨fun p => (Nat.add_assoc ..).trans (h (true, p)),
             fun p => (Nat.add_assoc ..).trans (h (false, p))⟩

/-- For a selected root multiply by the radix and increase the ancestor count.
In either case the two ordered subtrees contribute independently. -/
def mass (B u : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x = u then 1 else 0
  | d + 1, x => B * (mass B u d (x + 1)) ^ 2 + (mass B u d x) ^ 2

private theorem pair_sum {T : Type} [Fintype T] (B a : ℕ) (w : T → ℕ) (ok : T → Bool) :
    (∑ l : T, ∑ r : T, if ok l && ok r then B ^ (a + (w l + w r)) else 0) =
    B^a * (∑ t : T, if ok t then B^(w t) else 0)^2 := by
  rw [pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  cases ok l <;> cases ok r <;> simp [pow_add]

/-- The recurrence enumerates every accepted selection with its size weight. -/
theorem mass_eq_sum (B u d x : ℕ) :
    mass B u d x = ∑ t : Tree d, if accepted u d x t then B ^ size d t else 0 := by
  induction d generalizing x with
  | zero =>
    change _ = ∑ _ : Unit, if decide (x = u) then B^0 else 0
    simp [mass]
  | succ d ih =>
    change _ = ∑ t : Bool × Tree d × Tree d,
      if accepted u d (x + t.1.toNat) t.2.1 && accepted u d (x + t.1.toNat) t.2.2
      then B ^ (t.1.toNat + (size d t.2.1 + size d t.2.2)) else 0
    simp only [Fintype.sum_prod_type, pair_sum, Fintype.sum_bool]
    simp [mass, ih]

-- The radix argument is adapted from QuotientSignatureCensus.digit_count.
/-- A weighted finite count can be packed into a natural number without carries.
The digit at m counts selections having exactly m sites. -/
private theorem digit_count {α : Type} (s : Finset α) (w : α → ℕ) (B m : ℕ) (hB : s.card < B) :
    (∑ x ∈ s, B^(w x)) / B^m % B = (s.filter fun x => w x = m).card := by
  classical
  have hpos : 0 < B := Nat.zero_lt_of_lt hB
  let low := ∑ x ∈ s, if w x < m then B^(w x) else 0
  let high := ∑ x ∈ s, if m < w x then B^(w x-(m+1)) else 0
  let middle := (s.filter fun x => w x = m).card
  have hm : middle = ∑ x ∈ s, if w x = m then 1 else 0 := by simp [middle, sum_boole]
  have expand : (∑ x ∈ s, B^(w x)) = low + (middle + high*B)*B^m := by
    dsimp only [low, high]
    rw [hm, Nat.add_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases lt_trichotomy (w x) m with hl | he | hh
    · simp [hl, hl.ne, not_lt.mpr hl.le]
    · simp [he]
    · simp only [not_lt_of_ge hh.le, hh.ne', hh, ite_false, ite_true, zero_mul, zero_add]
      nth_rw 1 [show w x = (w x-(m+1)) + (m+1) by omega]
      rw [pow_add, pow_succ']
      ac_rfl
  have hlow : low < B^m := by
    cases m with
    | zero => simp [low]
    | succ k =>
      calc
        low ≤ s.card * B^k := by
          apply sum_le_card_nsmul
          intro x _
          split
          · exact Nat.pow_le_pow_right hpos (by omega)
          · exact Nat.zero_le _
        _ < B * B^k := Nat.mul_lt_mul_of_pos_right hB (pow_pos hpos _)
        _ = B^(k+1) := (pow_succ' ..).symm
  have hmid : middle < B := (card_filter_le ..).trans_lt hB
  rw [expand, Nat.add_mul_div_right _ _ (pow_pos hpos _), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]

/-- The finite set of balanced selections on `d` levels, of size `m` and path count `u`. -/
def balanced (d u m : ℕ) : Finset (Tree d) :=
  univ.filter fun t => accepted u d 0 t = true ∧ size d t = m

theorem mem_balanced {d u m : ℕ} {t : Tree d} :
    t ∈ balanced d u m ↔ (∀ p : Path d, pathCount d t p = u) ∧ size d t = m := by
  simp [balanced, accepted_iff]

theorem balanced_card (d u m B : ℕ) (hB : Fintype.card (Tree d) < B) :
    (balanced d u m).card = mass B u d 0 / B^m % B := by
  let s := univ.filter fun t : Tree d => accepted u d 0 t = true
  have hs : s.card < B := (card_filter_le ..).trans_lt (by simpa using hB)
  have e := digit_count s (size d) B m hs
  rw [mass_eq_sum, ← sum_filter]
  simpa [s, balanced, filter_filter] using e.symm

/-- Number of bits in a selection. -/
def nodes : ℕ → ℕ
  | 0 => 0
  | d + 1 => 1 + (nodes d + nodes d)

theorem tree_card (d : ℕ) : Fintype.card (Tree d) = 2 ^ nodes d := by
  induction d with
  | zero =>
    change Fintype.card Unit = 2^0
    simp
  | succ d ih =>
    change Fintype.card (Bool × Tree d × Tree d) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ih, nodes,
      pow_add, pow_add, pow_one]

/-- Exact number of size-132 selections with three nodes on every path at nine levels. -/
theorem cubic_tree_population :
    (balanced 9 3 132).card = 780065740149614783437684101026995903093214576 := by
  rw [balanced_card _ _ _ (2^512) (by rw [tree_card]; decide +kernel)]
  decide +kernel

/-- Every signature into 512 classes has a class with at least the claimed population. -/
theorem exists_large_fiber (signature : Tree 9 → Fin 512) :
    ∃ s, 1523565898729716373901726759818351373228935 ≤
      ((balanced 9 3 132).filter fun t => signature t = s).card := by
  have h : (univ : Finset (Fin 512)).card * 1523565898729716373901726759818351373228934 <
      (balanced 9 3 132).card := by
    rw [card_univ, Fintype.card_fin, cubic_tree_population]
    decide
  obtain ⟨s, _, hs⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := signature) (fun _ _ => mem_univ _) h
  exact ⟨s, hs⟩

#print axioms cubic_tree_population
#print axioms exists_large_fiber

end ProximityGap.CubicTreeCount
