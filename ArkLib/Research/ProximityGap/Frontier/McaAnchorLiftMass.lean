/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftBase

/-! # Counting flat masks with bounded sibling differences

Pack a mask into the digit at `count + 256 * cost`. The stride separates all
possible counts, and a digit has room for the entire mask space. The dynamic
program needs only the remaining depth and the accumulated path sum. At each
fork there are three child occupancies, with two orientations of a singleton.
-/

set_option autoImplicit false
namespace ProximityGap.McaAnchorLift
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open scoped Classical

private def radix : ℕ := 2^256
private def stride : ℕ := 256
private def idx (k : ℕ) : ℕ := 130 + stride * k
private def modulus : ℕ := radix ^ (idx 4 + 1)

/-- Combine children grouped by occupancy. The diagonal has zero cost, adjacent
occupancies cost one, and the two extreme occupancies cost two. -/
private def mergeMass (a b c : ℕ) : ℕ :=
  let u := a
  let v := 2 * radix * b
  let w := radix^2 * c
  let q := radix^stride
  u*u + v*v + w*w + 2*q*v*(u+w) + 2*q^2*(u*w)

private def packed : ℕ → ℕ → ℕ
  | 0, x => if x = 7 then 1 else 0
  | d+1, x => mergeMass (packed d x) (packed d (x+1)) (packed d (x+2)) % modulus

private def digit (n k : ℕ) : ℕ := n / radix ^ idx k % radix

private def readMass (n : ℕ) : ℕ :=
  digit n 0 + digit n 1 + digit n 2 + digit n 3 + digit n 4

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem computed :
    readMass (packed 6 0 + radix * packed 6 1) =
      104622421125258385873677417262086725158616 := by
  decide +kernel

/-- Replacing each row by its low digits preserves all five requested counts. -/
private def exactMass : ℕ → ℕ → ℕ
  | 0, x => if x = 7 then 1 else 0
  | d+1, x => mergeMass (exactMass d x) (exactMass d (x+1)) (exactMass d (x+2))

private theorem packed_correct (d x : ℕ) : packed d x ≡ exactMass d x [MOD modulus] := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [packed, exactMass]
    apply (Nat.mod_modEq _ _).trans
    dsimp only [mergeMass]
    have ha := ih x
    have hb := (ih (x+1)).mul_left (2 * radix)
    have hc := (ih (x+2)).mul_left (radix^2)
    exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add
      ((hb.mul_left _).mul (ha.add hc))).add ((ha.mul hc).mul_left _)

private theorem digit_eq {u v k : ℕ} (h : u ≡ v [MOD modulus]) (hk : k ≤ 4) :
    digit u k = digit v k := by
  have hv : radix ^ idx k * radix ∣ modulus := by
    rw [← pow_succ, modulus]
    exact Nat.pow_dvd_pow _ (by unfold idx stride; omega)
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (· / radix ^ idx k) (h.of_dvd hv)

private def gap (a b : Choice) : ℕ := (occ a - occ b) + (occ b - occ a)

/-- Expand the three occupancy classes back to ordered pairs of choices. -/
private theorem merge_eq_sum (f : ℕ → ℕ) (x : ℕ) :
    mergeMass (f x) (f (x+1)) (f (x+2)) =
      ∑ a : Choice, ∑ b : Choice,
        (radix^(occ a) * radix^(occ b) * (radix^stride)^gap a b) *
          (f (x+occ a) * f (x+occ b)) := by
  unfold mergeMass
  generalize radix = B
  generalize B^stride = q
  simp [Fin.sum_univ_four, gap, occ]
  ring

/-- Descendant cost on the census layout, excluding the edge above the root. -/
private def tailCost : (t : Tree) → Tail t → ℕ
  | .leaf _ _, _ => 0
  | .fork l r, c => gap c.1.1 c.2.1 + (tailCost l c.1.2 + tailCost r c.2.2)

private def weight (t : Tree) (c : Tail t) := size t c + stride * tailCost t c

private theorem combine (t : Tree) (x y : ℕ) (a b : Choice) :
    (∑ l : Tail t, ∑ r : Tail t,
      if accepted t (x+occ a) (y+occ b) l && accepted t (x+occ b) (y+occ a) r then
        radix ^ weight (.fork t t) ((a,l),(b,r)) else 0) =
    (radix^(occ a) * radix^(occ b) * (radix^stride)^gap a b) *
      ((∑ l : Tail t, if accepted t (x+occ a) (y+occ b) l then radix ^ weight t l else 0) *
       (∑ r : Tail t, if accepted t (x+occ b) (y+occ a) r then radix ^ weight t r else 0)) := by
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  cases accepted t (x+occ a) (y+occ b) l <;> cases accepted t (x+occ b) (y+occ a) r <;>
    simp [weight, size, tailCost, mul_add, pow_add, pow_mul]
  ac_rfl

private abbrev target (d : ℕ) := shape d (flat d 7) none

/-- The second signature is unrestricted. Its inherited sum can therefore be
arbitrary in the induction, even though negation exchanges sibling occupancies. -/
private theorem exactMass_eq_sum (d x y : ℕ) :
    exactMass d x = ∑ c : Tail (target d),
      if accepted (target d) x y c then radix ^ weight (target d) c else 0 := by
  induction d generalizing x y with
  | zero =>
    change (if x = 7 then 1 else 0) = ∑ _ : Unit,
      if decide (x = 7) && true then radix ^ (0 + stride * 0) else 0
    simp
  | succ d ih =>
    let t := target d
    change _ = ∑ c : (Choice × Tail t) × (Choice × Tail t),
      if accepted t (x + occ c.1.1) (y + occ c.2.1) c.1.2 &&
        accepted t (x + occ c.2.1) (y + occ c.1.1) c.2.2 then
          radix ^ weight (.fork t t) c else 0
    rw [exactMass, merge_eq_sum]
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := (univ : Finset (Tail t)))]
    apply sum_congr rfl
    intro b _
    rw [combine, ← ih, ← ih]

private theorem cost_map (d : ℕ) (m : Mask d) :
    tailCost (target d) (maskEquiv d (flat d 7) none m).2 = cost d m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases m with ⟨a,l,r⟩
    let e := maskEquiv d (flat d 7) none
    change gap (e l).1 (e r).1 +
      (tailCost (target d) (e l).2 + tailCost (target d) (e r).2) = _
    simp only [e, root_map, ih]
    rfl

private def key (d : ℕ) (m : Mask d) := count d m + stride * cost d m

private noncomputable def pool (d : ℕ) : Finset (Mask d) :=
  univ.filter fun m => root d m ≤ 1 ∧ (signatures d m).1 = flat d 7

/-- The two allowed root choices contribute once each. In particular only one
orientation of a singleton is allowed at the root. -/
private theorem pool_mass (d : ℕ) :
    (∑ m ∈ pool d, radix ^ key d m) = exactMass d 0 + radix * exactMass d 1 := by
  let t := target d
  rw [pool, sum_filter]
  calc
    _ = ∑ z : Choice × Tail t, if z.1 ≤ 1 ∧ fullAccepted t z then
        radix ^ (occ z.1 + weight t z.2) else 0 := by
      apply Fintype.sum_equiv (maskEquiv d (flat d 7) none)
      intro m
      have he : key d m = occ (root d m) +
          weight t (maskEquiv d (flat d 7) none m).2 := by
        unfold key weight
        rw [← cost_map, ← count_map d (flat d 7) none m, fullSize, root_map, add_assoc]
      simp only [he, t, target, fullAccepted, root_map, accepted_iff, fits, and_true, signatures]
    _ = ∑ a : Choice, if a ≤ 1 then radix^(occ a) * exactMass d (occ a) else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [exactMass_eq_sum d (occ a) (occ a)]
      by_cases ha : a ≤ 1 <;> simp [ha, fullAccepted, pow_add, mul_sum, t]
    _ = _ := by simp [Fin.sum_univ_four, occ]

private theorem count_bound (d : ℕ) (m : Mask d) : count d m + 2 ≤ 4 * 2^d := by
  have ho (a : Choice) : occ a ≤ 2 := by unfold occ; split_ifs <;> decide
  induction d with
  | zero =>
    change occ m + 2 ≤ 4 * 2^0
    have := ho m
    omega
  | succ d ih =>
    rcases m with ⟨a,l,r⟩
    rw [count, pow_succ]
    have := ho a
    have hl := ih l
    have hr := ih r
    omega

private theorem pool_room : (pool 6).card < radix := by
  have h : (pool 6).card ≤ Fintype.card (Mask 6) := card_le_univ _
  rw [Fintype.card_congr (maskEquiv 6 (flat 6 7) none), card_masks] at h
  exact h.trans_lt (by decide +kernel)

/-- The coefficient of the requested digit is a fiber of the original finset.
No two counts can occupy the same digit at different costs. -/
private theorem digit_masks (k : ℕ) (hk : k ≤ 4) :
    digit (packed 6 0 + radix * packed 6 1) k =
      (masks.filter fun m => cost 6 m = k).card := by
  have h := (packed_correct 6 0).add ((packed_correct 6 1).mul_left radix)
  rw [digit_eq h hk, ← pool_mass, digit, digit_count _ _ _ _ pool_room]
  unfold pool masks
  rw [filter_filter, filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro m _
  have he : key 6 m = idx k ↔ count 6 m = 130 ∧ cost 6 m ≤ 4 ∧ cost 6 m = k := by
    have hm := count_bound 6 m
    unfold key idx stride
    omega
  simp only [he, and_assoc]

private theorem readMass_eq_sum (n : ℕ) : readMass n = ∑ k ∈ range 5, digit n k := by
  norm_num [readMass, sum_range_succ]

private theorem masks_card :
    masks.card = 104622421125258385873677417262086725158616 := by
  have h : (masks : Set (Mask 6)).MapsTo (cost 6) (range 5) := by
    intro m
    change m ∈ masks → cost 6 m ∈ range 5
    rw [masks, mem_filter, mem_range]
    exact fun hm => Nat.lt_succ_of_le hm.2.2.2.2
  rw [card_eq_sum_card_fiberwise h, ← computed, readMass_eq_sum]
  exact sum_congr rfl fun k hk => (digit_masks k (Nat.le_of_lt_succ (mem_range.mp hk))).symm

/-- Enough flat, bounded-cost masks for 256 buckets of the stated size. -/
theorem mass_lower : 256 * (2^128 + 256) ≤ masks.card := by
  rw [masks_card]
  decide

#print axioms mass_lower
end ProximityGap.McaAnchorLift
