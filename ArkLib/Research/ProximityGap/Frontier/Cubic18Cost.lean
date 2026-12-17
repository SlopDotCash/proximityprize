/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget

/-! # Rectangular covers and Taylor parents (h,i,j,0)

Translating the upper part of a band gives an exact count at each displacement. -/
set_option autoImplicit false
namespace ProximityGap.Cubic18
open Finset SecondOrderBlockCounts CubicSupportBudget

/-- Count pairs a+b ≤ t, lo ≤ a+2b < hi, b < q. -/
def band (t lo hi q : ℕ) : ℕ :=
  (countBelow t hi - countBelow t lo) -
    (if q ≤ t then countBelow (t - q) (hi - 2 * q) -
      countBelow (t - q) (lo - 2 * q) else 0)

private theorem band_card (S : Finset (ℕ × ℕ)) (t lo hi q : ℕ)
    (hs : ∀ a b, (a,b) ∈ S ↔ a + b ≤ t ∧ lo ≤ a + 2*b ∧ a + 2*b < hi ∧ b < q) :
    S.card = band t lo hi q := by
  classical
  let U := (univ : Finset (Slice t lo hi))
  let p := fun x : Slice t lo hi => q ≤ x.val.2
  have low : (U.filter (fun x => ¬ p x)).card = S.card := by
    refine card_bij (fun (x : Slice t lo hi) _ => x.val) ?_
      (fun _ _ _ _ he => Subtype.ext he) ?_
    · intro x hx
      apply (hs x.val.1 x.val.2).mpr
      have hn := (mem_filter.mp hx).2
      exact ⟨x.property.1, x.property.2.1, x.property.2.2, lt_of_not_ge hn⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨hat,hl,hh,hb⟩ := (hs a b).mp hab
      exact ⟨⟨(a,b),hat,hl,hh⟩, mem_filter.mpr ⟨mem_univ _, not_le.mpr hb⟩, rfl⟩
  have high : (U.filter p).card =
      if q ≤ t then countBelow (t - q) (hi - 2 * q) -
        countBelow (t - q) (lo - 2 * q) else 0 := by
    split_ifs with hq
    · rw [← card_slice, ← card_univ]
      refine card_bij (s := U.filter p)
        (t := (univ : Finset (Slice (t-q) (lo-2*q) (hi-2*q))))
        (fun x hx => ⟨(x.val.1,x.val.2-q), by
          have hxq : q ≤ x.val.2 := (mem_filter.mp hx).2
          obtain ⟨ht, hl, hu⟩ := x.property
          dsimp only
          omega⟩) (fun _ _ => mem_univ _) ?_ ?_
      · intro x hx y hy he
        have hxq : q ≤ x.val.2 := (mem_filter.mp hx).2
        have hyq : q ≤ y.val.2 := (mem_filter.mp hy).2
        have h := congrArg Subtype.val he
        change (x.val.1, x.val.2 - q) = (y.val.1, y.val.2 - q) at h
        rw [Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 (by omega))
      · rintro ⟨⟨a,b⟩,hab⟩ _
        change a + b ≤ t - q ∧ lo - 2*q ≤ a + 2*b ∧ a + 2*b < hi - 2*q at hab
        obtain ⟨ht, hl, hu⟩ := hab
        refine ⟨⟨(a,b+q), by dsimp only; omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · change q ≤ b + q
          omega
        · exact Subtype.ext (Prod.ext rfl (Nat.add_sub_cancel b q))
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      have hxq : q ≤ x.val.2 := (mem_filter.mp hx).2
      have hx' := x.property.1
      omega
  have part := card_filter_add_card_filter_not (s := U) (p := p)
  rw [high, low, show U.card = countBelow t hi - countBelow t lo from
    (card_univ.trans (card_slice t lo hi))] at part
  unfold band
  rw [← part, Nat.add_sub_cancel_left]

def cols (W e T : ℕ) (f : ℕ → ℕ → ℕ) (t z q : ℕ) : ℕ :=
  if t < T then band t (W - z) (W + 1) (min (e + 1) q)
  else if q = 0 then 0 else window (f t) t (W - z) (W + 1) q (e + 1)

private theorem cols_eq (W e T : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ t < T, ∀ b, f t b = W - 2*b) (t z q : ℕ) :
    window (f t) t (W - z) (W + 1) q (e + 1) = cols W e T f t z q := by
  unfold cols
  by_cases ht : t < T
  · rw [ite_eq_left ht, ← low_eq e]
    unfold PositiveJetRank.count
    apply band_card
    intro a b
    simp only [mem_filter, PositiveJetSlots.mem_positiveSet, hf t ht]
    omega
  · rw [ite_eq_right ht]
    split_ifs with hq
    · subst q
      rw [← low_eq e]
      simp [PositiveJetRank.count]
    · rfl

set_option maxHeartbeats 1000000 in
theorem residual_eq (W e t z h i j : ℕ) (f : ℕ → ℕ)
    (hf : ∀ b, f b = W - 2*b) (he : i + j ≤ e)
    (ht : h+i+2*j ≤ t) (hw : h+2*i+2*j ≤ W) :
    (CubicTaylorParent.residualPairs e f t (W - z) W h i j 0).card =
      band (t - i - 2*j - h) (W - z - (2*i + j))
        (W + 1 - (2*i + 2*j + h)) (e + 1 - (i+j)) := by
  apply band_card
  intro a b
  simp only [CubicTaylorParent.residualPairs, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨_,ha,hb,hl,hw',_⟩
    omega
  · rintro ⟨ha,hl,hu,hb⟩
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, ?_⟩
    intro s r
    rw [hf]
    have hs := s.isLt
    have hr := r.isLt
    omega

def mixed (m W t z : ℕ) := W + m - (t + 3*z + 2)
def lin (m W e t z : ℕ) := W + m - (t + z + 2*e + 2)
def shift (m W e t z : ℕ) :=
  max (mixed m W t z)
    ((W + m - (z+t) + 2*(W-z) + lin m W e t z - (2*t+1)) / 3)
def quad (m W t z : ℕ) := 2 * (W + m - (z+t)) - (W + z + 2)

def top (m W e T t z : ℕ) : ℕ :=
  if t < T then
    let b := mixed m W t z
    let r := countBelow t (W+m-(z+t)) - countBelow t (W-(z+t))
    let c := band t (W-z) (W+1) (e+1)
    let x := PositiveJetCoverRank.highCount t (W-(z+t)) (W+m-(z+t)) 0 b +
      band t (W-z) (W+1) (min (e+1) b)
    if x < min r c then b else if r ≤ c then 0 else t+1
  else if t+2*z < 184 then t+1 else max (mixed m W t z) (12-z)

def valid (W e T t h i j : ℕ) : Prop :=
  t < T ∧ 0 < h+i+2*j ∧ h+i+2*j ≤ t ∧ h+2*i+2*j ≤ W ∧ i+j ≤ e

instance (W e T t h i j : ℕ) : Decidable (valid W e T t h i j) := by
  unfold valid
  infer_instance

def plan (W e T t h i j : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if valid W e T t h i j then some (h,i,j,0) else none

def parent (m W e T t z : ℕ) :=
  plan W e T t (lin m W e t z) (shift m W e t z) (quad m W t z)

def evalBlock (m W e T : ℕ) (f : ℕ → ℕ → ℕ) (t z q h i j : ℕ) :=
  let pay := PositiveJetCoverRank.highCount t (W-(z+t)) (W+m-(z+t)) 0 q +
    cols W e T f t z q
  if valid W e T t h i j then
    min pay (cols W e T f t z (e+1) +
      countBelow (t-i-2*j-h) (W+m-(z+t)-(i+2*j+h)) -
      band (t-i-2*j-h) (W-z-(2*i+j)) (W+1-(2*i+2*j+h)) (e+1-(i+j)))
  else pay

theorem eval_eq (m W e T : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ t < T, ∀ b, f t b = W - 2*b) (t z q h i j : ℕ) :
    CubicParentGrade.blockCost m W e (f t) t z (0,q) (plan W e T t h i j) =
      evalBlock m W e T f t z q h i j := by
  rw [block_eq]
  by_cases hv : valid W e T t h i j
  · have hcopy := hv
    obtain ⟨ha, _, ht, hw, he⟩ := hcopy
    have hr := residual_eq W e t z h i j (f t) (hf t ha) he ht hw
    simp only [plan, ite_eq_left hv, block, evalBlock, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      hr, cols_eq W e T f hf]
  · simp only [plan, ite_eq_right hv, block, evalBlock, cols_eq W e T f hf]

def fast (m W e T : ℕ) (f : ℕ → ℕ → ℕ) (t z : ℕ) :=
  evalBlock m W e T f t z (top m W e T t z)
    (lin m W e t z) (shift m W e t z) (quad m W t z)

theorem block_cost (m W e T : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ t < T, ∀ b, f t b = W - 2*b) (t z : ℕ) :
    CubicParentGrade.blockCost m W e (f t) t z (0,top m W e T t z) (parent m W e T t z) =
      fast m W e T f t z :=
  eval_eq m W e T f hf t z _ _ _ _

end ProximityGap.Cubic18
