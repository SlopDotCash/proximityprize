/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Combinatorial 8-tree counts and overlap upper bounds on `μ₁₂₈ \ μ₁₆`

The 112 non-reserved exponents in `Fin 128` (`8 ∤ j`) partition into 8 disjoint depth-2
reciprocal-pair trees (`14` exponents, `4` odd leaves each). This module proves:

1. Exact singleton counts at degree `17` for the balanced signature `W₃₂` (`8 × (1,1,1,1)`),
   the weight-30 signatures `W₃₀` (`7 × (1,1,1,1)` + one `(0,0,1,1)` or `(1,1,0,0)`),
   and the weight-34 signatures `W₃₄` (`7 × (1,1,1,1)` + one `(1,1,2,2)` or `(2,2,1,1)`).
2. Exact shift-64 2-tree block-weight invariance and shift-32/96 4-tree half-weight
   invariance (used in `ListCongruenceEighthR16` to show zero overlap inside each `μ₄`-coset of
   anchors).
3. Kernel-verified radix-packed binary-trie meet-in-the-middle DP upper bounds on all
   remaining pairwise anchor overlaps (`W₃₂` across all 120 anchor pairs via 8 tracked leaves;
   `W₃₀` and `W₃₄` across all 16 cross-coset anchor pairs via 6 tracked leaves).
-/

namespace ProximityGap.ListCongruenceEighthDP

open Finset

set_option maxRecDepth 8000
set_option linter.style.longFile 1700

/-- A weighted finite count can be packed into a natural number without carries.
The digit at `m` counts elements having weight `m`. -/
theorem digit_count {α : Type} (s : Finset α) (w : α → ℕ) (B m : ℕ) (hB : s.card < B) :
    (∑ x ∈ s, B ^ (w x)) / B ^ m % B = (s.filter fun x => w x = m).card := by
  classical
  have hpos : 0 < B := Nat.zero_lt_of_lt hB
  let low := ∑ x ∈ s, if w x < m then B ^ (w x) else 0
  let high := ∑ x ∈ s, if m < w x then B ^ (w x - (m + 1)) else 0
  let middle := (s.filter fun x => w x = m).card
  have hm : middle = ∑ x ∈ s, if w x = m then 1 else 0 := by simp [middle, sum_boole]
  have expand : (∑ x ∈ s, B ^ (w x)) = low + (middle + high * B) * B ^ m := by
    dsimp only [low, high]
    rw [hm, Nat.add_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases lt_trichotomy (w x) m with hl | he | hh
    · simp [hl, hl.ne, not_lt.mpr hl.le]
    · simp [he]
    · simp only [not_lt_of_ge hh.le, hh.ne', hh, ite_false, ite_true, zero_mul, zero_add]
      nth_rw 1 [show w x = (w x - (m + 1)) + (m + 1) by omega]
      rw [pow_add, pow_succ']
      ac_rfl
  have hlow : low < B ^ m := by
    cases m with
    | zero => simp [low]
    | succ k =>
      calc
        low ≤ s.card * B ^ k := by
          apply sum_le_card_nsmul
          intro x _
          split
          · exact Nat.pow_le_pow_right hpos (by omega)
          · exact Nat.zero_le _
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right hB (pow_pos hpos _)
        _ = B ^ (k + 1) := (pow_succ' ..).symm
  have hmid : middle < B := (card_filter_le ..).trans_lt hB
  rw [expand, Nat.add_mul_div_right _ _ (pow_pos hpos _), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]

/-- The 16 reserved anchor exponents (`8 ∣ j`) inside `Fin 128`. -/
def anchor (a : Fin 16) : Fin 128 := ⟨8 * a.val, by omega⟩

/-- The reserved subgroup `μ₁₆ ⊂ μ₁₂₈` in exponent coordinates. -/
def reserve : Finset (Fin 128) := univ.filter fun j => j.val % 8 = 0

theorem anchor_injective : Function.Injective anchor := by
  intro a b h
  ext
  have := congrArg Fin.val h
  simp [anchor] at this
  omega

theorem mem_reserve_iff (j : Fin 128) : j ∈ reserve ↔ ∃ a : Fin 16, anchor a = j := by
  simp only [reserve, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨⟨j.val / 8, by omega⟩, Fin.ext ?_⟩
    simp [anchor]; omega
  · rintro ⟨a, rfl⟩
    simp [anchor]

theorem reserve_card : reserve.card = 16 := by decide +kernel

/-- Explicit enumeration of the 14 elements of tree `t : Fin 8` (`u = 2t + 1`).
Pairs `0..6` are root `{4u, 128-4u}`, left `{2u, 128-2u}`, right `{64-2u, 64+2u}`,
and the four leaves `LL, LR, RL, RR`. -/
def treeElem (t : Fin 8) (i : Fin 14) : Fin 128 :=
  let u := 2 * t.val + 1
  match i.val with
  | 0  => ⟨4 * u, by omega⟩
  | 1  => ⟨128 - 4 * u, by omega⟩
  | 2  => ⟨2 * u, by omega⟩
  | 3  => ⟨128 - 2 * u, by omega⟩
  | 4  => ⟨64 - 2 * u, by omega⟩
  | 5  => ⟨64 + 2 * u, by omega⟩
  | 6  => ⟨u, by omega⟩
  | 7  => ⟨128 - u, by omega⟩
  | 8  => ⟨64 - u, by omega⟩
  | 9  => ⟨64 + u, by omega⟩
  | 10 => ⟨32 - u, by omega⟩
  | 11 => ⟨96 + u, by omega⟩
  | 12 => ⟨32 + u, by omega⟩
  | _  => ⟨96 - u, by omega⟩

theorem treeElem_inj {t₁ t₂ : Fin 8} {i₁ i₂ : Fin 14} (h : treeElem t₁ i₁ = treeElem t₂ i₂) :
    t₁ = t₂ ∧ i₁ = i₂ := by
  have hall : ∀ (a b : Fin 8) (c d : Fin 14), treeElem a c = treeElem b d → a = b ∧ c = d := by
    decide +kernel
  exact hall t₁ t₂ i₁ i₂ h

theorem treeElem_not_mem_reserve (t : Fin 8) (i : Fin 14) : treeElem t i ∉ reserve := by
  have hall : ∀ (a : Fin 8) (b : Fin 14), (treeElem a b).val % 8 ≠ 0 := by decide +kernel
  simp only [reserve, mem_filter, mem_univ, true_and]
  exact hall t i

theorem exists_treeElem_of_not_mem_reserve (j : Fin 128) (hj : j ∉ reserve) :
    ∃ t : Fin 8, ∃ i : Fin 14, treeElem t i = j := by
  have hall : ∀ x : Fin 128, x.val % 8 ≠ 0 → ∃ t : Fin 8, ∃ i : Fin 14, treeElem t i = x := by
    decide +kernel
  exact hall j (by simpa [reserve] using hj)

/-- Choice of subsets across the 7 reciprocal pairs of one 4-leaf tree. -/
structure LocalMask where
  r  : Fin 4
  l  : Fin 4
  ri : Fin 4
  ll : Fin 4
  lr : Fin 4
  rl : Fin 4
  rr : Fin 4
deriving DecidableEq, Repr

/-- Equivalence between `LocalMask` and a 7-tuple of `Fin 4`. -/
def localMaskEquiv :
    LocalMask ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun m := (m.r, m.l, m.ri, m.ll, m.lr, m.rl, m.rr)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv m := by cases m; rfl
  right_inv _ := rfl

instance : Fintype LocalMask := Fintype.ofEquiv _ localMaskEquiv.symm

/-- Number of selected elements in a 2-bit pair choice. -/
def pop2 (c : Fin 4) : ℕ :=
  if c.val = 0 then 0 else if c.val = 3 then 2 else 1

/-- Lower bit of a 2-bit pair choice. -/
def bit0 (c : Fin 4) : Bool := c.val % 2 == 1

/-- Upper bit of a 2-bit pair choice. -/
def bit1 (c : Fin 4) : Bool := c.val / 2 == 1

/-- Degree (subset cardinality) of a local tree mask. -/
def localDeg (m : LocalMask) : ℕ :=
  pop2 m.r + pop2 m.l + pop2 m.ri + pop2 m.ll + pop2 m.lr + pop2 m.rl + pop2 m.rr

/-- Leaf multiplicity at local leaf `k ∈ Fin 4` (`LL, LR, RL, RR`). -/
def localLeaf (m : LocalMask) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => pop2 m.r + pop2 m.l + pop2 m.ll
  | 1 => pop2 m.r + pop2 m.l + pop2 m.lr
  | 2 => pop2 m.r + pop2 m.ri + pop2 m.rl
  | _ => pop2 m.r + pop2 m.ri + pop2 m.rr

/-- Extract the 2-bit choice for pair `p : Fin 7`. -/
def pairChoice (m : LocalMask) (p : Fin 7) : Fin 4 :=
  match p.val with
  | 0 => m.r
  | 1 => m.l
  | 2 => m.ri
  | 3 => m.ll
  | 4 => m.lr
  | 5 => m.rl
  | _ => m.rr

/-- Whether element `i : Fin 14` is selected by `m : LocalMask`. -/
def localHasBit (m : LocalMask) (i : Fin 14) : Bool :=
  let c := pairChoice m ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then bit0 c else bit1 c

/-- Subset of `Fin 128` selected inside tree `t` by `m`. -/
def treeFinset (t : Fin 8) (m : LocalMask) : Finset (Fin 128) :=
  (univ.filter fun i : Fin 14 => localHasBit m i = true).image (treeElem t)

/-- A global mask chooses one `LocalMask` for each of the 8 trees. -/
abbrev GlobalMask := Fin 8 → LocalMask

/-- Full subset of `Fin 128 \ reserve` represented by a `GlobalMask`. -/
def toFinset (x : GlobalMask) : Finset (Fin 128) :=
  univ.biUnion fun t : Fin 8 => treeFinset t (x t)

private theorem sum_fin14_eq (f : Fin 14 → ℕ) :
    ∑ i : Fin 14, f i =
      (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) +
      (f 8 + f 9) + (f 10 + f 11) + (f 12 + f 13) := by
  have h : (univ : Finset (Fin 14)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide +kernel
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

private theorem localHasBit_card_eq (m : LocalMask) :
    (univ.filter fun i : Fin 14 => localHasBit m i = true).card = localDeg m := by
  have pair_cnt (c : Fin 4) :
      (if bit0 c = true then 1 else 0) + (if bit1 c = true then 1 else 0) = pop2 c := by
    fin_cases c <;> decide
  rw [Finset.card_filter, sum_fin14_eq]
  change ((if bit0 m.r = true then 1 else 0) + (if bit1 m.r = true then 1 else 0)) +
    ((if bit0 m.l = true then 1 else 0) + (if bit1 m.l = true then 1 else 0)) +
    ((if bit0 m.ri = true then 1 else 0) + (if bit1 m.ri = true then 1 else 0)) +
    ((if bit0 m.ll = true then 1 else 0) + (if bit1 m.ll = true then 1 else 0)) +
    ((if bit0 m.lr = true then 1 else 0) + (if bit1 m.lr = true then 1 else 0)) +
    ((if bit0 m.rl = true then 1 else 0) + (if bit1 m.rl = true then 1 else 0)) +
    ((if bit0 m.rr = true then 1 else 0) + (if bit1 m.rr = true then 1 else 0)) = localDeg m
  rw [pair_cnt, pair_cnt, pair_cnt, pair_cnt, pair_cnt, pair_cnt, pair_cnt]
  rfl

theorem treeFinset_card (t : Fin 8) (m : LocalMask) :
    (treeFinset t m).card = localDeg m := by
  unfold treeFinset
  rw [card_image_of_injective _ (fun _ _ h => (treeElem_inj h).2)]
  exact localHasBit_card_eq m

theorem treeFinset_disjoint {t₁ t₂ : Fin 8} (h : t₁ ≠ t₂) (m₁ m₂ : LocalMask) :
    Disjoint (treeFinset t₁ m₁) (treeFinset t₂ m₂) := by
  rw [Finset.disjoint_left]
  intro j h₁ h₂
  obtain ⟨i₁, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨i₂, _, he⟩ := mem_image.mp h₂
  exact h (treeElem_inj he).1.symm

theorem toFinset_card (x : GlobalMask) :
    (toFinset x).card = ∑ t : Fin 8, localDeg (x t) := by
  unfold toFinset
  rw [card_biUnion (fun _ _ _ _ h => treeFinset_disjoint h _ _)]
  exact sum_congr rfl fun t _ => treeFinset_card t (x t)

theorem toFinset_disjoint_reserve (x : GlobalMask) : Disjoint (toFinset x) reserve := by
  rw [Finset.disjoint_left]
  intro j hj
  obtain ⟨t, _, hjt⟩ := mem_biUnion.mp hj
  obtain ⟨i, _, rfl⟩ := mem_image.mp hjt
  exact treeElem_not_mem_reserve t i

theorem mem_toFinset_treeElem (x : GlobalMask) (t : Fin 8) (i : Fin 14) :
    treeElem t i ∈ toFinset x ↔ localHasBit (x t) i = true := by
  simp only [toFinset, mem_biUnion, mem_univ, true_and, treeFinset, mem_image, mem_filter]
  constructor
  · rintro ⟨t', i', hi', he⟩
    obtain ⟨rfl, rfl⟩ := treeElem_inj he
    exact hi'
  · intro hi
    exact ⟨t, i, hi, rfl⟩

private theorem pair_ext {c₁ c₂ : Fin 4} (h0 : bit0 c₁ = bit0 c₂) (h1 : bit1 c₁ = bit1 c₂) :
    c₁ = c₂ := by
  revert c₁ c₂ h0 h1; decide

theorem toFinset_injective : Function.Injective toFinset := by
  intro x y hxy
  funext t
  have hb (i : Fin 14) : localHasBit (x t) i = localHasBit (y t) i := by
    have h1 := mem_toFinset_treeElem x t i
    have h2 := mem_toFinset_treeElem y t i
    rw [hxy] at h1
    cases hx : localHasBit (x t) i <;> cases hy : localHasBit (y t) i <;> simp_all
  have hp (p : Fin 7) : pairChoice (x t) p = pairChoice (y t) p := by
    apply pair_ext
    · simpa [localHasBit] using hb ⟨2 * p.val, by omega⟩
    · have h := hb ⟨2 * p.val + 1, by omega⟩
      have hd : (2 * p.val + 1) / 2 = p.val := by omega
      have hm : (2 * p.val + 1) % 2 = 1 := by omega
      simpa [localHasBit, hd, hm] using h
  cases hx : x t
  cases hy : y t
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have h4 := hp 4; have h5 := hp 5; have h6 := hp 6
  simp only [pairChoice, hx, hy] at h0 h1 h2 h3 h4 h5 h6
  subst h0 h1 h2 h3 h4 h5 h6
  rfl

/-- Encode two Boolean flags into a 2-bit choice in `Fin 4`. -/
def mkPair (b0 b1 : Bool) : Fin 4 :=
  match b0, b1 with
  | false, false => 0
  | true, false => 1
  | false, true => 2
  | true, true => 3

private theorem bit0_mkPair (b0 b1 : Bool) : bit0 (mkPair b0 b1) = b0 := by
  cases b0 <;> cases b1 <;> decide

private theorem bit1_mkPair (b0 b1 : Bool) : bit1 (mkPair b0 b1) = b1 := by
  cases b0 <;> cases b1 <;> decide

/-- Inverse of `toFinset` on subsets disjoint from `reserve`. -/
def ofFinset (S : Finset (Fin 128)) : GlobalMask := fun t =>
  let mk (p : Fin 7) : Fin 4 :=
    mkPair (decide (treeElem t ⟨2 * p.val, by omega⟩ ∈ S))
           (decide (treeElem t ⟨2 * p.val + 1, by omega⟩ ∈ S))
  ⟨mk 0, mk 1, mk 2, mk 3, mk 4, mk 5, mk 6⟩

theorem toFinset_ofFinset (S : Finset (Fin 128)) (hS : Disjoint S reserve) :
    toFinset (ofFinset S) = S := by
  ext j
  by_cases hj : j ∈ reserve
  · constructor
    · intro h; exact False.elim (Finset.disjoint_left.mp (toFinset_disjoint_reserve _) h hj)
    · intro h; exact False.elim (Finset.disjoint_left.mp hS h hj)
  · obtain ⟨t, i, rfl⟩ := exists_treeElem_of_not_mem_reserve j hj
    rw [mem_toFinset_treeElem]
    have hchoice (p : Fin 7) : pairChoice (ofFinset S t) p =
        mkPair (decide (treeElem t ⟨2 * p.val, by omega⟩ ∈ S))
               (decide (treeElem t ⟨2 * p.val + 1, by omega⟩ ∈ S)) := by
      fin_cases p <;> rfl
    unfold localHasBit
    rw [hchoice]
    by_cases he : i.val % 2 = 0
    · simp only [he, ite_true, bit0_mkPair, decide_eq_true_iff]
      have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin 14) = i := by ext; dsimp; omega
      rw [hi]
    · simp only [he, ite_false, bit1_mkPair, decide_eq_true_iff]
      have hi : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 14) = i := by ext; dsimp; omega
      rw [hi]

/-! ## Leaf bitmasks, shifts, weights, and block-weight invariants -/

/-- 32-bit mask of which of the 32 odd leaves lie beneath `j : Fin 128` (`0` on `reserve`). -/
def elemLeafMask (j : Fin 128) : ℕ :=
  let v := j.val
  if v % 8 = 0 then 0
  else if v % 2 = 1 then
    let k := min v (128 - v)
    if k < 16 then 1 <<< (4 * ((k - 1) / 2))
    else if k < 32 then 1 <<< (4 * ((32 - k - 1) / 2) + 2)
    else if k < 48 then 1 <<< (4 * ((k - 32 - 1) / 2) + 3)
    else 1 <<< (4 * ((64 - k - 1) / 2) + 1)
  else if v % 4 = 2 then
    let k := min v (128 - v)
    if k < 32 then 3 <<< (4 * ((k / 2 - 1) / 2))
    else 12 <<< (4 * (((64 - k) / 2 - 1) / 2))
  else
    let k := min v (128 - v)
    15 <<< (4 * ((k / 4 - 1) / 2))

/-- Contribution (`0` or `1`) of exponent `j` to global leaf `lf : Fin 32`. -/
def elemLeafBit (j : Fin 128) (lf : Fin 32) : ℕ :=
  (elemLeafMask j >>> lf.val) &&& 1

/-- Total multiplicity at global leaf `lf : Fin 32` for subset `S ⊆ Fin 128`. -/
def leafCount (S : Finset (Fin 128)) (lf : Fin 32) : ℕ :=
  ∑ j ∈ S, elemLeafBit j lf

/-- Whether pair `p : Fin 7` covers local leaf `k : Fin 4`. -/
def pairHitsLeaf (p : Fin 7) (k : Fin 4) : Bool :=
  match p.val with
  | 0 => true
  | 1 => k.val < 2
  | 2 => 2 ≤ k.val
  | 3 => k.val == 0
  | 4 => k.val == 1
  | 5 => k.val == 2
  | _ => k.val == 3

theorem elemLeafBit_treeElem (t : Fin 8) (i : Fin 14) (lf : Fin 32) :
    elemLeafBit (treeElem t i) lf =
      if lf.val / 4 = t.val ∧ pairHitsLeaf ⟨i.val / 2, by omega⟩ ⟨lf.val % 4, by omega⟩ = true
      then 1 else 0 := by
  revert t i lf; decide +kernel

theorem leafCount_toFinset (x : GlobalMask) (t : Fin 8) (k : Fin 4) :
    leafCount (toFinset x) ⟨4 * t.val + k.val, by omega⟩ = localLeaf (x t) k := by
  unfold leafCount toFinset
  rw [Finset.sum_biUnion (fun _ _ _ _ h => treeFinset_disjoint h _ _)]
  have hzero (t' : Fin 8) (ht' : t' ≠ t) :
      ∑ j ∈ treeFinset t' (x t'), elemLeafBit j ⟨4 * t.val + k.val, by omega⟩ = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    rw [elemLeafBit_treeElem]
    have hdiv : (4 * t.val + k.val) / 4 = t.val := by omega
    have hne : t.val ≠ t'.val := fun h => ht' (Fin.ext h.symm)
    simp [hdiv, hne]
  rw [Finset.sum_eq_single t (fun t' _ h => hzero t' h) (by simp)]
  unfold treeFinset
  rw [Finset.sum_image (fun _ _ _ _ h => (treeElem_inj h).2)]
  rw [Finset.sum_filter]
  have hterm (i : Fin 14) :
      (if localHasBit (x t) i = true then elemLeafBit (treeElem t i) ⟨4 * t.val + k.val, by omega⟩
       else 0) =
      if localHasBit (x t) i = true ∧ pairHitsLeaf ⟨i.val / 2, by omega⟩ k = true then 1 else 0 := by
    rw [elemLeafBit_treeElem]
    have hd : (4 * t.val + k.val) / 4 = t.val := by omega
    have hm : (4 * t.val + k.val) % 4 = k.val := by omega
    have hfin : (⟨(4 * t.val + k.val) % 4, by omega⟩ : Fin 4) = k := Fin.ext hm
    rw [hd, hfin]
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [sum_fin14_eq]
  have pair_cnt (c : Fin 4) :
      (if bit0 c = true then 1 else 0) + (if bit1 c = true then 1 else 0) = pop2 c := by
    fin_cases c <;> decide
  fin_cases k
  · change ((if bit0 (x t).r = true ∧ true = true then 1 else 0) + (if bit1 (x t).r = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).l = true ∧ true = true then 1 else 0) + (if bit1 (x t).l = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).ri = true ∧ false = true then 1 else 0) + (if bit1 (x t).ri = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).ll = true ∧ true = true then 1 else 0) + (if bit1 (x t).ll = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).lr = true ∧ false = true then 1 else 0) + (if bit1 (x t).lr = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).rl = true ∧ false = true then 1 else 0) + (if bit1 (x t).rl = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).rr = true ∧ false = true then 1 else 0) + (if bit1 (x t).rr = true ∧ false = true then 1 else 0)) =
      pop2 (x t).r + pop2 (x t).l + pop2 (x t).ll
    simp only [and_true, Bool.false_eq_true, and_false, ite_false, add_zero, pair_cnt]
  · change ((if bit0 (x t).r = true ∧ true = true then 1 else 0) + (if bit1 (x t).r = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).l = true ∧ true = true then 1 else 0) + (if bit1 (x t).l = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).ri = true ∧ false = true then 1 else 0) + (if bit1 (x t).ri = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).ll = true ∧ false = true then 1 else 0) + (if bit1 (x t).ll = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).lr = true ∧ true = true then 1 else 0) + (if bit1 (x t).lr = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).rl = true ∧ false = true then 1 else 0) + (if bit1 (x t).rl = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).rr = true ∧ false = true then 1 else 0) + (if bit1 (x t).rr = true ∧ false = true then 1 else 0)) =
      pop2 (x t).r + pop2 (x t).l + pop2 (x t).lr
    simp only [and_true, Bool.false_eq_true, and_false, ite_false, add_zero, pair_cnt]
  · change ((if bit0 (x t).r = true ∧ true = true then 1 else 0) + (if bit1 (x t).r = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).l = true ∧ false = true then 1 else 0) + (if bit1 (x t).l = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).ri = true ∧ true = true then 1 else 0) + (if bit1 (x t).ri = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).ll = true ∧ false = true then 1 else 0) + (if bit1 (x t).ll = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).lr = true ∧ false = true then 1 else 0) + (if bit1 (x t).lr = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).rl = true ∧ true = true then 1 else 0) + (if bit1 (x t).rl = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).rr = true ∧ false = true then 1 else 0) + (if bit1 (x t).rr = true ∧ false = true then 1 else 0)) =
      pop2 (x t).r + pop2 (x t).ri + pop2 (x t).rl
    simp only [and_true, Bool.false_eq_true, and_false, ite_false, add_zero, pair_cnt]
  · change ((if bit0 (x t).r = true ∧ true = true then 1 else 0) + (if bit1 (x t).r = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).l = true ∧ false = true then 1 else 0) + (if bit1 (x t).l = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).ri = true ∧ true = true then 1 else 0) + (if bit1 (x t).ri = true ∧ true = true then 1 else 0)) +
      ((if bit0 (x t).ll = true ∧ false = true then 1 else 0) + (if bit1 (x t).ll = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).lr = true ∧ false = true then 1 else 0) + (if bit1 (x t).lr = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).rl = true ∧ false = true then 1 else 0) + (if bit1 (x t).rl = true ∧ false = true then 1 else 0)) +
      ((if bit0 (x t).rr = true ∧ true = true then 1 else 0) + (if bit1 (x t).rr = true ∧ true = true then 1 else 0)) =
      pop2 (x t).r + pop2 (x t).ri + pop2 (x t).rr
    simp only [and_true, Bool.false_eq_true, and_false, ite_false, add_zero, pair_cnt]

/-- Rotate exponent `j` by `-8 * d (mod 128)` (centering anchor `d` at `0`). -/
def shiftElem (d : Fin 16) (j : Fin 128) : Fin 128 :=
  ⟨(j.val + 128 - 8 * d.val) % 128, Nat.mod_lt _ (by decide)⟩

/-- Rotate a subset of `Fin 128` to anchor `d`. -/
def shiftSet (d : Fin 16) (S : Finset (Fin 128)) : Finset (Fin 128) :=
  S.image (shiftElem d)

theorem shiftElem_injective (d : Fin 16) : Function.Injective (shiftElem d) := by
  intro j₁ j₂ h
  have := congrArg Fin.val h
  simp only [shiftElem] at this
  ext
  omega

theorem shiftElem_zero (j : Fin 128) : shiftElem 0 j = j := by
  ext; simp [shiftElem]

theorem shiftElem_comp (d₁ d₂ : Fin 16) (j : Fin 128) :
    shiftElem d₂ (shiftElem d₁ j) = shiftElem (d₁ + d₂) j := by
  ext
  simp only [shiftElem, Fin.val_add]
  have h1 := d₁.isLt; have h2 := d₂.isLt; have hj := j.isLt
  omega

theorem shiftElem_not_mem_reserve (d : Fin 16) (j : Fin 128) :
    shiftElem d j ∈ reserve ↔ j ∈ reserve := by
  simp only [reserve, mem_filter, mem_univ, true_and, shiftElem]
  have hd := d.isLt; have hj := j.isLt
  omega

theorem shiftSet_zero (S : Finset (Fin 128)) : shiftSet 0 S = S := by
  ext j; simp [shiftSet, shiftElem_zero]

theorem shiftSet_comp (d₁ d₂ : Fin 16) (S : Finset (Fin 128)) :
    shiftSet d₂ (shiftSet d₁ S) = shiftSet (d₁ + d₂) S := by
  simp [shiftSet, Finset.image_image, Function.comp_def, shiftElem_comp]

theorem shiftSet_card (d : Fin 16) (S : Finset (Fin 128)) :
    (shiftSet d S).card = S.card :=
  Finset.card_image_of_injective S (shiftElem_injective d)

theorem shiftSet_disjoint_reserve (d : Fin 16) (S : Finset (Fin 128)) :
    Disjoint (shiftSet d S) reserve ↔ Disjoint S reserve := by
  simp only [Finset.disjoint_left, shiftSet, mem_image]
  constructor
  · intro h j hj hr
    exact h ⟨j, hj, rfl⟩ ((shiftElem_not_mem_reserve d j).mpr hr)
  · rintro h _ ⟨j, hj, rfl⟩ hr
    exact h hj ((shiftElem_not_mem_reserve d j).mp hr)

/-- Total leaf weight `∑ lf, leafCount S lf`. -/
def totalWeight (S : Finset (Fin 128)) : ℕ :=
  ∑ lf : Fin 32, leafCount S lf

private theorem sum_fin32_eq_list (f : Fin 32 → ℕ) :
    ∑ lf : Fin 32, f lf = ((List.finRange 32).map f).sum := by
  have hto : (List.finRange 32).toFinset = univ := by ext lf; simp
  rw [← hto, List.sum_toFinset _ (List.nodup_finRange 32)]

private theorem elem_weight_eq_gcd (j : Fin 128) (hj : j ∉ reserve) :
    ∑ lf : Fin 32, elemLeafBit j lf = Nat.gcd 8 j.val := by
  have hall : ∀ x : Fin 128, x.val % 8 ≠ 0 →
      ((List.finRange 32).map (elemLeafBit x)).sum = Nat.gcd 8 x.val := by decide +kernel
  rw [sum_fin32_eq_list]
  exact hall j (by simpa [reserve] using hj)

theorem totalWeight_eq_sum_gcd (S : Finset (Fin 128)) (hS : Disjoint S reserve) :
    totalWeight S = ∑ j ∈ S, Nat.gcd 8 j.val := by
  unfold totalWeight leafCount
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj =>
    elem_weight_eq_gcd j (Finset.disjoint_left.mp hS hj)

private theorem gcd_shift (d : Fin 16) (j : Fin 128) :
    Nat.gcd 8 (shiftElem d j).val = Nat.gcd 8 j.val := by
  rw [Nat.gcd_rec 8 (shiftElem d j).val, Nat.gcd_rec 8 j.val]
  congr 1
  simp only [shiftElem]
  have hd := d.isLt; have hj := j.isLt
  omega

theorem totalWeight_shift (d : Fin 16) (S : Finset (Fin 128)) (hS : Disjoint S reserve) :
    totalWeight (shiftSet d S) = totalWeight S := by
  rw [totalWeight_eq_sum_gcd _ ((shiftSet_disjoint_reserve d S).mpr hS),
    totalWeight_eq_sum_gcd _ hS, shiftSet,
    Finset.sum_image (fun _ _ _ _ h => shiftElem_injective d h)]
  exact Finset.sum_congr rfl fun j _ => gcd_shift d j

private theorem gcd_mod_two (j : Fin 128) (hj : j ∉ reserve) :
    Nat.gcd 8 j.val % 2 = j.val % 2 := by
  have hall : ∀ x : Fin 128, x.val % 8 ≠ 0 → Nat.gcd 8 x.val % 2 = x.val % 2 := by decide +kernel
  exact hall j (by simpa [reserve] using hj)

theorem even_sum_of_even_totalWeight (S : Finset (Fin 128)) (hS : Disjoint S reserve)
    (heven : totalWeight S % 2 = 0) :
    (∑ j ∈ S, j.val) % 2 = 0 := by
  rw [totalWeight_eq_sum_gcd S hS] at heven
  have h1 : (∑ j ∈ S, j.val) % 2 = (∑ j ∈ S, j.val % 2) % 2 := Finset.sum_nat_mod S 2 _
  have h2 : (∑ j ∈ S, Nat.gcd 8 j.val) % 2 = (∑ j ∈ S, Nat.gcd 8 j.val % 2) % 2 :=
    Finset.sum_nat_mod S 2 _
  have h3 : (∑ j ∈ S, j.val % 2) = ∑ j ∈ S, Nat.gcd 8 j.val % 2 :=
    Finset.sum_congr rfl fun j hj => (gcd_mod_two j (Finset.disjoint_left.mp hS hj)).symm
  omega

/-- The four shift-64 invariant 2-tree blocks `{0,7}, {1,6}, {2,5}, {3,4}`. -/
def blockOfTree (t : Fin 8) : Fin 4 :=
  match t.val with
  | 0 | 7 => 0
  | 1 | 6 => 1
  | 2 | 5 => 2
  | _     => 3

/-- The two shift-32 invariant 4-tree halves `{0,3,4,7}` and `{1,2,5,6}`. -/
def halfOfTree (t : Fin 8) : Fin 2 :=
  match t.val with
  | 0 | 3 | 4 | 7 => 0
  | _             => 1

/-- Sum of leaf counts over the 8 leaves belonging to 2-tree block `b : Fin 4`. -/
def blockWeight (b : Fin 4) (S : Finset (Fin 128)) : ℕ :=
  ∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then leafCount S lf else 0

/-- Sum of leaf counts over the 16 leaves belonging to 4-tree half `h : Fin 2`. -/
def halfWeight (h : Fin 2) (S : Finset (Fin 128)) : ℕ :=
  ∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then leafCount S lf else 0

private theorem elem_blockWeight_shift8 (b : Fin 4) (j : Fin 128) :
    (∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then elemLeafBit (shiftElem 8 j) lf else 0) =
    (∑ lf : Fin 32, if blockOfTree ⟨lf.val / 4, by omega⟩ = b then elemLeafBit j lf else 0) := by
  rw [sum_fin32_eq_list, sum_fin32_eq_list]
  revert b j; decide +kernel

private theorem elem_halfWeight_shift4 (h : Fin 2) (j : Fin 128) :
    (∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then elemLeafBit (shiftElem 4 j) lf else 0) =
    (∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then elemLeafBit j lf else 0) := by
  rw [sum_fin32_eq_list, sum_fin32_eq_list]
  revert h j; decide +kernel

private theorem elem_halfWeight_shift12 (h : Fin 2) (j : Fin 128) :
    (∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then elemLeafBit (shiftElem 12 j) lf else 0) =
    (∑ lf : Fin 32, if halfOfTree ⟨lf.val / 4, by omega⟩ = h then elemLeafBit j lf else 0) := by
  rw [sum_fin32_eq_list, sum_fin32_eq_list]
  revert h j; decide +kernel

theorem blockWeight_shift8 (b : Fin 4) (S : Finset (Fin 128)) :
    blockWeight b (shiftSet 8 S) = blockWeight b S := by
  unfold blockWeight leafCount
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ.filter _)]
  rw [shiftSet, Finset.sum_image (fun _ _ _ _ h => shiftElem_injective 8 h)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.sum_filter] using elem_blockWeight_shift8 b j

theorem halfWeight_shift4 (h : Fin 2) (S : Finset (Fin 128)) :
    halfWeight h (shiftSet 4 S) = halfWeight h S := by
  unfold halfWeight leafCount
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ.filter _)]
  rw [shiftSet, Finset.sum_image (fun _ _ _ _ h => shiftElem_injective 4 h)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.sum_filter] using elem_halfWeight_shift4 h j

theorem halfWeight_shift12 (h : Fin 2) (S : Finset (Fin 128)) :
    halfWeight h (shiftSet 12 S) = halfWeight h S := by
  unfold halfWeight leafCount
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ.filter _)]
  rw [shiftSet, Finset.sum_image (fun _ _ _ _ h => shiftElem_injective 12 h)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.sum_filter] using elem_halfWeight_shift12 h j

/-! ## Exact local-mask generation and radix-packed singleton counts -/

/-- All `c : Fin 4` with `pop2 c = k`. -/
def bitsOf : ℕ → List (Fin 4)
  | 0 => [0]
  | 1 => [1, 2]
  | 2 => [3]
  | _ => []

theorem mem_bitsOf (c : Fin 4) (k : ℕ) : c ∈ bitsOf k ↔ pop2 c = k := by
  fin_cases c <;>
    (cases k with
    | zero => decide
    | succ k => cases k with
      | zero => decide
      | succ k => cases k with
        | zero => decide
        | succ k => simp [bitsOf, pop2])

/-- Exact list of all `LocalMask`s having leaf multiplicities `(t0, t1, t2, t3)`. -/
def genMasks (t0 t1 t2 t3 : ℕ) : List LocalMask :=
  (List.finRange 4).flatMap fun r =>
  (List.finRange 4).flatMap fun l =>
  (List.finRange 4).flatMap fun ri =>
    if pop2 r + pop2 l ≤ t0 ∧ pop2 r + pop2 l ≤ t1 ∧
       pop2 r + pop2 ri ≤ t2 ∧ pop2 r + pop2 ri ≤ t3 then
      (bitsOf (t0 - pop2 r - pop2 l)).flatMap fun ll =>
      (bitsOf (t1 - pop2 r - pop2 l)).flatMap fun lr =>
      (bitsOf (t2 - pop2 r - pop2 ri)).flatMap fun rl =>
      (bitsOf (t3 - pop2 r - pop2 ri)).map fun rr =>
        ⟨r, l, ri, ll, lr, rl, rr⟩
    else []

theorem mem_genMasks (t0 t1 t2 t3 : ℕ) (m : LocalMask) :
    m ∈ genMasks t0 t1 t2 t3 ↔
      localLeaf m 0 = t0 ∧ localLeaf m 1 = t1 ∧ localLeaf m 2 = t2 ∧ localLeaf m 3 = t3 := by
  cases m with
  | mk r l ri ll lr rl rr =>
    have h0 : localLeaf ⟨r, l, ri, ll, lr, rl, rr⟩ 0 = pop2 r + pop2 l + pop2 ll := rfl
    have h1 : localLeaf ⟨r, l, ri, ll, lr, rl, rr⟩ 1 = pop2 r + pop2 l + pop2 lr := rfl
    have h2 : localLeaf ⟨r, l, ri, ll, lr, rl, rr⟩ 2 = pop2 r + pop2 ri + pop2 rl := rfl
    have h3 : localLeaf ⟨r, l, ri, ll, lr, rl, rr⟩ 3 = pop2 r + pop2 ri + pop2 rr := rfl
    rw [h0, h1, h2, h3]
    simp only [genMasks, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨r', l', ri', h⟩
      split_ifs at h with hle
      · simp only [List.mem_flatMap, List.mem_map, mem_bitsOf] at h
        rcases h with ⟨ll', hll, lr', hlr, rl', hrl, rr', hrr, heq⟩
        cases heq
        omega
      · simp at h
    · rintro ⟨e0, e1, e2, e3⟩
      refine ⟨r, l, ri, ?_⟩
      have hle : pop2 r + pop2 l ≤ t0 ∧ pop2 r + pop2 l ≤ t1 ∧
          pop2 r + pop2 ri ≤ t2 ∧ pop2 r + pop2 ri ≤ t3 := by omega
      simp only [hle, and_self, ite_true, List.mem_flatMap, List.mem_map, mem_bitsOf]
      exact ⟨ll, by omega, lr, by omega, rl, by omega, rr, by omega, rfl⟩

/-- The five local signature lists used by `W₃₂`, `W₃₀`, and `W₃₄`. -/
def list1111 : List LocalMask := genMasks 1 1 1 1
def list0011 : List LocalMask := genMasks 0 0 1 1
def list1100 : List LocalMask := genMasks 1 1 0 0
def list1122 : List LocalMask := genMasks 1 1 2 2
def list2211 : List LocalMask := genMasks 2 2 1 1
def list0011Both : List LocalMask := list0011 ++ list1100
def list1122Both : List LocalMask := list1122 ++ list2211

theorem nodup_lists :
    list1111.Nodup ∧ list0011.Nodup ∧ list1100.Nodup ∧ list1122.Nodup ∧ list2211.Nodup ∧
    list0011Both.Nodup ∧ list1122Both.Nodup := by
  decide +kernel

theorem len_lists :
    list1111.length = 38 ∧ list0011.length = 6 ∧ list1100.length = 6 ∧
    list1122.length = 72 ∧ list2211.length = 72 := by
  decide +kernel

/-- Radix `2^48` safely packs degree-weighted counts of up to `144 * 38^7 < 2^44` global masks. -/
def radix : ℕ := 2 ^ 48

/-- Degree-generating polynomial (packed at `radix`) of a list of local masks. -/
def listPoly (L : List LocalMask) : ℕ :=
  L.foldl (fun acc m => acc + radix ^ localDeg m) 0

private theorem listPoly_eq_sum (L : List LocalMask) (hnd : L.Nodup) :
    listPoly L = ∑ m ∈ L.toFinset, radix ^ localDeg m := by
  have hfold (init : ℕ) (xs : List LocalMask) :
      xs.foldl (fun acc m => acc + radix ^ localDeg m) init =
        init + (xs.map fun m => radix ^ localDeg m).sum := by
    induction xs generalizing init with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [listPoly, hfold, zero_add, List.sum_toFinset _ hnd]

/-- Exact radix-packed degree-`d` count of `Fintype.piFinset (fun t => (L t).toFinset)`. -/
theorem card_piFinset_deg (L : Fin 8 → List LocalMask)
    (hnd : ∀ t, (L t).Nodup)
    (hcard : (∏ t : Fin 8, (L t).length) < radix) (d : ℕ) :
    ((Fintype.piFinset fun t : Fin 8 => (L t).toFinset).filter
        fun x => ∑ t : Fin 8, localDeg (x t) = d).card =
      (∏ t : Fin 8, listPoly (L t)) / radix ^ d % radix := by
  let S : Finset GlobalMask := Fintype.piFinset fun t => (L t).toFinset
  have hScard : S.card < radix := by
    rw [Fintype.card_piFinset]
    simpa only [List.toFinset_card_of_nodup (hnd _)] using hcard
  rw [← digit_count S (fun x => ∑ t, localDeg (x t)) radix d hScard]
  congr 2
  have h1 : (∑ x ∈ S, radix ^ ∑ t : Fin 8, localDeg (x t)) =
      ∑ x ∈ S, ∏ t : Fin 8, radix ^ localDeg (x t) :=
    Finset.sum_congr rfl fun x _ => (Finset.prod_pow_eq_pow_sum univ _ _).symm
  have h2 : (∏ t : Fin 8, ∑ m ∈ (L t).toFinset, radix ^ localDeg m) =
      ∑ x ∈ S, ∏ t : Fin 8, radix ^ localDeg (x t) := by
    simpa [S, Fintype.piFinset] using
      (Finset.prod_univ_sum (t := fun t : Fin 8 => (L t).toFinset)
        (f := fun (_ : Fin 8) (m : LocalMask) => radix ^ localDeg m))
  rw [h1, ← h2]
  exact Finset.prod_congr rfl fun t _ => (listPoly_eq_sum (L t) (hnd t)).symm

/-- Exact singleton counts at degree 17. -/
theorem exact_singleton_polys :
    (listPoly list1111 ^ 8) / radix ^ 17 % radix = 2967470080 ∧
    (listPoly list1111 ^ 7 * listPoly list0011) / radix ^ 17 % radix = 1794637824 ∧
    (listPoly list1111 ^ 7 * listPoly list1100) / radix ^ 17 % radix = 1794637824 ∧
    (listPoly list1111 ^ 7 * listPoly list1122) / radix ^ 17 % radix = 1761255424 ∧
    (listPoly list1111 ^ 7 * listPoly list2211) / radix ^ 17 % radix = 1761255424 := by
  decide +kernel

/-! ## Binary-trie radix-packed meet-in-the-middle DP (zero `Array` overhead!) -/

/-- Complete binary trie of depth `k` storing `2^k` radix-packed polynomials. -/
abbrev Trie : ℕ → Type
  | 0 => ℕ
  | k + 1 => Trie k × Trie k

def trieZero : (k : ℕ) → Trie k
  | 0 => 0
  | k + 1 => (trieZero k, trieZero k)

def trieOne : (k : ℕ) → Trie k
  | 0 => 1
  | k + 1 => (trieOne k, trieZero k)

def trieAdd : {k : ℕ} → Trie k → Trie k → Trie k
  | 0, a, b => a + b
  | _ + 1, (l1, r1), (l2, r2) => (trieAdd l1 l2, trieAdd r1 r2)

/-- Multiply `t` by scalar `w` and shift bitmasks by disjointly OR-ing `bm`. -/
def trieShiftMul : {k : ℕ} → ℕ → ℕ → Trie k → Trie k
  | 0, _, w, v => v * w
  | k + 1, bm, w, (l, r) =>
    if bm % 2 = 0 then (trieShiftMul (bm / 2) w l, trieShiftMul (bm / 2) w r)
    else (trieZero k, trieShiftMul (bm / 2) w l)

/-- Complementary inner product `∑_f t₁[f] * t₂[!f]`. -/
def trieDot : {k : ℕ} → Trie k → Trie k → ℕ
  | 0, a, b => a * b
  | _ + 1, (l1, r1), (l2, r2) => trieDot l1 r2 + trieDot r1 l2

/-- Lookup entry indexed by Boolean vector `f : Fin k → Bool`. -/
def trieGet : {k : ℕ} → Trie k → (Fin k → Bool) → ℕ
  | 0, v, _ => v
  | _ + 1, (l, r), f => if f 0 then trieGet r (f ∘ Fin.succ) else trieGet l (f ∘ Fin.succ)

private theorem trieGet_zero {k : ℕ} (f : Fin k → Bool) : trieGet (trieZero k) f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trieZero, trieGet]
    split_ifs <;> exact ih _

private theorem trieGet_one {k : ℕ} (f : Fin k → Bool) :
    trieGet (trieOne k) f = if ∀ i : Fin k, f i = false then 1 else 0 := by
  induction k with
  | zero => simp [trieOne, trieGet]
  | succ k ih =>
    simp only [trieOne, trieGet]
    cases hf : f 0 with
    | true =>
      simp only [↓reduceIte, trieGet_zero]
      have hnot : ¬∀ i : Fin (k + 1), f i = false := fun h => by have := h 0; simp_all
      simp [hnot]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have heq : (∀ i : Fin k, f i.succ = false) ↔ (∀ i : Fin (k + 1), f i = false) := by
        constructor
        · intro h i; refine Fin.cases ?_ h i; exact hf
        · intro h i; exact h i.succ
      simp [heq]

private theorem trieGet_add {k : ℕ} (t₁ t₂ : Trie k) (f : Fin k → Bool) :
    trieGet (trieAdd t₁ t₂) f = trieGet t₁ f + trieGet t₂ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases t₁ with ⟨l1, r1⟩; rcases t₂ with ⟨l2, r2⟩
    simp only [trieAdd, trieGet]
    split_ifs <;> exact ih _ _ _

private theorem trieGet_shiftMul {k : ℕ} (bm w : ℕ) (t : Trie k) (f : Fin k → Bool) :
    trieGet (trieShiftMul bm w t) f =
      if ∀ i : Fin k, (bm >>> i.val) % 2 = 1 → f i = true then
        trieGet t (fun i => if (bm >>> i.val) % 2 = 1 then false else f i) * w
      else 0 := by
  induction k generalizing bm with
  | zero => simp [trieShiftMul, trieGet]
  | succ k ih =>
    rcases t with ⟨l, r⟩
    have hshift (i : Fin k) : ((bm / 2) >>> i.val) % 2 = (bm >>> i.succ.val) % 2 := by
      simp only [Nat.shiftRight_eq_div_pow, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    simp only [trieShiftMul]
    by_cases hbm : bm % 2 = 0
    · simp only [hbm, ↓reduceIte, trieGet]
      have h0ne : (bm >>> (0 : Fin (k + 1)).val) % 2 ≠ 1 := by simp [hbm]
      have hcond : (∀ i : Fin k, ((bm / 2) >>> i.val) % 2 = 1 → f i.succ = true) ↔
          (∀ i : Fin (k + 1), (bm >>> i.val) % 2 = 1 → f i = true) := by
        constructor
        · intro h i hi
          refine Fin.cases (fun hi0 => False.elim (h0ne hi0)) (fun j hij => h j (by rwa [hshift])) i hi
        · intro h i hi; exact h i.succ (by rwa [← hshift])
      by_cases hf : f 0 = true
      · simp only [hf, ↓reduceIte, h0ne, Function.comp_def]
        rw [ih (bm / 2) r (fun x => f x.succ)]
        simp only [hcond]
        split_ifs
        · congr 2; funext i; simp only [hshift]
        · rfl
      · have hf0 : f 0 = false := Bool.eq_false_iff.mpr hf
        simp only [hf0, Bool.false_eq_true, ↓reduceIte, h0ne, Function.comp_def]
        rw [ih (bm / 2) l (fun x => f x.succ)]
        simp only [hcond]
        split_ifs
        · congr 2; funext i; simp only [hshift]
        · rfl
    · have hbm1 : bm % 2 = 1 := by omega
      simp only [hbm, ↓reduceIte, trieGet]
      have h0eq : (bm >>> (0 : Fin (k + 1)).val) % 2 = 1 := by simp [hbm1]
      by_cases hf : f 0 = true
      · simp only [hf, ↓reduceIte, h0eq, Bool.false_eq_true, Function.comp_def]
        rw [ih (bm / 2) l (fun x => f x.succ)]
        have hcond : (∀ i : Fin k, ((bm / 2) >>> i.val) % 2 = 1 → f i.succ = true) ↔
            (∀ i : Fin (k + 1), (bm >>> i.val) % 2 = 1 → f i = true) := by
          constructor
          · intro h i hi
            refine Fin.cases (fun _ => hf) (fun j hij => h j (by rwa [hshift])) i hi
          · intro h i hi; exact h i.succ (by rwa [← hshift])
        simp only [hcond]
        split_ifs
        · congr 2; funext i; simp only [hshift]
        · rfl
      · have hf0 : f 0 = false := Bool.eq_false_iff.mpr hf
        simp only [hf0, Bool.false_eq_true, ↓reduceIte, trieGet_zero]
        have hnot : ¬∀ i : Fin (k + 1), (bm >>> i.val) % 2 = 1 → f i = true := by
          intro h; have := h 0 h0eq; simp [hf0] at this
        simp only [eq_false hnot, ↓reduceIte]

private theorem trieDot_eq_sum {k : ℕ} (t₁ t₂ : Trie k) :
    trieDot t₁ t₂ = ∑ f : Fin k → Bool, trieGet t₁ f * trieGet t₂ (fun i => !(f i)) := by
  induction k with
  | zero =>
    simp [trieDot, trieGet]
  | succ k ih =>
    rcases t₁ with ⟨l1, r1⟩; rcases t₂ with ⟨l2, r2⟩
    simp only [trieDot, ih l1 r2, ih r1 l2]
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, f ∘ Fin.succ)
        left_inv := fun ⟨b, g⟩ => by ext <;> simp
        right_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hbool (P : Bool → ℕ) : ∑ b : Bool, P b = P false + P true := by
      rw [Fintype.sum_bool, add_comm]
    rw [hbool]
    congr 1

/-- Insert `(bm, w)` into an association list of `(bitmask, radix-poly)` pairs. -/
def insertPoly : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ)
  | [], bm, w => [(bm, w)]
  | (b, v) :: rest, bm, w =>
    if b == bm then (b, v + w) :: rest else (b, v) :: insertPoly rest bm w

/-- Shifted-leaf bitmask of a `LocalMask` on tree `t`, or `none` if any tracked leaf
in `leaves` is hit more than once. -/
def localTrackedMask (d : Fin 16) (leaves : List (Fin 32)) (t : Fin 8) (m : LocalMask) :
    Option ℕ :=
  let elems := (List.finRange 14).filter fun i => localHasBit m i
  let counts := leaves.map fun lf =>
    elems.foldl (fun acc i => acc + elemLeafBit (shiftElem d (treeElem t i)) lf) 0
  if counts.all (· ≤ 1) then
    some ((counts.zipIdx).foldl (fun acc p => if p.1 = 1 then acc + (1 <<< p.2) else acc) 0)
  else none

/-- Aggregate radix-packed degree polynomials by tracked-leaf bitmask for tree `t`. -/
def treePolyTable (d : Fin 16) (leaves : List (Fin 32)) (t : Fin 8) (L : List LocalMask) :
    List (ℕ × ℕ) :=
  L.foldl (fun acc m =>
    match localTrackedMask d leaves t m with
    | none => acc
    | some bm => insertPoly acc bm (radix ^ localDeg m)) []

/-- Advance a trie DP by one tree's sparse transition list `tr`. -/
def trieStep {k : ℕ} (dp : Trie k) (tr : List (ℕ × ℕ)) : Trie k :=
  tr.foldl (fun acc p => trieAdd acc (trieShiftMul p.1 p.2 dp)) (trieZero k)

/-- Run the binary-trie DP over a list of trees `ts`. -/
def dpRun (d : Fin 16) (leaves : List (Fin 32)) (L : Fin 8 → List LocalMask)
    (ts : List (Fin 8)) : Trie leaves.length :=
  ts.foldl (fun dp t => trieStep dp (treePolyTable d leaves t (L t))) (trieOne leaves.length)

/-- Meet-in-the-middle binary-trie radix-packed overlap upper bound at degree 17. -/
def mitmOverlapBound (d : Fin 16) (leaves : List (Fin 32)) (L : Fin 8 → List LocalMask) : ℕ :=
  let dpL := dpRun d leaves L [0, 1, 2, 3]
  let dpR := dpRun d leaves L [4, 5, 6, 7]
  trieDot dpL dpR / radix ^ 17 % radix

/-! ### Exact semantics of `mitmOverlapBound` -/

/-- Exact integer count of tracked leaf `lf` contributed by `(t, m)` under shift `d`. -/
def localLeafHit (d : Fin 16) (t : Fin 8) (m : LocalMask) (lf : Fin 32) : ℕ :=
  ∑ j ∈ treeFinset t m, elemLeafBit (shiftElem d j) lf

private theorem localLeafHit_eq_foldl (d : Fin 16) (t : Fin 8) (m : LocalMask) (lf : Fin 32) :
    localLeafHit d t m lf =
      ((List.finRange 14).filter fun i => localHasBit m i).foldl
        (fun acc i => acc + elemLeafBit (shiftElem d (treeElem t i)) lf) 0 := by
  have hfold (init : ℕ) (xs : List (Fin 14)) :
      xs.foldl (fun acc i => acc + elemLeafBit (shiftElem d (treeElem t i)) lf) init =
        init + (xs.map fun i => elemLeafBit (shiftElem d (treeElem t i)) lf).sum := by
    induction xs generalizing init with
    | nil => simp
    | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold, zero_add]
  unfold localLeafHit treeFinset
  rw [Finset.sum_image (fun _ _ _ _ h => (treeElem_inj h).2)]
  have hnd : ((List.finRange 14).filter fun i => localHasBit m i).Nodup :=
    (List.nodup_finRange 14).filter _
  rw [← List.sum_toFinset _ hnd]
  congr 1; ext i; simp

theorem leafCount_shift_toFinset (d : Fin 16) (x : GlobalMask) (lf : Fin 32) :
    leafCount (shiftSet d (toFinset x)) lf = ∑ t : Fin 8, localLeafHit d t (x t) lf := by
  unfold leafCount shiftSet toFinset
  rw [Finset.sum_image (fun _ _ _ _ h => shiftElem_injective d h),
    Finset.sum_biUnion (fun _ _ _ _ h => treeFinset_disjoint h _ _)]
  rfl

private theorem localTrackedMask_spec (d : Fin 16) (leaves : List (Fin 32))
    (t : Fin 8) (m : LocalMask) :
    (∀ b, localTrackedMask d leaves t m = some b →
      ∀ (k : Fin leaves.length), (b >>> k.val) % 2 = localLeafHit d t m (leaves.get k)) ∧
    (localTrackedMask d leaves t m = none →
      ∃ k : Fin leaves.length, 2 ≤ localLeafHit d t m (leaves.get k)) := by
  have hzip (xs : List ℕ) (offset init : ℕ) (hinit : init < 1 <<< offset)
      (hle : ∀ x ∈ xs, x ≤ 1) :
      let res := (xs.zipIdx offset).foldl
        (fun acc p => if p.1 = 1 then acc + (1 <<< p.2) else acc) init
      res < 1 <<< (offset + xs.length) ∧
      (∀ j < offset, (res >>> j) % 2 = (init >>> j) % 2) ∧
      (∀ (k : Fin xs.length), (res >>> (offset + k.val)) % 2 = xs.get k) := by
    induction xs generalizing offset init with
    | nil =>
      refine ⟨by simpa using hinit, fun _ _ => rfl, fun k => Fin.elim0 k⟩
    | cons a tl ih =>
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have ha : a = 0 ∨ a = 1 := by have := hle a (by simp); omega
      let init' := if a = 1 then init + (1 <<< offset) else init
      have hinit' : init' < 1 <<< (offset + 1) := by
        simp only [init', Nat.shiftLeft_eq, one_mul, pow_succ] at hinit ⊢
        rcases ha with rfl | rfl <;> simp <;> omega
      have hbit_low (j : ℕ) (hj : j < offset) : (init' >>> j) % 2 = (init >>> j) % 2 := by
        rcases ha with rfl | rfl
        · simp [init']
        · simp only [init', ite_true, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
          have heq : 2 ^ offset = 2 * 2 ^ (offset - j - 1) * 2 ^ j := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [heq, Nat.add_mul_div_right _ _ (by positivity)]
          omega
      have hbit_eq : (init' >>> offset) % 2 = a := by
        rcases ha with rfl | rfl
        · simp only [init', show (0 : ℕ) ≠ 1 by decide, ite_false, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (by simpa [Nat.shiftLeft_eq] using hinit)]
        · simp only [init', ite_true, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
          rw [Nat.add_div_right _ (by positivity),
            Nat.div_eq_of_lt (by simpa [Nat.shiftLeft_eq] using hinit)]
      obtain ⟨hlt, hlow, hhigh⟩ := ih (offset + 1) init' hinit' (fun x hx => hle x (by simp [hx]))
      refine ⟨by simpa only [Nat.add_assoc, Nat.add_comm 1 tl.length] using hlt,
        fun j hj => (hlow j (by omega)).trans (hbit_low j hj), fun k => ?_⟩
      cases hk : k.val with
      | zero =>
        have : k = ⟨0, by simp⟩ := Fin.ext hk
        subst this
        simpa using (hlow offset (by omega)).trans hbit_eq
      | succ k' =>
        have hk' : k' < tl.length := by omega
        have hget : (a :: tl).get k = tl.get ⟨k', hk'⟩ := by
          simp only [List.get_eq_getElem, hk, List.getElem_cons_succ]
        rw [hget, show offset + (k' + 1) = (offset + 1) + k' by omega]
        exact hhigh ⟨k', hk'⟩
  let elems := (List.finRange 14).filter fun i => localHasBit m i
  let counts := leaves.map fun lf =>
    elems.foldl (fun acc i => acc + elemLeafBit (shiftElem d (treeElem t i)) lf) 0
  have hcount_get (k : Fin leaves.length) :
      counts.get ⟨k.val, by simp [counts]⟩ = localLeafHit d t m (leaves.get k) := by
    simp only [counts, List.get_eq_getElem, List.getElem_map]
    exact (localLeafHit_eq_foldl d t m _).symm
  have hdef : localTrackedMask d leaves t m =
      if counts.all (· ≤ 1) then
        some ((counts.zipIdx).foldl (fun acc p => if p.1 = 1 then acc + (1 <<< p.2) else acc) 0)
      else none := rfl
  rw [hdef]
  constructor
  · intro b hb
    by_cases hall : counts.all (· ≤ 1) = true
    · simp only [hall, ite_true, Option.some.injEq] at hb
      subst hb
      have hle : ∀ x ∈ counts, x ≤ 1 := by simpa [List.all_eq_true] using hall
      obtain ⟨_, _, hhigh⟩ := hzip counts 0 0 (by decide) hle
      intro k
      have hk := hhigh ⟨k.val, by simp [counts]⟩
      simpa only [zero_add] using hk.trans (hcount_get k)
    · simp [hall] at hb
  · intro hnone
    by_cases hall : counts.all (· ≤ 1) = true
    · simp [hall] at hnone
    · simp only [List.all_eq_true, decide_eq_true_eq, not_forall, not_le] at hall
      obtain ⟨x, hx, hgt⟩ := hall
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hk' : k < leaves.length := by simpa [counts] using hk
      refine ⟨⟨k, hk'⟩, ?_⟩
      have := hcount_get ⟨k, hk'⟩
      simp only [List.get_eq_getElem] at this ⊢
      omega

private theorem trieGet_trieStep {k : ℕ} (dp : Trie k) (tr : List (ℕ × ℕ)) (f : Fin k → Bool) :
    trieGet (trieStep dp tr) f =
      (tr.map fun p => trieGet (trieShiftMul p.1 p.2 dp) f).sum := by
  have hfold (init : Trie k) (xs : List (ℕ × ℕ)) :
      trieGet (xs.foldl (fun acc p => trieAdd acc (trieShiftMul p.1 p.2 dp)) init) f =
        trieGet init f + (xs.map fun p => trieGet (trieShiftMul p.1 p.2 dp) f).sum := by
    induction xs generalizing init with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, trieGet_add]
      omega
  rw [trieStep, hfold, trieGet_zero, zero_add]

private theorem sum_insertPoly_linear (g : ℕ → ℕ → ℕ) (hadd : ∀ b u v, g b (u + v) = g b u + g b v)
    (tbl : List (ℕ × ℕ)) (bm w : ℕ) :
    ((insertPoly tbl bm w).map fun p => g p.1 p.2).sum =
      (tbl.map fun p => g p.1 p.2).sum + g bm w := by
  induction tbl with
  | nil => simp [insertPoly]
  | cons p rest ih =>
    rcases p with ⟨b, v⟩
    simp only [insertPoly]
    by_cases h : (b == bm) = true
    · have heq : b = bm := beq_iff_eq.mp h
      subst heq
      simp only [h, ↓reduceIte, List.map_cons, List.sum_cons, hadd]
      omega
    · have hf : (b == bm) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_treePolyTable_linear (d : Fin 16) (leaves : List (Fin 32))
    (t : Fin 8) (L : List LocalMask) (hnd : L.Nodup)
    (g : ℕ → ℕ → ℕ) (hadd : ∀ b u v, g b (u + v) = g b u + g b v) :
    ((treePolyTable d leaves t L).map fun p => g p.1 p.2).sum =
      ∑ m ∈ L.toFinset,
        match localTrackedMask d leaves t m with
        | none => 0
        | some bm => g bm (radix ^ localDeg m) := by
  have hfold (xs : List LocalMask) (hxs : xs.Nodup) (tbl : List (ℕ × ℕ)) :
      ((xs.foldl (fun acc m =>
        match localTrackedMask d leaves t m with
        | none => acc
        | some bm => insertPoly acc bm (radix ^ localDeg m)) tbl).map fun p => g p.1 p.2).sum =
      (tbl.map fun p => g p.1 p.2).sum +
        ∑ m ∈ xs.toFinset,
          match localTrackedMask d leaves t m with
          | none => 0
          | some bm => g bm (radix ^ localDeg m) := by
    induction xs generalizing tbl with
    | nil => simp
    | cons a tl ih =>
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hxs
      have hnot : a ∉ tl.toFinset := by simpa using ha
      simp only [List.foldl_cons, List.toFinset_cons, Finset.sum_insert hnot]
      cases hm : localTrackedMask d leaves t a with
      | none =>
        dsimp only
        rw [ih htl tbl]; omega
      | some bm =>
        dsimp only
        rw [ih htl (insertPoly tbl bm (radix ^ localDeg a)), sum_insertPoly_linear g hadd]
        omega
  rw [treePolyTable, hfold L hnd []]
  simp

private theorem dpRun_spec (d : Fin 16) (leaves : List (Fin 32))
    (L : Fin 8 → List LocalMask) (hnd : ∀ t, (L t).Nodup)
    (ts : List (Fin 8)) (hts : ts.Nodup) (f : Fin leaves.length → Bool) :
    trieGet (dpRun d leaves L ts) f =
      ∑ x ∈ (Fintype.piFinset fun t : Fin 8 => if t ∈ ts then (L t).toFinset else {⟨0,0,0,0,0,0,0⟩}).filter
          (fun x => ∀ k : Fin leaves.length,
            (∑ t ∈ ts.toFinset, localLeafHit d t (x t) (leaves.get k)) = if f k then 1 else 0),
        radix ^ (∑ t ∈ ts.toFinset, localDeg (x t)) := by
  let z : LocalMask := ⟨0,0,0,0,0,0,0⟩
  induction ts using List.reverseRecOn generalizing f with
  | nil =>
    change trieGet (trieOne leaves.length) f = _
    rw [trieGet_one]
    have hpi : (Fintype.piFinset fun _ : Fin 8 => ({z} : Finset LocalMask)) = {fun _ => z} := by
      ext x
      simp only [Fintype.mem_piFinset, mem_singleton, funext_iff]
    simp only [List.not_mem_nil, ↓reduceIte, List.toFinset_nil, Finset.sum_empty, pow_zero]
    change (if ∀ i : Fin leaves.length, f i = false then 1 else 0) =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin 8 => ({z} : Finset LocalMask)).filter
        (fun _ => ∀ k : Fin leaves.length, 0 = if f k = true then 1 else 0), 1
    rw [hpi]
    have hcond : (∀ k : Fin leaves.length, 0 = if f k = true then 1 else 0) ↔
        (∀ k : Fin leaves.length, f k = false) := by
      constructor <;> intro h k
      · have hk := h k
        by_cases hfk : f k = true
        · simp [hfk] at hk
        · exact Bool.eq_false_iff.mpr hfk
      · simp [h k]
    by_cases hf : ∀ k : Fin leaves.length, f k = false
    · simp only [Finset.filter_singleton, eq_true (hcond.mpr hf), eq_true hf, ↓reduceIte, Finset.sum_singleton]
    · simp only [Finset.filter_singleton, eq_false (fun h => hf (hcond.mp h)), eq_false hf, ↓reduceIte, Finset.sum_empty]
  | append_singleton xs t ih =>
    have hnod : xs.Nodup ∧ t ∉ xs := by
      rw [List.nodup_append] at hts
      exact ⟨hts.1, fun h => hts.2.2 t h t (by simp) rfl⟩
    obtain ⟨hxs_nd, ht_not⟩ := hnod
    have hstep : dpRun d leaves L (xs ++ [t]) =
        trieStep (dpRun d leaves L xs) (treePolyTable d leaves t (L t)) := by
      simp [dpRun]
    rw [hstep, trieGet_trieStep]
    have hlin : ∀ bm u v,
        trieGet (trieShiftMul bm (u + v) (dpRun d leaves L xs)) f =
        trieGet (trieShiftMul bm u (dpRun d leaves L xs)) f +
        trieGet (trieShiftMul bm v (dpRun d leaves L xs)) f := by
      intro bm u v
      simp only [trieGet_shiftMul]
      split_ifs <;> ring
    rw [sum_treePolyTable_linear d leaves t (L t) (hnd t)
      (fun bm w => trieGet (trieShiftMul bm w (dpRun d leaves L xs)) f) hlin]
    let A := Fintype.piFinset fun t' : Fin 8 => if t' ∈ xs then (L t').toFinset else {z}
    let B := (L t).toFinset
    let C := Fintype.piFinset fun t' : Fin 8 => if t' ∈ xs ++ [t] then (L t').toFinset else {z}
    have hterm (m : LocalMask) :
        (match localTrackedMask d leaves t m with
         | none => 0
         | some bm => trieGet (trieShiftMul bm (radix ^ localDeg m) (dpRun d leaves L xs)) f) =
        ∑ x ∈ A.filter (fun x => ∀ k : Fin leaves.length,
            (∑ t' ∈ xs.toFinset, localLeafHit d t' (x t') (leaves.get k)) +
              localLeafHit d t m (leaves.get k) = if f k then 1 else 0),
          radix ^ ((∑ t' ∈ xs.toFinset, localDeg (x t')) + localDeg m) := by
      cases hm : localTrackedMask d leaves t m with
      | none =>
        dsimp only
        obtain ⟨k, hk⟩ := (localTrackedMask_spec d leaves t m).2 hm
        symm
        apply Finset.sum_eq_zero
        intro x hx
        have hx' := (mem_filter.mp hx).2 k
        cases hfk : f k <;> simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hx' <;> omega
      | some bm =>
        dsimp only
        have hbits := (localTrackedMask_spec d leaves t m).1 bm hm
        rw [trieGet_shiftMul]
        by_cases hok : ∀ k : Fin leaves.length, (bm >>> k.val) % 2 = 1 → f k = true
        · simp only [eq_true hok, ↓reduceIte]
          rw [ih hxs_nd, Finset.sum_mul]
          apply Finset.sum_congr
          · ext x
            simp only [mem_filter]
            refine and_congr_right fun _ => forall_congr' fun k => ?_
            have hbk := hbits k
            have hle : (bm >>> k.val) % 2 = 0 ∨ (bm >>> k.val) % 2 = 1 := by omega
            rcases hle with h0 | h1
            · rw [← hbk, h0]; simp
            · have hfk := hok k h1
              rw [← hbk, h1]
              simp only [hfk, ↓reduceIte, Bool.false_eq_true]
              omega
          · intro x _; rw [pow_add]
        · simp only [eq_false hok, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro x hx
          push Not at hok
          obtain ⟨k, hk1, hkf⟩ := hok
          have hbk := hbits k
          have hsum := (mem_filter.mp hx).2 k
          have hfk : f k = false := Bool.eq_false_iff.mpr hkf
          simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hsum
          omega
    rw [Finset.sum_congr rfl fun m _ => hterm m]
    rw [← Finset.sum_sigma (s := (L t).toFinset)
      (t := fun m => A.filter (fun x => ∀ k : Fin leaves.length,
        (∑ t' ∈ xs.toFinset, localLeafHit d t' (x t') (leaves.get k)) +
          localLeafHit d t m (leaves.get k) = if f k then 1 else 0))
      (f := fun p => radix ^ ((∑ t' ∈ xs.toFinset, localDeg (p.2 t')) + localDeg p.1))]
    -- Bijection `(m, x) ↦ Function.update x t m` between sigma sum and `C.filter ...`!
    refine Finset.sum_bij (fun p _ => Function.update p.2 t p.1) ?_ ?_ ?_ ?_
    · rintro ⟨m, x⟩ hp
      simp only [mem_sigma, mem_filter] at hp
      obtain ⟨hmB, hxA, hall⟩ := hp
      simp only [mem_filter, Fintype.mem_piFinset]
      refine ⟨fun t' => ?_, fun k => ?_⟩
      · by_cases htt : t' = t
        · subst htt; simpa [B] using hmB
        · have hx' := (Fintype.mem_piFinset.mp hxA) t'
          simp only [Function.update_of_ne htt, List.mem_append, List.mem_singleton, htt, or_false]
          exact hx'
      · have hto : (xs ++ [t]).toFinset = insert t xs.toFinset := by ext u; simp
        have htnot : t ∉ xs.toFinset := by simpa using ht_not
        rw [hto, Finset.sum_insert htnot, Function.update_self]
        have hcong : ∑ t' ∈ xs.toFinset, localLeafHit d t' (Function.update x t m t') (leaves.get k) =
            ∑ t' ∈ xs.toFinset, localLeafHit d t' (x t') (leaves.get k) := by
          apply Finset.sum_congr rfl; intro t' ht'
          have hne : t' ≠ t := fun h => htnot (h ▸ ht')
          simp [hne]
        rw [hcong, add_comm]
        exact hall k
    · rintro ⟨m₁, x₁⟩ h₁ ⟨m₂, x₂⟩ h₂ heq
      simp only [mem_sigma, mem_filter] at h₁ h₂
      have hm : m₁ = m₂ := by have := congrFun heq t; simpa using this
      have hx : x₁ = x₂ := by
        funext t'
        by_cases htt : t' = t
        · rw [htt]
          have e1 := (Fintype.mem_piFinset.mp h₁.2.1) t
          have e2 := (Fintype.mem_piFinset.mp h₂.2.1) t
          simp only [ht_not, ite_false, mem_singleton] at e1 e2
          exact e1.trans e2.symm
        · have := congrFun heq t'; simpa [htt] using this
      cases hm; cases hx; rfl
    · intro y hy
      simp only [mem_filter, Fintype.mem_piFinset] at hy
      obtain ⟨hyC, hall⟩ := hy
      let x := Function.update y t z
      let m := y t
      refine ⟨⟨m, x⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_filter, A, Fintype.mem_piFinset]
        refine ⟨by simpa [m] using hyC t, fun t' => ?_, fun k => ?_⟩
        · by_cases htt : t' = t
          · subst htt; simp [x, ht_not]
          · have hy' := hyC t'
            simp only [List.mem_append, List.mem_singleton, htt, or_false] at hy'
            simpa [x, htt] using hy'
        · have hto : (xs ++ [t]).toFinset = insert t xs.toFinset := by ext u; simp
          have htnot : t ∉ xs.toFinset := by simpa using ht_not
          have hk := hall k
          rw [hto, Finset.sum_insert htnot] at hk
          have hcong : ∑ t' ∈ xs.toFinset, localLeafHit d t' (x t') (leaves.get k) =
              ∑ t' ∈ xs.toFinset, localLeafHit d t' (y t') (leaves.get k) := by
            apply Finset.sum_congr rfl; intro t' ht'
            have hne : t' ≠ t := fun h => htnot (h ▸ ht')
            simp [x, hne]
          rw [hcong, add_comm]
          exact hk
      · funext t'
        by_cases htt : t' = t
        · subst htt; simp [m]
        · simp [x, htt]
    · rintro ⟨m, x⟩ _
      have hto : (xs ++ [t]).toFinset = insert t xs.toFinset := by ext u; simp
      have htnot : t ∉ xs.toFinset := by simpa using ht_not
      rw [hto, Finset.sum_insert htnot, Function.update_self]
      have hcong : ∑ t' ∈ xs.toFinset, localDeg (Function.update x t m t') =
          ∑ t' ∈ xs.toFinset, localDeg (x t') := by
        apply Finset.sum_congr rfl; intro t' ht'
        have hne : t' ≠ t := fun h => htnot (h ▸ ht')
        simp [hne]
      rw [hcong, add_comm]

/-- Soundness of `mitmOverlapBound`: every family of degree-17 masks in `piFinset L` whose
shift by `d` has multiplicity `1` at every tracked leaf in `leaves` has cardinality
at most `mitmOverlapBound d leaves L`. -/
theorem card_le_mitmOverlapBound (d : Fin 16) (leaves : List (Fin 32))
    (L : Fin 8 → List LocalMask) (hnd : ∀ t, (L t).Nodup)
    (hcard : (∏ t : Fin 8, (L t).length) < radix) :
    ((Fintype.piFinset fun t : Fin 8 => (L t).toFinset).filter fun x =>
        (∑ t : Fin 8, localDeg (x t) = 17) ∧
        ∀ lf ∈ leaves, leafCount (shiftSet d (toFinset x)) lf = 1).card ≤
      mitmOverlapBound d leaves L := by
  let piAll := Fintype.piFinset fun t : Fin 8 => (L t).toFinset
  let tracked := piAll.filter fun x => ∀ k : Fin leaves.length,
    leafCount (shiftSet d (toFinset x)) (leaves.get k) = 1
  have hsub : (piAll.filter fun x =>
        (∑ t : Fin 8, localDeg (x t) = 17) ∧
        ∀ lf ∈ leaves, leafCount (shiftSet d (toFinset x)) lf = 1) ⊆
      tracked.filter (fun x => ∑ t : Fin 8, localDeg (x t) = 17) := by
    intro x hx
    simp only [mem_filter, tracked] at hx ⊢
    exact ⟨⟨hx.1, fun k => hx.2.2 _ (List.get_mem _ _)⟩, hx.2.1⟩
  apply (Finset.card_le_card hsub).trans
  have htcard : tracked.card < radix := by
    apply (Finset.card_filter_le _ _).trans_lt
    rw [Fintype.card_piFinset]
    simpa only [List.toFinset_card_of_nodup (hnd _)] using hcard
  rw [← digit_count tracked (fun x => ∑ t, localDeg (x t)) radix 17 htcard]
  apply le_of_eq
  unfold mitmOverlapBound
  dsimp only
  congr 2
  rw [trieDot_eq_sum]
  let z : LocalMask := ⟨0,0,0,0,0,0,0⟩
  let A := Fintype.piFinset fun t : Fin 8 => if t ∈ ([0,1,2,3] : List (Fin 8)) then (L t).toFinset else {z}
  let B := Fintype.piFinset fun t : Fin 8 => if t ∈ ([4,5,6,7] : List (Fin 8)) then (L t).toFinset else {z}
  have hrhs :
      (∑ f : Fin leaves.length → Bool,
        trieGet (dpRun d leaves L [0, 1, 2, 3]) f *
        trieGet (dpRun d leaves L [4, 5, 6, 7]) (fun i => !(f i))) =
      ∑ f : Fin leaves.length → Bool,
        ∑ p ∈ (A.filter fun x => ∀ k : Fin leaves.length,
            (∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (x t) (leaves.get k)) =
              if f k then 1 else 0) ×ˢ
          (B.filter fun y => ∀ k : Fin leaves.length,
            (∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (y t) (leaves.get k)) =
              if !(f k) then 1 else 0),
          radix ^ ((∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localDeg (p.1 t)) +
                   (∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localDeg (p.2 t))) := by
    apply Finset.sum_congr rfl; intro f _
    rw [dpRun_spec d leaves L hnd [0,1,2,3] (by decide) f,
      dpRun_spec d leaves L hnd [4,5,6,7] (by decide) (fun i => !(f i)),
      Finset.sum_mul_sum]
    symm
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => pow_add ..
  rw [hrhs]
  rw [← Finset.sum_sigma (s := (univ : Finset (Fin leaves.length → Bool)))
    (t := fun f =>
      (A.filter fun x => ∀ k : Fin leaves.length,
          (∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (x t) (leaves.get k)) =
            if f k then 1 else 0) ×ˢ
        (B.filter fun y => ∀ k : Fin leaves.length,
          (∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (y t) (leaves.get k)) =
            if !(f k) then 1 else 0))
    (f := fun p => radix ^ ((∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localDeg (p.2.1 t)) +
                            (∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localDeg (p.2.2 t))))]
  symm
  let glue (x y : GlobalMask) : GlobalMask := fun t => if t.val < 4 then x t else y t
  have hpart : (univ : Finset (Fin 8)) =
      ([0,1,2,3] : List (Fin 8)).toFinset ∪ ([4,5,6,7] : List (Fin 8)).toFinset := by decide
  have hdisj : Disjoint ([0,1,2,3] : List (Fin 8)).toFinset ([4,5,6,7] : List (Fin 8)).toFinset := by decide
  refine Finset.sum_bij (fun p _ => glue p.2.1 p.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨f, x, y⟩ hp
    simp only [mem_sigma, mem_univ, true_and, mem_product, mem_filter] at hp
    obtain ⟨⟨hxA, hxk⟩, ⟨hyB, hyk⟩⟩ := hp
    simp only [tracked, piAll, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun t => ?_, fun k => ?_⟩
    · by_cases ht : t.val < 4
      · have htL : t ∈ ([0,1,2,3] : List (Fin 8)) :=
          (by decide : ∀ u : Fin 8, u.val < 4 → u ∈ ([0,1,2,3] : List (Fin 8))) t ht
        have hx' := (Fintype.mem_piFinset.mp hxA) t
        simpa [glue, ht, htL] using hx'
      · have htR : t ∈ ([4,5,6,7] : List (Fin 8)) :=
          (by decide : ∀ u : Fin 8, ¬u.val < 4 → u ∈ ([4,5,6,7] : List (Fin 8))) t ht
        have hy' := (Fintype.mem_piFinset.mp hyB) t
        simpa [glue, ht, htR] using hy'
    · rw [leafCount_shift_toFinset, hpart, Finset.sum_union hdisj]
      have hL : ∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (glue x y t) (leaves.get k) =
          ∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (x t) (leaves.get k) := by
        apply Finset.sum_congr rfl; intro t ht
        have : t.val < 4 := by revert t ht; decide
        simp [glue, this]
      have hR : ∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (glue x y t) (leaves.get k) =
          ∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (y t) (leaves.get k) := by
        apply Finset.sum_congr rfl; intro t ht
        have : ¬t.val < 4 := by revert t ht; decide
        simp [glue, this]
      rw [hL, hR, hxk k, hyk k]
      by_cases hfk : f k = true
      · simp [hfk]
      · have hfk0 : f k = false := Bool.eq_false_iff.mpr hfk
        simp [hfk0]
  · rintro ⟨f₁, x₁, y₁⟩ h₁ ⟨f₂, x₂, y₂⟩ h₂ heq
    simp only [mem_sigma, mem_univ, true_and, mem_product, mem_filter] at h₁ h₂
    have hx : x₁ = x₂ := by
      funext t
      by_cases ht : t.val < 4
      · have := congrFun heq t; simpa [glue, ht] using this
      · have htL : t ∉ ([0,1,2,3] : List (Fin 8)) :=
          (by decide : ∀ u : Fin 8, ¬u.val < 4 → u ∉ ([0,1,2,3] : List (Fin 8))) t ht
        have e1 := (Fintype.mem_piFinset.mp h₁.1.1) t
        have e2 := (Fintype.mem_piFinset.mp h₂.1.1) t
        simp only [htL, ite_false, mem_singleton] at e1 e2
        exact e1.trans e2.symm
    have hy : y₁ = y₂ := by
      funext t
      by_cases ht : t.val < 4
      · have htR : t ∉ ([4,5,6,7] : List (Fin 8)) :=
          (by decide : ∀ u : Fin 8, u.val < 4 → u ∉ ([4,5,6,7] : List (Fin 8))) t ht
        have e1 := (Fintype.mem_piFinset.mp h₁.2.1) t
        have e2 := (Fintype.mem_piFinset.mp h₂.2.1) t
        simp only [htR, ite_false, mem_singleton] at e1 e2
        exact e1.trans e2.symm
      · have := congrFun heq t; simpa [glue, ht] using this
    have hf : f₁ = f₂ := by
      funext k
      have e1 := h₁.1.2 k
      have e2 := h₂.1.2 k
      rw [hx] at e1
      have e3 := e1.symm.trans e2
      by_cases hk1 : f₁ k = true <;> by_cases hk2 : f₂ k = true
      · exact hk1.trans hk2.symm
      · simp [hk1, hk2] at e3
      · simp [hk1, hk2] at e3
      · exact (Bool.eq_false_iff.mpr hk1).trans (Bool.eq_false_iff.mpr hk2).symm
    cases hf; cases hx; cases hy; rfl
  · intro w hw
    simp only [tracked, piAll, mem_filter, Fintype.mem_piFinset] at hw
    obtain ⟨hwL, hwk⟩ := hw
    let x : GlobalMask := fun t => if t.val < 4 then w t else z
    let y : GlobalMask := fun t => if t.val < 4 then z else w t
    let f : Fin leaves.length → Bool := fun k =>
      decide ((∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k)) = 1)
    have hsplit_k (k : Fin leaves.length) :
        (∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k)) +
        (∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k)) = 1 := by
      have hk := hwk k
      rw [leafCount_shift_toFinset, hpart, Finset.sum_union hdisj] at hk
      exact hk
    refine ⟨⟨f, (x, y)⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, true_and, mem_product, mem_filter]
      refine ⟨⟨?_, fun k => ?_⟩, ⟨?_, fun k => ?_⟩⟩
      · rw [Fintype.mem_piFinset]; intro t
        by_cases ht : t.val < 4
        · have htL : t ∈ ([0,1,2,3] : List (Fin 8)) := by revert t ht; decide
          simpa [x, ht, htL] using hwL t
        · have htL : t ∉ ([0,1,2,3] : List (Fin 8)) := by revert t ht; decide
          simp [x, ht, htL]
      · have hL : ∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (x t) (leaves.get k) =
            ∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k) := by
          apply Finset.sum_congr rfl; intro t ht
          have : t.val < 4 := by revert t ht; decide
          simp [x, this]
        rw [hL]
        have hs := hsplit_k k
        dsimp only [f]
        by_cases h1 : (∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k)) = 1
        · simp only [h1, decide_true, ↓reduceIte]
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false]; omega
      · rw [Fintype.mem_piFinset]; intro t
        by_cases ht : t.val < 4
        · have htR : t ∉ ([4,5,6,7] : List (Fin 8)) :=
            (by decide : ∀ u : Fin 8, u.val < 4 → u ∉ ([4,5,6,7] : List (Fin 8))) t ht
          simp [y, ht, htR]
        · have htR : t ∈ ([4,5,6,7] : List (Fin 8)) :=
            (by decide : ∀ u : Fin 8, ¬u.val < 4 → u ∈ ([4,5,6,7] : List (Fin 8))) t ht
          simpa [y, ht, htR] using hwL t
      · have hR : ∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (y t) (leaves.get k) =
            ∑ t ∈ ([4,5,6,7] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k) := by
          apply Finset.sum_congr rfl; intro t ht
          have : ¬t.val < 4 := by revert t ht; decide
          simp [y, this]
        rw [hR]
        have hs := hsplit_k k
        dsimp only [f]
        by_cases h1 : (∑ t ∈ ([0,1,2,3] : List (Fin 8)).toFinset, localLeafHit d t (w t) (leaves.get k)) = 1
        · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]; omega
        · simp only [h1, decide_false, Bool.not_false, ite_true]; omega
    · funext t; by_cases ht : t.val < 4 <;> simp [glue, x, y, ht]
  · rintro ⟨_, x, y⟩ _
    rw [hpart, Finset.sum_union hdisj]
    congr 1

/-! ## Concrete kernel-verified overlap sums for `W₃₂`, `W₃₀`, and `W₃₄` -/

/-- Eight tracked leaves (one per tree) for `W₃₂` pairwise overlap upper bounds. -/
def leaves8 : List (Fin 32) := [0, 4, 8, 12, 16, 20, 24, 28]

/-- The 2 trees belonging to block `b : Fin 4`. -/
def blockTrees (b : Fin 4) : Fin 8 × Fin 8 :=
  match b.val with
  | 0 => (0, 7)
  | 1 => (1, 6)
  | 2 => (2, 5)
  | _ => (3, 4)

/-- Block assigned to an anchor `a : Fin 16` (`a / 4`: `0 ↦ B₀, 1 ↦ B₁, 2 ↦ B₃, 3 ↦ B₂`). -/
def anchorBlock (a : Fin 16) : Fin 4 :=
  match a.val / 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 2

/-- Six tracked leaves (one per tree outside block `b`) for `W₃₀` / `W₃₄` cross-coset overlaps. -/
def leavesOutsideBlock (b : Fin 4) : List (Fin 32) :=
  let (t1, t2) := blockTrees b
  ((List.finRange 8).filter fun t => t != t1 && t != t2).map fun t => ⟨4 * t.val, by omega⟩

/-- Mode list with `list1111` everywhere except `alt` at tree `ta`. -/
def singlePerturbed (ta : Fin 8) (alt : List LocalMask) : Fin 8 → List LocalMask :=
  fun t => if t = ta then alt else list1111

/-- Sum of `W₃₂` overlap upper bounds over all 120 unordered anchor pairs (pure `List.foldl`). -/
def w32OverlapTotal : ℕ :=
  ([1, 2, 3, 4, 5, 6, 7] : List (Fin 16)).foldl
    (fun acc d => acc + 16 * mitmOverlapBound d leaves8 (fun _ => list1111)) 0 +
  8 * mitmOverlapBound 8 leaves8 (fun _ => list1111)

/-- Sum of `W₃₀` cross-coset overlap upper bounds over all 16 pairs `(a₁ ∈ {0,4,8,12}, a₂ ∈ {2,6,10,14})`. -/
def w30OverlapTotal : ℕ :=
  ([0, 4, 8, 12] : List (Fin 16)).foldl (fun acc a1 =>
    ([2, 6, 10, 14] : List (Fin 16)).foldl (fun acc2 a2 =>
      let (t1, t2) := blockTrees (anchorBlock a1)
      let lvs := leavesOutsideBlock (anchorBlock a2)
      let d := a2 - a1
      acc2 + mitmOverlapBound d lvs (singlePerturbed t1 list0011Both) +
             mitmOverlapBound d lvs (singlePerturbed t2 list0011Both)) acc) 0

/-- Sum of `W₃₄` cross-coset overlap upper bounds over all 16 pairs `(a₁ ∈ {1,5,9,13}, a₂ ∈ {3,7,11,15})`. -/
def w34OverlapTotal : ℕ :=
  ([1, 5, 9, 13] : List (Fin 16)).foldl (fun acc a1 =>
    ([3, 7, 11, 15] : List (Fin 16)).foldl (fun acc2 a2 =>
      let (t1, t2) := blockTrees (anchorBlock a1)
      let lvs := leavesOutsideBlock (anchorBlock a2)
      let d := a2 - a1
      acc2 + mitmOverlapBound d lvs (singlePerturbed t1 list1122Both) +
             mitmOverlapBound d lvs (singlePerturbed t2 list1122Both)) acc) 0

set_option maxHeartbeats 0 in
theorem w32_overlap_val : w32OverlapTotal = 318821152 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w30_overlap_val : w30OverlapTotal = 479432768 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem w34_overlap_val : w34OverlapTotal = 492664000 := by
  decide +kernel

#print axioms card_piFinset_deg
#print axioms exact_singleton_polys
#print axioms totalWeight_shift
#print axioms even_sum_of_even_totalWeight
#print axioms blockWeight_shift8
#print axioms halfWeight_shift4
#print axioms halfWeight_shift12
#print axioms card_le_mitmOverlapBound
#print axioms w32_overlap_val
#print axioms w30_overlap_val
#print axioms w34_overlap_val
end ProximityGap.ListCongruenceEighthDP
