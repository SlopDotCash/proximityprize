/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipped incidences and extraction of a regular factor

Each label has nonnegative shares summing to one across the assigned
third-order factors. Clip independently by factor. The seven geometric
bounds and the cost of singular and mixed incidences are inputs. This
file proves the resulting finite accounting and the regular-factor
threshold, without requiring the strict assignment to agree with every
positive share.
-/

set_option autoImplicit false
namespace ProximityGap.McaClippedMass

open Finset

variable {ι α : Type*}

/-- Total share of a factor over the selected labels. -/
def mass (L : Finset α) (p : ι → α → ℚ) (i : ι) : ℚ := ∑ z ∈ L, p i z

def cap (B : ℚ) (e : ι → ℕ) (i : ι) : ℚ := (e i : ℚ) * B / 45

/-- Use a single scale on each factor, which can differ across factors
at the same label. The denominator is used only for an overfull factor. -/
def clip (L : Finset α) (p : ι → α → ℚ) (B : ℚ) (e : ι → ℕ) (i : ι) (z : α) : ℚ :=
  if cap B e i < mass L p i then p i z * (cap B e i / mass L p i) else p i z

def heavy (S : Finset ι) (L : Finset α) (p : ι → α → ℚ) (B : ℚ) (e : ι → ℕ) :=
  S.filter fun i => cap B e i < mass L p i

def idx (e : ι → ℕ) (G : Finset ι) := ∑ i ∈ G, e i

variable {S : Finset ι} {L : Finset α} {p : ι → α → ℚ} {B lower : ℚ} {e : ι → ℕ}

private theorem cap_nonneg (hB : 0 < B) (e : ι → ℕ) (i : ι) : 0 ≤ cap B e i :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) hB.le) (by decide)

theorem clip_bounds (hB : 0 < B) (L : Finset α) (e : ι → ℕ)
    {i : ι} {z : α} (hz : 0 ≤ p i z) :
    0 ≤ clip L p B e i z ∧ clip L p B e i z ≤ p i z := by
  unfold clip
  split
  · rename_i h
    have hc := cap_nonneg hB e i
    have hm := lt_of_le_of_lt hc h
    exact ⟨mul_nonneg hz (div_nonneg hc hm.le),
      mul_le_of_le_one_right hz ((div_le_iff₀ hm).mpr (by simpa using h.le))⟩
  · exact ⟨hz, le_rfl⟩

theorem clip_mass (hB : 0 < B) (L : Finset α) (p : ι → α → ℚ) (e : ι → ℕ) (i : ι) :
    mass L (clip L p B e) i = min (cap B e i) (mass L p i) := by
  by_cases h : cap B e i < mass L p i
  · rw [min_eq_left h.le]
    have hm := (lt_of_le_of_lt (cap_nonneg hB e i) h).ne'
    unfold mass at *
    simp only [clip, mass, h, ↓reduceIte, ← sum_mul]
    exact mul_div_cancel₀ _ hm
  · rw [min_eq_right (le_of_not_gt h)]
    unfold mass at *
    simp only [clip, mass, h, ↓reduceIte]

theorem full_mass (hp : ∀ z ∈ L, ∑ i ∈ S, p i z = 1) :
    ∑ i ∈ S, mass L p i = (L.card : ℚ) := by
  unfold mass
  rw [sum_comm, sum_congr rfl hp]
  simp

private theorem sum_caps (B : ℚ) (e : ι → ℕ) (G : Finset ι) :
    ∑ i ∈ G, cap B e i = (idx e G : ℚ) * B / 45 := by
  simp only [cap, idx, Nat.cast_sum, sum_div, sum_mul]

/-- The clipped mass on the exceptional product is exact. -/
theorem saturated (hB : 0 < B) (S : Finset ι) (L : Finset α) (p : ι → α → ℚ) (e : ι → ℕ) :
    ∑ i ∈ heavy S L p B e, mass L (clip L p B e) i =
      (idx e (heavy S L p B e) : ℚ) * B / 45 := by
  rw [← sum_caps]
  refine sum_congr rfl fun i hi => ?_
  rw [clip_mass hB, min_eq_left (mem_filter.mp hi).2.le]

/-- Complementary shares remain intact even on labels meeting both products. -/
theorem balance (hB : 0 < B) (hp : ∀ z ∈ L, ∑ i ∈ S, p i z = 1) (e : ι → ℕ) :
    (L.card : ℚ) + (idx e (heavy S L p B e) : ℚ) * B / 45 =
      (∑ i ∈ S, mass L (clip L p B e) i) + ∑ i ∈ heavy S L p B e, mass L p i := by
  rw [← full_mass hp, ← saturated hB S L p e]
  let f := fun i => cap B e i < mass L p i
  have split₁ := sum_filter_add_sum_filter_not S f (mass L p)
  have split₂ := sum_filter_add_sum_filter_not S f (mass L (clip L p B e))
  have he : ∑ i ∈ S with ¬ f i, mass L (clip L p B e) i =
      ∑ i ∈ S with ¬ f i, mass L p i := by
    refine sum_congr rfl fun i hi => ?_
    rw [clip_mass hB, min_eq_right (le_of_not_gt (mem_filter.mp hi).2)]
  rw [he] at split₂
  unfold heavy
  dsimp [f] at split₁ split₂
  linarith only [split₁, split₂]

/-- Geometric inputs after normalizing by the label budget. The global rows
allow 514 millionths for the exceptional charge, plus the indicated
lower-order charge. Each subproduct row includes its own exceptional charge,
strictly less than the 1/500 reserved from its target. -/
structure SevenRows (S : Finset ι) (e : ι → ℕ) (c : ι → ℚ) (B lower : ℚ) : Prop where
  high : 76 ≤ idx e S → idx e S ≤ 86 →
    (∑ i ∈ S, c i) ≤ (920000 + 514) * B / 1000000 ∧ lower ≤ 5150 * B / 1000000
  middle : 45 ≤ idx e S → idx e S ≤ 75 →
    (∑ i ∈ S, c i) ≤ (808000 + 514) * B / 1000000 ∧ lower ≤ 61000 * B / 1000000
  low : idx e S ≤ 44 →
    (∑ i ∈ S, c i) ≤ (665000 + 514) * B / 1000000 ∧ lower ≤ 223000 * B / 1000000
  row42 : ∀ G ⊆ S, 28 ≤ idx e G → idx e G ≤ 42 → (∑ i ∈ G, c i) < 28 * B / 45
  row27 : ∀ G ⊆ S, 21 ≤ idx e G → idx e G ≤ 27 → (∑ i ∈ G, c i) < 21 * B / 45
  row20 : ∀ G ⊆ S, 18 ≤ idx e G → idx e G ≤ 20 → (∑ i ∈ G, c i) < 18 * B / 45
  row17 : ∀ G ⊆ S, idx e G = 17 → (∑ i ∈ G, c i) < 17 * B / 45

theorem SevenRows.global_bound {c : ι → ℚ} (r : SevenRows S e c B lower)
    (hB : 0 < B) (he : idx e S ≤ 86) :
    (∑ i ∈ S, c i) + lower < 926 * B / 1000 := by
  by_cases hi : 76 ≤ idx e S
  · obtain ⟨h, h'⟩ := r.high hi he
    linarith
  by_cases hm : 45 ≤ idx e S
  · obtain ⟨h, h'⟩ := r.middle hm (by omega)
    linarith
  obtain ⟨h, h'⟩ := r.low (by omega)
  linarith

/-- Ceilings in millionths, rounding the better of the ordinary and
mixed charges upwards. Indices one and two use the index-three allowance. -/
def singularPPM : ℕ → ℕ
  | 0 => 0
  | 1 | 2 | 3 => 13572
  | 4 => 19993
  | 5 => 26415
  | 6 => 26691
  | 7 => 26967
  | 8 => 27243
  | 9 => 27519
  | 10 => 27795
  | 11 => 35954
  | 12 => 45326
  | 13 => 55961
  | 14 => 67910
  | 15 => 81223
  | _ => 95950

theorem singular_room (s : ℕ) (hs : s ≤ 16) (hB : 0 < B) :
    (singularPPM s : ℚ) * B / 1000000 + s * B / 48 <
      74 * B / 1000 + s * B / 45 := by
  have h : ∀ i : Fin 17, 720 * singularPPM i.val < 720 * 74000 + 1000000 * i.val := by
    decide
  have h' : 720 * (singularPPM s : ℚ) < 720 * 74000 + 1000000 * (s : ℚ) := by
    exact_mod_cast h ⟨s, by omega⟩
  linarith only [mul_lt_mul_of_pos_right h' hB]

/-- An exactly saturated subproduct has index at most sixteen. -/
theorem SevenRows.saturated_small {c : ι → ℚ} (r : SevenRows S e c B lower)
    (hB : 0 < B) (hl : 0 ≤ lower) (he : idx e S ≤ 86)
    (hc : ∀ i ∈ S, 0 ≤ c i) {G : Finset ι} (hG : G ⊆ S)
    (hs : ∑ i ∈ G, c i = (idx e G : ℚ) * B / 45) :
    idx e G ≤ 16 := by
  have hg := r.global_bound hB he
  have hm := sum_le_sum_of_subset_of_nonneg hG (fun i hi _ => hc i hi)
  have h42 : idx e G ≤ 42 := by
    by_contra! hn
    have ht : (43 : ℚ) ≤ idx e G := by exact_mod_cast hn
    linarith only [hl, hB, hs, hm, hg, mul_le_mul_of_nonneg_right ht hB.le]
  have h27 : idx e G ≤ 27 := by
    by_contra! hn
    have ht : (28 : ℚ) ≤ idx e G := by exact_mod_cast hn
    linarith only [r.row42 G hG hn h42, hs, mul_le_mul_of_nonneg_right ht hB.le]
  have h20 : idx e G ≤ 20 := by
    by_contra! hn
    have ht : (21 : ℚ) ≤ idx e G := by exact_mod_cast hn
    linarith only [r.row27 G hG hn h27, hs, mul_le_mul_of_nonneg_right ht hB.le]
  have h17 : idx e G ≤ 17 := by
    by_contra! hn
    have ht : (18 : ℚ) ≤ idx e G := by exact_mod_cast hn
    linarith only [r.row20 G hG hn h20, hs, mul_le_mul_of_nonneg_right ht hB.le]
  by_contra! hn
  have h17' : idx e G = 17 := by omega
  have hlt := r.row17 G hG h17'
  rw [hs, h17'] at hlt
  norm_num at hlt

/-- Input for the two proper intersections. The total original share
outside the regular labels is bounded by the singular and mixed charges.
The sum of the regular labels can count only the original strict factor. -/
def SingularBound (G : Finset ι) (e : ι → ℕ) (original regular : ι → ℚ) (B : ℚ) : Prop :=
  (∑ i ∈ G, original i) ≤ (∑ i ∈ G, regular i) +
    (singularPPM (idx e G) : ℚ) * B / 1000000

/-- More than B labels force a regular factor above its index times B/48.
The conclusion also retains the factor's membership in the exceptional
product and the index bound on that entire product. -/
theorem extract_regular (regular : ι → ℚ) (hB : 0 < B) (hl : 0 ≤ lower)
    (he : idx e S ≤ 86) (hp : ∀ i ∈ S, ∀ z ∈ L, 0 ≤ p i z)
    (ht : ∀ z ∈ L, ∑ i ∈ S, p i z = 1)
    (rows : SevenRows S e (mass L (clip L p B e)) B lower)
    (bill : idx e (heavy S L p B e) ≤ 16 →
      SingularBound (heavy S L p B e) e (mass L p) regular B)
    (over : B < lower + L.card) :
    idx e (heavy S L p B e) ≤ 16 ∧
      ∃ i ∈ heavy S L p B e, (e i : ℚ) * B / 48 < regular i := by
  let G := heavy S L p B e
  have hc : ∀ i ∈ S, 0 ≤ mass L (clip L p B e) i := by
    intro i hi
    exact sum_nonneg fun z hz => (clip_bounds hB L e (hp i hi z hz)).1
  have hG : G ⊆ S := filter_subset _ _
  have hs := rows.saturated_small hB hl he hc hG (saturated hB S L p e)
  refine ⟨hs, ?_⟩
  by_contra! h
  have hreg : ∑ i ∈ G, regular i ≤ (idx e G : ℚ) * B / 48 := by
    calc
      _ ≤ ∑ i ∈ G, (e i : ℚ) * B / 48 := sum_le_sum h
      _ = _ := by simp only [idx, Nat.cast_sum, sum_div, sum_mul]
  have hmix := bill hs
  unfold SingularBound at hmix
  have hroom := singular_room _ hs hB
  have hbalance := balance hB ht e
  have hglobal := rows.global_bound hB he
  unfold G at *
  linarith only [hglobal, hbalance, hroom, hmix, hreg, over]

/-- Conditional budget conclusion once the compactness and terminal
estimates rule out such a regular factor. -/
theorem budget (regular : ι → ℚ) (hB : 0 < B) (hl : 0 ≤ lower)
    (he : idx e S ≤ 86) (hp : ∀ i ∈ S, ∀ z ∈ L, 0 ≤ p i z)
    (ht : ∀ z ∈ L, ∑ i ∈ S, p i z = 1)
    (rows : SevenRows S e (mass L (clip L p B e)) B lower)
    (bill : idx e (heavy S L p B e) ≤ 16 →
      SingularBound (heavy S L p B e) e (mass L p) regular B)
    (terminal : idx e (heavy S L p B e) ≤ 16 →
      ∀ i ∈ heavy S L p B e, regular i ≤ (e i : ℚ) * B / 48) :
    lower + L.card ≤ B := by
  by_contra! over
  obtain ⟨hs, i, hi, h⟩ := extract_regular regular hB hl he hp ht rows bill over
  exact h.not_ge (terminal hs i hi)

/-- A simple incidence in the selected product at a label also meeting
the complement has total order at least two across all factors. -/
theorem mixed_half {m x : ℚ} (hm : 2 ≤ m) (hx : 0 ≤ x) (h : m * x ≤ 1) :
    x ≤ 1 / 2 := by
  linarith only [mul_le_mul_of_nonneg_right hm hx, h]

private theorem one_share {s m w x y : ℚ}
    (hs : s = 1 ∨ 2 ≤ s) (hm : s ≤ m) (hw : 1 ≤ w)
    (hx : m * x ≤ w) (hy : m * y ≤ s - w) :
    w * (x + y) - x ≤ (s - 1) * w / 2 := by
  have h₁ : 0 < m := by rcases hs with h | h <;> linarith
  have h₂ : 0 ≤ w := by linarith
  apply le_of_mul_le_mul_left _ h₁
  calc
    _ ≤ w * (s - 1) := by
      linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw),
        mul_le_mul_of_nonneg_left hy h₂]
    _ ≤ _ := by
      rcases hs with h | h
      · simp [h]
      · have h₃ : 0 ≤ (s - 1) * w := mul_nonneg (by linarith) h₂
        linarith only [mul_le_mul_of_nonneg_right (h.trans hm) h₃]

/-- Pointwise fixed-divisor payment on a subproduct. The shares `b`
may be clipped independently. The full order `m` includes the factors
outside `G`, even when the strictly assigned factor lies outside it.
The weights `a` are the fixed multiplicities. -/
theorem fixed_payment (G : Finset ι) (ord : ι → ℕ) (a b : ι → ℚ) (m : ℚ)
    (hs : 0 < idx ord G) (hm : (idx ord G : ℚ) ≤ m)
    (ha : ∀ i ∈ G, 0 ≤ a i) (hb : ∀ i ∈ G, 0 ≤ b i ∧ m * b i ≤ (ord i : ℚ)) :
    (∑ i ∈ G, b i) * (∑ i ∈ G, a i * ord i) - (∑ i ∈ G, a i * b i) ≤
      ((idx ord G : ℚ) - 1) / 2 * (∑ i ∈ G, a i * ord i) := by
  classical
  have gap : (idx ord G : ℚ) = 1 ∨ 2 ≤ (idx ord G : ℚ) := by
    by_cases h : idx ord G = 1
    · left
      exact_mod_cast h
    · right
      exact_mod_cast (show 2 ≤ idx ord G by omega)
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : ord i = 0
  · simp only [h, Nat.cast_zero, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (ha i hi) (hb i hi).1)
  have hw : (1 : ℚ) ≤ ord i := by exact_mod_cast (show 1 ≤ ord i by omega)
  have hy : m * (∑ j ∈ G.erase i, b j) ≤ (idx ord G : ℚ) - ord i := by
    unfold idx
    rw [mul_sum, Nat.cast_sum, ← sum_erase_add _ _ hi, add_sub_cancel_right]
    exact sum_le_sum fun j hj => (hb j (mem_of_mem_erase hj)).2
  have bound := one_share gap hm hw (hb i hi).2 hy
  rw [← sum_erase_add _ b hi]
  linarith only [mul_le_mul_of_nonneg_left bound (ha i hi)]

#print axioms fixed_payment
#print axioms mixed_half
#print axioms clip_bounds
#print axioms clip_mass
#print axioms balance
#print axioms singular_room
#print axioms extract_regular
#print axioms budget

end ProximityGap.McaClippedMass
