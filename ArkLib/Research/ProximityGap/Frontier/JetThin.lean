/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Thin coefficient widths and a local jet rank sum

Fix the positive-slot exponents. For value exponent a the coefficient
width is L − Da, truncated at zero. Send the i-th thin exponent to
the local rank summand at index i / c. Each summand pays at most c
times provided s + 1 ≤ cD. In particular c = 1 works below order D
and c = 2 also covers order D when D is positive.
-/

namespace ProximityGap.JetThin

open Finset

/-- Rank contribution of a consecutive block of value exponents. -/
def rankSum (L D m s h : ℕ) : ℕ :=
  ∑ a ∈ range h, min (L - D * a) (m - (s + 1) * a)

/-- Full width of the suffix beginning at z, including possible zero widths. -/
def thinSum (L D z h : ℕ) : ℕ :=
  ∑ a ∈ Ico z h, (L - D * a)

/-- The number of widths reaching the order m. -/
def thick (L D m h : ℕ) : ℕ :=
  ((range h).filter fun a => m ≤ L - D * a).card

/-- With the actual thick count as the starting index, the first width
of a nonempty suffix is strictly below m. -/
theorem first_thin {L D m h : ℕ} (hz : thick L D m h < h) :
    L - D * thick L D m h < m := by
  let z := thick L D m h
  by_contra! he
  have sub : range (z + 1) ⊆ (range h).filter fun a => m ≤ L - D * a := by
    intro a ha
    have haz : a ≤ z := Nat.le_of_lt_succ (mem_range.mp ha)
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt haz hz),
      he.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left D haz) _)⟩
  have bound := card_le_card sub
  rw [card_range] at bound
  exact Nat.not_succ_le_self z bound

/-- The thin suffix is exactly the set of indices with width below m. -/
theorem thin_indices (L D m h : ℕ) :
    Ico (thick L D m h) h = (range h).filter fun a => L - D * a < m := by
  ext a
  rw [mem_Ico, mem_filter, mem_range]
  constructor
  · rintro ⟨ha, hh⟩
    exact ⟨hh, lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.mul_le_mul_left D ha) _)
      (first_thin (lt_of_le_of_lt ha hh))⟩
  · rintro ⟨hh, ha⟩
    have sub : ((range h).filter fun i => m ≤ L - D * i) ⊆ range a := by
      intro i hi
      apply mem_range.mpr
      by_contra! bad
      exact ha.not_ge ((mem_filter.mp hi).2.trans
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left D bad) _))
    exact ⟨(card_le_card sub).trans_eq (card_range a), hh⟩

private theorem repeat_sum (f : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (h : ℕ) :
    (∑ i ∈ range (c * h), f (i / c)) = c * ∑ a ∈ range h, f a := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, Nat.mul_add]
    congr 1
    have term (i : ℕ) (hi : i ∈ range c) : f ((c * h + i) / c) = f h := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt (mem_range.mp hi),
        Nat.zero_add]
    rw [sum_congr rfl term, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]

/-- If the first width of the suffix is at most m, the rank sum covers
the suffix up to a factor c. The hypothesis is vacuous for an empty suffix. -/
theorem thin_le_mul_rank {L D m s z h c : ℕ}
    (hz : z < h → L - D * z ≤ m) (hc : 0 < c) (hs : s + 1 ≤ c * D) :
    thinSum L D z h ≤ c * rankSum L D m s h := by
  let f (a : ℕ) := min (L - D * a) (m - (s + 1) * a)
  unfold thinSum
  rw [sum_Ico_eq_sum_range]
  change _ ≤ c * ∑ a ∈ range h, f a
  rw [← repeat_sum f hc]
  have hsize : h - z ≤ c * h := (Nat.sub_le h z).trans (Nat.le_mul_of_pos_left h hc)
  refine le_trans (b := ∑ i ∈ range (h - z), f (i / c)) (sum_le_sum ?_)
    (sum_le_sum_of_subset (range_mono hsize))
  intro i hi
  have hi' := mem_range.mp hi
  have first := hz (by omega)
  have step : (s + 1) * (i / c) ≤ D * i := by
    calc
      _ ≤ c * D * (i / c) := Nat.mul_le_mul_right _ hs
      _ = D * (c * (i / c)) := by rw [Nat.mul_comm c D, Nat.mul_assoc]
      _ ≤ D * i := Nat.mul_le_mul_left D (Nat.mul_div_le i c)
  apply le_min
  · exact Nat.sub_le_sub_left (Nat.mul_le_mul_left D
      ((Nat.div_le_self i c).trans (Nat.le_add_left i z))) _
  · rw [Nat.mul_add]
    omega

/-- Below order D, each local rank summand is used only once. -/
theorem thin_le_rank {L D m s z h : ℕ}
    (hz : z < h → L - D * z ≤ m) (hs : s < D) :
    thinSum L D z h ≤ rankSum L D m s h := by
  simpa using thin_le_mul_rank (s := s) hz (c := 1) (by decide) (by omega)

/-- At orders through D, each local rank summand is used at most twice. -/
theorem thin_le_twice_rank {L D m s z h : ℕ}
    (hz : z < h → L - D * z ≤ m) (hs : s ≤ D) (hD : 1 ≤ D) :
    thinSum L D z h ≤ 2 * rankSum L D m s h :=
  thin_le_mul_rank hz (by decide) (by omega)

#print axioms first_thin
#print axioms thin_indices
#print axioms thin_le_mul_rank
#print axioms thin_le_rank
#print axioms thin_le_twice_rank

end ProximityGap.JetThin
