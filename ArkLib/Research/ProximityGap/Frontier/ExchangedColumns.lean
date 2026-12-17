/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Weighted counting of occupied columns

This is the double count in §5 of `docs/research/proximity-gap/exchanged-hits.md`.
Integer weights may be rounded up at a common scale. Each occupant pays its weight
once for every other occupant of the same column, out of an initial two copies.
The resulting signed charge avoids division even when two occupants have odd total
weight. The incidence and neighbor bounds are hypotheses.
-/

namespace ProximityGap.ExchangedColumns

open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- Twice the contribution of one member to a column with occupant set `S`. -/
def charge (S : Finset ι) (a : ι → ℤ) (i : ι) : ℤ :=
  if i ∈ S then (3 - (S.card : ℤ)) * a i else 0

/-- A column costs at most twice its weight cap. Three or more occupants
give a nonpositive contribution. -/
theorem column_bound (S : Finset ι) (a : ι → ℤ) (b : ℤ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : 0 ≤ b) (hab : ∀ i ∈ S, a i ≤ b) :
    ∑ i ∈ S, charge S a i ≤ 2 * b := by
  have hsum : ∑ i ∈ S, charge S a i = (3 - (S.card : ℤ)) * ∑ i ∈ S, a i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  rw [hsum]
  by_cases h : 3 ≤ S.card
  · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (sum_nonneg ha)).trans (by omega)
  have hcap : ∑ i ∈ S, a i ≤ (S.card : ℤ) * b := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hab
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard with h0 | h1 | h2
  · rw [h0] at hcap ⊢
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hcap ⊢
    omega
  · rw [h1] at hcap ⊢
    simp only [Nat.cast_one, one_mul] at hcap ⊢
    omega
  · rw [h2] at hcap ⊢
    simp only [Nat.cast_ofNat] at hcap ⊢
    omega

/-- Count the other occupants once by column and once by neighbor.
A neighbor may share at most nine columns with the distinguished member. -/
theorem excess_bound (columns : Finset κ) (hits : κ → Finset ι) (i : ι)
    (neighbors : Finset ι) (D : ℤ) (hdeg : (neighbors.card : ℤ) ≤ D)
    (hcover : ∀ c ∈ columns, i ∈ hits c → (hits c).erase i ⊆ neighbors)
    (hpair : ∀ j ∈ neighbors,
      ((columns.filter fun c => i ∈ hits c).filter fun c => j ∈ hits c).card ≤ 9) :
    ∑ c ∈ columns.filter (fun c => i ∈ hits c), ((hits c).card - 1 : ℤ) ≤ 9 * D := by
  calc
    _ ≤ ∑ c ∈ columns.filter (fun c => i ∈ hits c),
        ∑ j ∈ neighbors, if j ∈ hits c then (1 : ℤ) else 0 := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨hc, hi⟩ := mem_filter.mp hc
      have hsub : (hits c).erase i ⊆ neighbors.filter fun j => j ∈ hits c :=
        fun j hj => mem_filter.mpr ⟨hcover c hc hi hj, (mem_erase.mp hj).2⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem hi] at hcard
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      omega
    _ ≤ ∑ _j ∈ neighbors, (9 : ℤ) := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have := hpair j hj
      omega
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      omega

/-- If the sum of the numbers of other occupants is at most `9 * D`,
the rounded weight condition guarantees two scaled units for this member. -/
theorem member_charge (columns : Finset κ) (hits : κ → Finset ι) (a : ι → ℤ)
    (i : ι) (W D scale : ℤ) (ha : 0 ≤ a i)
    (hW : ((columns.filter fun c => i ∈ hits c).card : ℤ) = W)
    (hD : ∑ c ∈ columns.filter (fun c => i ∈ hits c), ((hits c).card - 1 : ℤ) ≤ 9 * D)
    (hweight : 2 * scale ≤ (2 * W - 9 * D) * a i) :
    2 * scale ≤ ∑ c ∈ columns, charge (hits c) a i := by
  unfold charge
  rw [← sum_filter, ← sum_mul]
  refine hweight.trans (mul_le_mul_of_nonneg_right ?_ ha)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hW]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hW] at hD
  omega

/-- Sum first over members and then over columns to bound the scaled list size. -/
theorem list_bound (members : Finset ι) (columns : Finset κ) (hits : κ → Finset ι)
    (a : ι → ℤ) (b : κ → ℤ) (scale : ℤ)
    (hsub : ∀ c ∈ columns, hits c ⊆ members)
    (ha : ∀ i ∈ members, 0 ≤ a i) (hb : ∀ c ∈ columns, 0 ≤ b c)
    (hab : ∀ c ∈ columns, ∀ i ∈ hits c, a i ≤ b c)
    (hcharge : ∀ i ∈ members, 2 * scale ≤ ∑ c ∈ columns, charge (hits c) a i) :
    (members.card : ℤ) * scale ≤ ∑ c ∈ columns, b c := by
  have h : 2 * ((members.card : ℤ) * scale) ≤ 2 * ∑ c ∈ columns, b c := by
    calc
      _ = ∑ _i ∈ members, 2 * scale := by rw [sum_const, nsmul_eq_mul, mul_left_comm]
      _ ≤ ∑ i ∈ members, ∑ c ∈ columns, charge (hits c) a i := sum_le_sum hcharge
      _ = ∑ c ∈ columns, ∑ i ∈ members, charge (hits c) a i := sum_comm
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun c hc => ?_
        rw [← sum_subset (hsub c hc) (fun i _ hi => show charge (hits c) a i = 0 from ite_eq_right hi)]
        exact column_bound _ _ _ (fun i hi => ha i (hsub c hc hi)) (hb c hc) (hab c hc)
  omega

#print axioms column_bound
#print axioms excess_bound
#print axioms member_charge
#print axioms list_bound

end ProximityGap.ExchangedColumns
