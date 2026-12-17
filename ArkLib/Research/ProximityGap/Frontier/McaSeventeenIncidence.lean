/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaElevenIncidence

/-! # Seventeen labels on sixteen sites

The overlap inequality and partition accounting for the length-sixteen
quarter-rate exclusion. The cubic list and paired-core hypotheses are
established separately in the written and computational argument.
-/
set_option autoImplicit false

namespace ProximityGap.McaSeventeenIncidence
open Finset ProximityGap.McaElevenIncidence

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]

private theorem point_bound (n : ℕ) : 19*n ≤ n*n + 90 := by
  by_cases h : n ≤ 9
  · have hm := Nat.mul_le_mul_left (9-n) (show n ≤ 10 by omega)
    have eq : (9-n)*n + n*n = 9*n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h]
    omega
  · have hm := Nat.mul_le_mul_left (n-10) (show 9 ≤ n by omega)
    have eq : (n-10)*n + 10*n = n*n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega

private theorem transpose (A : ι → Finset X) (w : X → ℕ) :
    (∑ i, ∑ x ∈ A i, w x) = ∑ x, frequency A x * w x := by
  have one (i : ι) : (∑ x ∈ A i, w x) = ∑ x, if x ∈ A i then w x else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [one]
  rw [sum_comm]
  simp only [frequency, sum_mul, ite_mul, one_mul, zero_mul]

/-- The adjusted score of i is its full intersection weight plus 98 minus
nineteen times its length. We keep all subtractions on the opposite side. -/
theorem overlap (A : ι → Finset X) (hX : Fintype.card X = 16)
    (hi : Fintype.card ι = 17) :
    19 * (∑ i, (A i).card) + 226 ≤ ∑ i, (weight A i + 98) := by
  have tot := sum_le_sum (s := univ) fun x _ => point_bound (frequency A x)
  have mass := transpose A (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at mass
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, hX, Nat.nsmul_eq_mul] at tot
  rw [sum_add_distrib, sum_const, card_univ, hi, Nat.nsmul_eq_mul]
  unfold weight
  rw [mass, transpose A (frequency A)]
  omega

/-- Even the extremal allowances on the groups cannot cover the overlap.
The distinguished parts in the partition are four-label groups scoring
at most 56 or 54. Other parts have allowance 13 per label. A single
56 or two 54 groups use all four units of additional allowance. -/
theorem exclude_family [DecidableEq ι] (A : ι → Finset X) (hX : Fintype.card X = 16)
    (hi : Fintype.card ι = 17) (parts : Finset (Finset ι))
    (hd : Set.PairwiseDisjoint (parts : Set (Finset ι)) id)
    (cover : parts.biUnion id = univ)
    (allow : Finset ι → ℕ)
    (hs : ∀ C ∈ parts, (∑ i ∈ C, (weight A i + 98)) ≤
      (∑ i ∈ C, 19 * (A i).card) + allow C)
    (hc : (∑ C ∈ parts, allow C) ≤ 13 * 17 + 4) : False := by
  have total := sum_le_sum (s := parts) hs
  have expand (f : ι → ℕ) : (∑ C ∈ parts, ∑ i ∈ C, f i) = ∑ i, f i := by
    simpa only [cover, id_eq] using (sum_biUnion (f := f) hd).symm
  rw [sum_add_distrib, expand, expand, ← mul_sum] at total
  have := overlap A hX hi
  omega

#print axioms overlap
#print axioms exclude_family

end ProximityGap.McaSeventeenIncidence
