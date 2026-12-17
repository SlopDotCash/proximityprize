/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-! # A four-line consisting of high sites in any fourteen-site linear space

This is the purely combinatorial first step of the projective fourteen-site
exclusion. The geometric input is stated directly as uniqueness of a line
through two distinct sites; no realizability conclusion is assumed.
-/

set_option autoImplicit false

namespace ProximityGap.FourLineHighSites

open Finset
variable {I : Type*} [DecidableEq I]

/-- Number of selected four-lines through a site. -/
def degree (L : Finset (Finset I)) (p : I) : ℕ :=
  (L.filter fun K => p ∈ K).card

/-- Four-lines through a site use three disjoint other sites each. -/
theorem degree_bound (P : Finset I) (L : Finset (Finset I))
    (hP : P.card = 14)
    (hsize : ∀ K ∈ L, K.card = 4) (hsub : ∀ K ∈ L, K ⊆ P)
    (hunique : ∀ K ∈ L, ∀ H ∈ L, ∀ p ∈ K, ∀ q ∈ K,
      p ∈ H → q ∈ H → p ≠ q → K = H) (p : I) (hp : p ∈ P) :
    degree L p ≤ 4 := by
  let A := L.filter fun K => p ∈ K
  have dis : (↑A : Set (Finset I)).PairwiseDisjoint (fun K => K.erase p) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro q hq hq'
    apply ne
    exact hunique K (mem_filter.mp hk).1 H (mem_filter.mp hh).1
      p (mem_filter.mp hk).2 q (mem_erase.mp hq).2
      (mem_filter.mp hh).2 (mem_erase.mp hq').2 (mem_erase.mp hq).1.symm
  have sub : A.biUnion (fun K => K.erase p) ⊆ P.erase p := by
    intro q hq
    obtain ⟨K,hk,hq⟩ := mem_biUnion.mp hq
    exact mem_erase.mpr ⟨(mem_erase.mp hq).1,
      hsub K (mem_filter.mp hk).1 (mem_erase.mp hq).2⟩
  have cap := card_le_card sub
  rw [card_biUnion dis,card_erase_of_mem hp,hP] at cap
  have each (K : Finset I) (hk : K ∈ A) : (K.erase p).card = 3 := by
    rw [card_erase_of_mem (mem_filter.mp hk).2,hsize K (mem_filter.mp hk).1]
  rw [sum_congr rfl each] at cap
  simp only [sum_const,nsmul_eq_mul] at cap
  change A.card ≤ 4
  norm_num at cap
  omega

/-- Double-counting the selected four-line flags. -/
theorem total_degree (P : Finset I) (L : Finset (Finset I))
    (hsize : ∀ K ∈ L, K.card = 4) (hsub : ∀ K ∈ L, K ⊆ P) :
    ∑ p ∈ P, degree L p = 4*L.card := by
  calc
    ∑ p ∈ P, degree L p = ∑ p ∈ P, ∑ K ∈ L, if p ∈ K then (1 : ℕ) else 0 := by
      simp [degree]
    _ = ∑ K ∈ L, ∑ p ∈ P, if p ∈ K then (1 : ℕ) else 0 := sum_comm
    _ = ∑ K ∈ L, 4 := by
      apply sum_congr rfl
      intro K hK
      rw [sum_boole]
      have hf : P.filter (fun p => p ∈ K) = K := by
        ext p
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨hsub K hK h,h⟩⟩
      simp [hf,hsize K hK]
    _ = 4*L.card := by simp [Nat.mul_comm]

/-- Thirteen selected four-lines on fourteen sites force a selected line
whose four sites each have degree four. -/
theorem exists_all_high_line (P : Finset I) (L : Finset (Finset I))
    (hP : P.card = 14) (hL : 13 ≤ L.card)
    (hsize : ∀ K ∈ L, K.card = 4) (hsub : ∀ K ∈ L, K ⊆ P)
    (hunique : ∀ K ∈ L, ∀ H ∈ L, ∀ p ∈ K, ∀ q ∈ K,
      p ∈ H → q ∈ H → p ≠ q → K = H) :
    ∃ K ∈ L, ∀ p ∈ K, degree L p = 4 := by
  let H := P.filter fun p => degree L p = 4
  let B := P.filter fun p => degree L p ≠ 4
  have hdeg (p : I) (hp : p ∈ P) : degree L p ≤ 4 :=
    degree_bound P L hP hsize hsub hunique p hp
  have hcounts : H.card + B.card = 14 := by
    have ht := sum_filter_add_sum_filter_not P (fun p => degree L p = 4) (fun _ => 1 : I → ℕ)
    simpa [H,B,hP] using ht
  have hhigh : ∑ p ∈ H, degree L p = 4*H.card := by
    calc
      _ = ∑ _p ∈ H, 4 := sum_congr rfl (fun p hp => (mem_filter.mp hp).2)
      _ = _ := by simp [Nat.mul_comm]
  have hlow : ∑ p ∈ B, degree L p ≤ 3*B.card := by
    calc
      _ ≤ ∑ _p ∈ B, 3 := by
        apply sum_le_sum
        intro p hp
        have := hdeg p (mem_filter.mp hp).1
        have := (mem_filter.mp hp).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hsum : ∑ p ∈ H, degree L p + ∑ p ∈ B, degree L p = 4*L.card := by
    rw [← total_degree P L hsize hsub]
    exact sum_filter_add_sum_filter_not P (fun p => degree L p = 4) (degree L)
  have hb : B.card ≤ 4 := by omega
  by_contra hnone
  push Not at hnone
  have hcover : L ⊆ B.biUnion (fun p => L.filter fun K => p ∈ K) := by
    intro K hK
    obtain ⟨p,hp,hbad⟩ := hnone K hK
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hsub K hK hp,hbad⟩,
      mem_filter.mpr ⟨hK,hp⟩⟩
  have hcap := (card_le_card hcover).trans card_biUnion_le
  change L.card ≤ ∑ p ∈ B, degree L p at hcap
  omega

#print axioms degree_bound
#print axioms exists_all_high_line

end ProximityGap.FourLineHighSites
