/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineCoreExclusion

/-! # Summing actual full-core neighbor charges by site degrees -/
set_option autoImplicit false
namespace ProximityGap.AffineCoreExclusion
open Finset
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

def neighbors (L : Finset (Finset I)) (K : Finset I) : Finset (Finset I) :=
  L.filter fun H => K ≠ H ∧ (K ∩ H).Nonempty

def degree (L : Finset (Finset I)) (i : I) : ℕ := (L.filter fun K => i ∈ K).card

private theorem ordered_pair_cost (d : ℕ) : 14*d ≤ d*(d-1)+56 := by
  by_cases small : d ≤ 7
  · have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have h : 0 ≤ (d-7)*(d-8) := Nat.zero_le _
    have e : d*(d-1)+56 = 14*d+(d-7)*(d-8) := by
      have h1 : d-1+1=d := by omega
      have h7 : d-7+7=d := by omega
      have h8 : d-8+8=d := by omega
      nlinarith
    rw [e]
    omega

/-- Sum of site degrees for a uniform full-core family. -/
theorem degree_sum (L : Finset (Finset I)) {r : ℕ} (size : ∀ K ∈ L, K.card = r) :
    ∑ i : I, degree L i = r*L.card := by
  simp only [degree,card_filter]
  rw [sum_comm]
  simp only [sum_boole,filter_mem_eq_inter,univ_inter]
  calc
    (∑ K ∈ L, K.card) = ∑ _K ∈ L, r := sum_congr rfl size
    _ = _ := by simp [Nat.mul_comm]

/-- Distinct full cores meet in at most one site, so neighbors can be counted
once at their unique received-site anchor. -/
theorem neighbor_sum (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (cores : ∀ K ∈ L, IsCore D u v K) :
    ∑ K ∈ L, (neighbors L K).card = ∑ i : I, degree L i * (degree L i-1) := by
  classical
  have local_count (K : Finset I) (hk : K ∈ L) :
      (neighbors L K).card = ∑ i ∈ K, (degree L i-1) := by
    let lines (i : I) := (L.erase K).filter fun H => i ∈ H
    have union : K.biUnion lines = neighbors L K := by
      ext H
      simp only [mem_biUnion,lines,mem_filter,mem_erase,neighbors,mem_inter,nonempty_def]
      tauto
    have dis : (↑K : Set I).PairwiseDisjoint lines := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro H hH hH'
      have ih := (mem_filter.mp hH).2
      have jh := (mem_filter.mp hH').2
      have hL := (mem_erase.mp (mem_filter.mp hH).1).2
      have hn := (mem_erase.mp (mem_filter.mp hH).1).1
      apply hn
      apply (core_eq D u v (cores K hk) (cores H hL) ?_).symm
      have ss : {i,j} ⊆ K ∩ H := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hh
        · exact mem_inter.mpr ⟨hi,ih⟩
        · have : x=j := mem_singleton.mp hh
          subst x
          exact mem_inter.mpr ⟨hj,jh⟩
      simpa [ne] using card_le_card ss
    have count (i : I) (hi : i ∈ K) : (lines i).card = degree L i-1 := by
      have eq : lines i = (L.filter fun H => i ∈ H).erase K := by ext H; simp [lines]; tauto
      rw [eq,card_erase_of_mem (mem_filter.mpr ⟨hk,hi⟩)]
      rfl
    rw [← union,card_biUnion dis]
    exact sum_congr rfl count
  simp_rw [sum_congr rfl local_count]
  calc
    (∑ K ∈ L, ∑ i ∈ K, (degree L i-1)) =
        ∑ K ∈ L, ∑ i : I, if i ∈ K then degree L i-1 else 0 := by
      apply sum_congr rfl
      intro K _
      rw [← sum_filter]
      simp
    _ = ∑ i : I, ∑ K ∈ L, if i ∈ K then degree L i-1 else 0 := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl

/-- A single integer tangent eliminates the three-core population in the
32-site defect optimization. -/
theorem three_core_charge (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (hn : Fintype.card I = 32) (cores : ∀ K ∈ L, IsCore D u v K)
    (size : ∀ K ∈ L, K.card = 3) :
    42*L.card ≤ (∑ K ∈ L, (neighbors L K).card)+1792 := by
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ => ordered_pair_cost (degree L i)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,hn,nsmul_eq_mul,
    degree_sum L size,← neighbor_sum D u v L cores] at h
  nlinarith

private theorem four_cost (d : ℕ) : 8*d ≤ d*(d-1)+20 ∧ 10*d ≤ d*(d-1)+30 := by
  by_cases small : d ≤ 5
  · interval_cases d <;> decide
  · have e4 : d*(d-1)+20 = 8*d+(d-4)*(d-5) := by
      have h1 : d-1+1=d := by omega
      have h4 : d-4+4=d := by omega
      have h5 : d-5+5=d := by omega
      nlinarith
    have e5 : d*(d-1)+30 = 10*d+(d-5)*(d-6) := by
      have h1 : d-1+1=d := by omega
      have h5 : d-5+5=d := by omega
      have h6 : d-6+6=d := by omega
      nlinarith
    constructor
    · rw [e4]; omega
    · rw [e5]; omega

/-- Two integer tangents for full four-site cores. -/
theorem four_core_charge (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (hn : Fintype.card I = 32) (cores : ∀ K ∈ L, IsCore D u v K)
    (size : ∀ K ∈ L, K.card = 4) :
    32*L.card ≤ (∑ K ∈ L, (neighbors L K).card)+640 ∧
    40*L.card ≤ (∑ K ∈ L, (neighbors L K).card)+960 := by
  have h4 := sum_le_sum (s := (univ : Finset I)) fun i _ => (four_cost (degree L i)).1
  have h5 := sum_le_sum (s := (univ : Finset I)) fun i _ => (four_cost (degree L i)).2
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,hn,nsmul_eq_mul,
    degree_sum L size,← neighbor_sum D u v L cores] at h4 h5
  constructor <;> nlinarith

#print axioms degree_sum
#print axioms neighbor_sum
#print axioms three_core_charge
#print axioms four_core_charge
end ProximityGap.AffineCoreExclusion
