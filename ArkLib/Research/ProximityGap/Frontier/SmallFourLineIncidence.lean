/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FourLineHighSites

/-! # Small four-line incidence counts

Finite linear incidence structures with thirteen or sixteen sites. The only
geometric input is that a four-line contains at most two saturated sites.
-/
set_option autoImplicit false

namespace ProximityGap.SmallFourLineIncidence
open Finset FourLineHighSites
variable {I : Type*} [DecidableEq I]

/-- A family of four-element blocks with at most one block through two sites. -/
structure FourFamily (P : Finset I) (L : Finset (Finset I)) : Prop where
  size : ∀ K ∈ L, K.card = 4
  subset : ∀ K ∈ L, K ⊆ P
  unique : ∀ K ∈ L, ∀ J ∈ L, ∀ p ∈ K, ∀ q ∈ K,
    p ∈ J → q ∈ J → p ≠ q → K = J

variable {P : Finset I} {L : Finset (Finset I)}

/-- The other sites reached by the selected four-lines through p. -/
def neighbors (L : Finset (Finset I)) (p : I) : Finset I :=
  (L.filter fun K => p ∈ K).biUnion fun K => K.erase p

theorem FourFamily.neighbors_card (h : FourFamily P L) (p : I) :
    (neighbors L p).card = 3 * degree L p := by
  have dis : (↑(L.filter fun K => p ∈ K) : Set (Finset I)).PairwiseDisjoint
      (fun K => K.erase p) := by
    intro K hk J hj hne
    apply disjoint_left.mpr
    intro q hq hq'
    exact hne (h.unique K (mem_filter.mp hk).1 J (mem_filter.mp hj).1
      p (mem_filter.mp hk).2 q (mem_erase.mp hq).2
      (mem_filter.mp hj).2 (mem_erase.mp hq').2 (mem_erase.mp hq).1.symm)
  dsimp [neighbors]
  rw [card_biUnion dis]
  have each (K : Finset I) (hk : K ∈ L.filter fun K => p ∈ K) : (K.erase p).card = 3 := by
    rw [card_erase_of_mem (mem_filter.mp hk).2,h.size K (mem_filter.mp hk).1]
  rw [sum_congr rfl each]
  simp [degree,Nat.mul_comm]

theorem FourFamily.neighbors_subset (h : FourFamily P L) (p : I) :
    neighbors L p ⊆ P.erase p := by
  intro q hq
  obtain ⟨K,hk,hq⟩ := mem_biUnion.mp hq
  exact mem_erase.mpr ⟨(mem_erase.mp hq).1,
    h.subset K (mem_filter.mp hk).1 (mem_erase.mp hq).2⟩

theorem FourFamily.degree_capacity (h : FourFamily P L) (p : I) (hp : p ∈ P) :
    3*degree L p ≤ P.card-1 := by
  have hc := card_le_card (h.neighbors_subset p)
  rwa [h.neighbors_card,card_erase_of_mem hp] at hc

/-- A saturated site is joined to every other site. -/
theorem FourFamily.saturated_join (h : FourFamily P L) (p q : I) (hp : p ∈ P)
    (hq : q ∈ P) (hpq : p ≠ q) (hsat : 3*degree L p + 1 = P.card) :
    ∃ K ∈ L, p ∈ K ∧ q ∈ K := by
  have he : neighbors L p = P.erase p := eq_of_subset_of_card_le
    (h.neighbors_subset p) (by rw [h.neighbors_card,card_erase_of_mem hp]; omega)
  have hq' : q ∈ neighbors L p := by rw [he]; exact mem_erase.mpr ⟨hpq.symm,hq⟩
  obtain ⟨K,hk,hqk⟩ := mem_biUnion.mp hq'
  exact ⟨K,(mem_filter.mp hk).1,(mem_filter.mp hk).2,(mem_erase.mp hqk).2⟩

/-- Counting flags restricted to an arbitrary subset of sites. -/
theorem FourFamily.restricted_flags (h : FourFamily P L) (H : Finset I) :
    ∑ K ∈ L, (K ∩ H).card = ∑ p ∈ H, degree L p := by
  calc
    _ = ∑ K ∈ L, ∑ p ∈ H, if p ∈ K then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro K hk
      simp [filter_mem_eq_inter,inter_comm]
    _ = ∑ p ∈ H, ∑ K ∈ L, if p ∈ K then (1 : ℕ) else 0 := sum_comm
    _ = _ := by simp [degree]

/-- Ordered pairs of saturated sites are covered by pairs in selected lines. -/
theorem FourFamily.high_pair_bound (h : FourFamily P L) (H : Finset I)
    (hsub : H ⊆ P) (hsat : ∀ p ∈ H, 3*degree L p+1=P.card) :
    H.card*(H.card-1) ≤ ∑ K ∈ L, (K ∩ H).card*((K ∩ H).card-1) := by
  have hc : H.offDiag ⊆ L.biUnion (fun K => (K ∩ H).offDiag) := by
    intro z hz
    obtain ⟨hp,hq,hpq⟩ := mem_offDiag.mp hz
    obtain ⟨K,hk,hpK,hqK⟩ := h.saturated_join z.1 z.2 (hsub hp) (hsub hq) hpq (hsat z.1 hp)
    exact mem_biUnion.mpr ⟨K,hk,mem_offDiag.mpr ⟨mem_inter.mpr ⟨hpK,hp⟩,
      mem_inter.mpr ⟨hqK,hq⟩,hpq⟩⟩
  have cap := (card_le_card hc).trans card_biUnion_le
  simpa only [offDiag_card,Nat.mul_sub_left_distrib,mul_one] using cap

/-- If no line contains three high sites, their ordered-pair count is at most twice b. -/
theorem FourFamily.high_pairs_le (h : FourFamily P L) (H : Finset I)
    (hsub : H ⊆ P) (hsat : ∀ p ∈ H, 3*degree L p+1=P.card)
    (hcap : ∀ K ∈ L, (K ∩ H).card ≤ 2) : H.card*(H.card-1) ≤ 2*L.card := by
  calc
    _ ≤ ∑ K ∈ L, (K ∩ H).card*((K ∩ H).card-1) := h.high_pair_bound H hsub hsat
    _ ≤ ∑ _K ∈ L, 2 := by
      apply sum_le_sum
      intro K hk
      have hc := hcap K hk
      interval_cases n : (K ∩ H).card <;> simp_all
    _ = _ := by simp [Nat.mul_comm]

/-- A line disjoint from many saturated sites forces too many lines at any of its sites. -/
theorem FourFamily.empty_line_bound (h : FourFamily P L) (H K : Finset I)
    (hH : H ⊆ P) (hsat : ∀ p ∈ H, 3*degree L p+1=P.card)
    (hcap : ∀ J ∈ L, (J ∩ H).card ≤ 2) (hk : K ∈ L) (hempty : K ∩ H = ∅)
    (p : I) (hp : p ∈ K) : H.card ≤ 2*(degree L p-1) := by
  let M := (L.filter fun J => p ∈ J).erase K
  have hM : M.card = degree L p-1 := by
    dsimp [M,degree]
    rw [card_erase_of_mem (mem_filter.mpr ⟨hk,hp⟩)]
  have hc : H ⊆ M.biUnion fun J => J ∩ H := by
    intro q hq
    have hqp : q ≠ p := by
      intro he
      have hpH : p ∈ H := he ▸ hq
      have : p ∈ K ∩ H := mem_inter.mpr ⟨hp,hpH⟩
      simpa [hempty] using this
    obtain ⟨J,hj,hqj,hpj⟩ := h.saturated_join q p (hH hq) (h.subset K hk hp) hqp (hsat q hq)
    have hne : J ≠ K := by
      intro he
      have : q ∈ K ∩ H := mem_inter.mpr ⟨he ▸ hqj,hq⟩
      simpa [hempty] using this
    exact mem_biUnion.mpr ⟨J,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hj,hpj⟩⟩,
      mem_inter.mpr ⟨hqj,hq⟩⟩
  calc
    H.card ≤ (M.biUnion fun J => J ∩ H).card := card_le_card hc
    _ ≤ ∑ J ∈ M, (J ∩ H).card := card_biUnion_le
    _ ≤ ∑ _J ∈ M, 2 := sum_le_sum fun J hj => hcap J (mem_filter.mp (mem_erase.mp hj).2).1
    _ = 2*(degree L p-1) := by simp [hM,Nat.mul_comm]

/-- On thirteen sites, no-three-high-lines implies at most ten four-lines. -/
theorem thirteen_bound (h : FourFamily P L) (hP : P.card = 13)
    (hcap : ∀ K ∈ L, (K ∩ P.filter (fun p => degree L p = 4)).card ≤ 2) :
    L.card ≤ 10 := by
  let H := P.filter fun p => degree L p = 4
  have hsub : H ⊆ P := filter_subset _ _
  have hd (p : I) (hp : p ∈ P) : degree L p ≤ 4 := by
    have := h.degree_capacity p hp
    omega
  have hs (p : I) (hp : p ∈ H) : degree L p = 4 := (mem_filter.mp hp).2
  have hsat : ∀ p ∈ H, 3*degree L p+1=P.card := by intro p hp; rw [hs p hp,hP]
  have hf := total_degree P L h.size h.subset
  have hb : L.card ≤ 13 := by
    have hh := sum_le_sum hd
    simp only [sum_const,nsmul_eq_mul,hP,hf] at hh
    omega
  have hh : 4*L.card ≤ 39+H.card := by
    have hh : ∑ p ∈ P, degree L p ≤ ∑ p ∈ P, (3 + if degree L p = 4 then 1 else 0) := by
      apply sum_le_sum
      intro p hp
      have := hd p hp
      split_ifs <;> omega
    simpa [sum_add_distrib,hf,hP,sum_boole,H] using hh
  have hpairs := h.high_pairs_le H hsub hsat hcap
  by_contra! hbad
  have hb11 : L.card = 11 := by
    have ht : 5 ≤ H.card := by omega
    have hpred : H.card-1+1=H.card := by omega
    nlinarith
  have hH : H.card = 5 := by
    have ht : 5 ≤ H.card := by omega
    have hpred : H.card-1+1=H.card := by omega
    nlinarith
  have hnonempty (K : Finset I) (hk : K ∈ L) : 1 ≤ (K ∩ H).card := by
    by_contra! he
    have heq : K ∩ H = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < K.card by rw [h.size K hk]; decide)
    have hnp : degree L p ≠ 4 := by
      intro hd4
      have : p ∈ K ∩ H := mem_inter.mpr ⟨hp,mem_filter.mpr ⟨h.subset K hk hp,hd4⟩⟩
      simpa [heq] using this
    have hdp := hd p (h.subset K hk hp)
    have he := h.empty_line_bound H K hsub hsat hcap hk heq p hp
    omega
  have hflags : ∑ K ∈ L, (K ∩ H).card = 20 := by
    rw [h.restricted_flags H,sum_congr rfl hs]
    simp [hH]
  have hsum : (∑ K ∈ L, (K ∩ H).card*((K ∩ H).card-1)) + 2*L.card ≤
      2*∑ K ∈ L, (K ∩ H).card := by
    have he := sum_le_sum (s := L) (fun K hk => show
      (K ∩ H).card*((K ∩ H).card-1)+2 ≤ 2*(K ∩ H).card from by
        have hn := hnonempty K hk
        have hc := hcap K hk
        change (K ∩ H).card ≤ 2 at hc
        interval_cases n : (K ∩ H).card <;> simp_all)
    simpa [sum_add_distrib,mul_sum,Nat.mul_comm] using he
  have he := h.high_pair_bound H hsub hsat
  rw [hH] at he
  omega

/-- On sixteen sites the analogous hypothesis bounds the high-site population by six. -/
theorem sixteen_high_bound (h : FourFamily P L) (hP : P.card = 16)
    (hcap : ∀ K ∈ L, (K ∩ P.filter (fun p => degree L p = 5)).card ≤ 2) :
    (P.filter fun p => degree L p = 5).card ≤ 6 := by
  let H := P.filter fun p => degree L p = 5
  have hd (p : I) (hp : p ∈ P) : degree L p ≤ 5 := by
    have := h.degree_capacity p hp
    omega
  have hf := total_degree P L h.size h.subset
  have hb : L.card ≤ 20 := by
    have hh := sum_le_sum hd
    simp only [sum_const,nsmul_eq_mul,hP,hf] at hh
    omega
  have hs : ∀ p ∈ H, 3*degree L p+1=P.card := by
    intro p hp
    rw [(mem_filter.mp hp).2,hP]
  have hp := h.high_pairs_le H (filter_subset _ _) hs hcap
  change H.card ≤ 6
  by_contra! hn
  have he : H.card-1+1=H.card := by omega
  nlinarith

/-- At most seventeen four-lines on sixteen sites under the geometric exclusion. -/
theorem sixteen_bound (h : FourFamily P L) (hP : P.card = 16)
    (hcap : ∀ K ∈ L, (K ∩ P.filter (fun p => degree L p = 5)).card ≤ 2) :
    L.card ≤ 17 := by
  have hH := sixteen_high_bound h hP hcap
  have hf := total_degree P L h.size h.subset
  have hh : ∑ p ∈ P, degree L p ≤ ∑ p ∈ P, (4 + if degree L p = 5 then 1 else 0) := by
    apply sum_le_sum
    intro p hp
    have := h.degree_capacity p hp
    rw [hP] at this
    split_ifs <;> omega
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,hP,hf,Nat.cast_id] at hh
  omega

/-- Nine four-lines on twelve sites saturate the degree-three upper bound. -/
theorem twelve_regular (h : FourFamily P L) (hP : P.card=12) (hL : L.card=9) :
    ∀ p ∈ P, degree L p=3 := by
  have hd (p : I) (hp : p ∈ P) : degree L p ≤ 3 := by
    have := h.degree_capacity p hp
    omega
  apply (sum_eq_sum_iff_of_le hd).mp
  rw [total_degree P L h.size h.subset,hL]
  simp [hP]

/-- Ordered pairs of distinct lines meeting at a selected site. -/
def intersectingPairs (L : Finset (Finset I)) : Finset (Finset I × Finset I) :=
  L.offDiag.filter fun z => (z.1 ∩ z.2).Nonempty

/-- Uniqueness of the line through two sites makes intersection flags disjoint. -/
theorem FourFamily.intersection_count (h : FourFamily P L) :
    (intersectingPairs L).card = ∑ p ∈ P, degree L p*(degree L p-1) := by
  let A (p : I) := (L.filter fun K => p ∈ K).offDiag
  have dis : (↑P : Set I).PairwiseDisjoint A := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hK,hJ,hne⟩ := mem_offDiag.mp hz
    obtain ⟨hK',hJ',_⟩ := mem_offDiag.mp hz'
    exact hne (h.unique z.1 (mem_filter.mp hK).1 z.2 (mem_filter.mp hJ).1
      p (mem_filter.mp hK).2 q (mem_filter.mp hK').2
      (mem_filter.mp hJ).2 (mem_filter.mp hJ').2 hpq)
  have he : intersectingPairs L = P.biUnion A := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hw⟩ := mem_filter.mp hz
      obtain ⟨hK,hJ,hne⟩ := mem_offDiag.mp hz
      obtain ⟨p,hp⟩ := hw
      obtain ⟨hpK,hpJ⟩ := mem_inter.mp hp
      exact mem_biUnion.mpr ⟨p,h.subset z.1 hK hpK,
        mem_offDiag.mpr ⟨mem_filter.mpr ⟨hK,hpK⟩,mem_filter.mpr ⟨hJ,hpJ⟩,hne⟩⟩
    · intro hz
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
      obtain ⟨hK,hJ,hne⟩ := mem_offDiag.mp hz
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_filter.mp hK).1,(mem_filter.mp hJ).1,hne⟩,
        ⟨p,mem_inter.mpr ⟨(mem_filter.mp hK).2,(mem_filter.mp hJ).2⟩⟩⟩
  rw [he,card_biUnion dis]
  apply sum_congr rfl
  intro p hp
  simp only [A,offDiag_card,degree,Nat.mul_sub_left_distrib,mul_one]

/-- The sixteen-site price bound on intersecting pairs, including its
explicit dependence on the size of the union of four-lines. -/
theorem sixteen_intersections (h : FourFamily P L) (hP : P.card = 16)
    (hcover : ∀ p ∈ P, 1 ≤ degree L p)
    (hcap : ∀ K ∈ L, (K ∩ P.filter (fun p => degree L p = 5)).card ≤ 2) :
    (intersectingPairs L).card / 2 ≤ 2*(4*L.card-P.card)+12 := by
  have hH := sixteen_high_bound h hP hcap
  have hf := total_degree P L h.size h.subset
  have hh : (∑ p ∈ P, degree L p*(degree L p-1)) + 4*P.card ≤
      4*(4*L.card)+4*(P.filter fun p => degree L p=5).card := by
    have he := sum_le_sum (s := P) (fun p hp => show
      degree L p*(degree L p-1)+4 ≤ 4*degree L p +
        4*(if degree L p=5 then 1 else 0) from by
      have hd := h.degree_capacity p hp
      have hl := hcover p hp
      rw [hP] at hd
      have hu : degree L p ≤ 5 := by omega
      interval_cases n : degree L p <;> norm_num at * )
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_boole,hf,Nat.cast_id] at he
    simpa only [Nat.mul_comm] using he
  rw [← h.intersection_count] at hh
  omega

end ProximityGap.SmallFourLineIncidence
