/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffinePencilTransfer07h
import ArkLib.Research.ProximityGap.Frontier.AffineTripleEnvelope07h

/-! # Corrected triple charges for full affine planes

Each full core releases its collinear-triple budget along its exterior-site
pencil. The total corrected charge is bounded by choose(n,3). This avoids any
assumed geometric price or pair-to-line interpolation dictionary.
-/
set_option autoImplicit false
namespace ProximityGap.AffineWeightedTransfer07h
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffinePencilTransfer07h AffineTripleEnvelope07h
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Global full cores of size at least two, restricted to a plane. -/
theorem local_full (D : I ↪ F) (u v : I → F) (S : Finset I) :
    fullCores D u v S = (fullCores D u v univ).filter (· ⊆ S) := by
  classical
  ext K
  simp only [fullCores,mem_filter,mem_powerset,subset_univ,true_and]
  tauto

/-- The collinear-triple debit works for cores of all sizes simultaneously. -/
theorem all_core_triple_resource (D : I ↪ F) (u v : I → F) (t : ℕ) :
    (∑ S ∈ planes D u v t, (triples D u v S).card)+
      (∑ K ∈ fullCores D u v univ, K.card.choose 3) ≤ (Fintype.card I).choose 3 := by
  classical
  let L := fullCores D u v univ
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp hk).2.1
  have dis := core_subsets_disjoint D u v L hc 3 (by decide) id (fun _ _ => Subset.refl _)
  simp only [id_eq] at dis
  let used := L.biUnion fun K => K.powersetCard 3
  let all := (planes D u v t).biUnion (triples D u v)
  have ud : Disjoint used all := by
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨K,hk,hT⟩ := mem_biUnion.mp ht
    obtain ⟨S,_,hT'⟩ := mem_biUnion.mp ht'
    exact (mem_filter.mp hT').2
      (joint_mono D u v (joint_core D u v (hc K hk)) (mem_powersetCard.mp hT).1)
  have sub : used ∪ all ⊆ univ.powersetCard 3 := by
    intro T ht
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨K,_,hk⟩ := mem_biUnion.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hk).2⟩
    · obtain ⟨S,_,hs⟩ := mem_biUnion.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩
  have hh := card_le_card sub
  rw [card_union_of_disjoint ud,card_biUnion dis,
    card_biUnion (plane_triples_disjoint D u v t),card_powersetCard,card_univ] at hh
  simp only [card_powersetCard,L] at hh
  omega

/-- The fraction of a full core's collinear-triple budget spent on one plane. -/
def coreCharge (n : ℕ) (S K : Finset I) : ℚ :=
  (K.card.choose 3 : ℚ) * (S.card-K.card : ℕ) / (n-K.card : ℕ)

/-- Corrected triple charge, including all full cores, not just size three and four. -/
noncomputable def charge (D : I ↪ F) (u v : I → F) (S : Finset I) : ℚ :=
  (triples D u v S).card + ∑ K ∈ fullCores D u v S, coreCharge (Fintype.card I) S K

omit [Fintype I] [DecidableEq I] in
theorem coreCharge_nonneg (n : ℕ) (S K : Finset I) : 0 ≤ coreCharge n S K := by
  unfold coreCharge
  positivity

/-- One core's release is at most its full collinear-triple debit. -/
theorem core_charge_capacity (D : I ↪ F) (u v : I → F) (t : ℕ)
    (K : Finset I) (hk : IsCore D u v K) (ck : 2 ≤ K.card) :
    (∑ S ∈ (planes D u v t).filter (K ⊆ ·), coreCharge (Fintype.card I) S K) ≤
      (K.card.choose 3 : ℚ) := by
  classical
  have cap := pencil_capacity D u v hk ck t
  have hq : (∑ S ∈ (planes D u v t).filter (K ⊆ ·), ((S.card-K.card : ℕ) : ℚ)) ≤
      (Fintype.card I-K.card : ℕ) := by exact_mod_cast cap
  simp only [coreCharge,← sum_div,← mul_sum]
  by_cases zero : Fintype.card I-K.card=0
  · simp only [zero,Nat.cast_zero,div_zero]
    positivity
  · have pos : (0 : ℚ) < (Fintype.card I-K.card : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    apply (div_le_iff₀ pos).mpr
    exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- Universal geometric budget for the corrected charges. -/
theorem total_charge (D : I ↪ F) (u v : I → F) (t : ℕ) :
    (∑ S ∈ planes D u v t, charge D u v S) ≤ ((Fintype.card I).choose 3 : ℚ) := by
  classical
  let L := fullCores D u v univ
  have each (K : Finset I) (hk : K ∈ L) :=
    core_charge_capacity D u v t K (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2
  have cap := sum_le_sum each
  have swap : (∑ K ∈ L, ∑ S ∈ (planes D u v t).filter (K ⊆ ·),
      coreCharge (Fintype.card I) S K) =
      ∑ S ∈ planes D u v t, ∑ K ∈ fullCores D u v S, coreCharge (Fintype.card I) S K := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [local_full]
    simp only [sum_filter,L]
  rw [swap] at cap
  have debit := all_core_triple_resource D u v t
  have dq : (∑ S ∈ planes D u v t, ((triples D u v S).card : ℚ))+
      (∑ K ∈ L, (K.card.choose 3 : ℚ)) ≤ ((Fintype.card I).choose 3 : ℚ) := by
    exact_mod_cast debit
  simp only [charge,sum_add_distrib]
  linarith

/-- Retain any selected core sizes in the lower bound; all omitted contributions are positive. -/
theorem four_charge_lower (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (S : Finset I) :
    (triples D u v S).card + ((localCores (cores D u v 4) S).card : ℚ)*(S.card-4 : ℕ)/7 ≤
      charge D u v S := by
  classical
  let L := localCores (cores D u v 4) S
  have sub : L ⊆ fullCores D u v S := by
    intro K hk
    have cc := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp hk).2,
      (mem_filter.mp (mem_filter.mp hk).1).2,by omega⟩
  have low := sum_le_sum_of_subset_of_nonneg sub
    (fun K _ _ => coreCharge_nonneg (Fintype.card I) S K)
  have each (K : Finset I) (hk : K ∈ L) : coreCharge (Fintype.card I) S K=(S.card-4 : ℕ)/7 := by
    have cc := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
    simp only [coreCharge,cc,hn]
    norm_num [Nat.choose]
    ring
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at low
  unfold charge
  dsimp [L] at low
  linarith

/-- Every full core inside a nonjoint plane is strictly smaller than the plane. -/
theorem proper_core (D : I ↪ F) (u v : I → F) (S K : Finset I)
    (hs : IsPlane D u v S) (hk : IsCore D u v K) (sub : K ⊆ S) : K.card < S.card := by
  have le := card_le_card sub
  by_contra! ge
  have eq : K=S := eq_of_subset_of_card_le sub ge
  obtain ⟨_,_,_,_,_,_,bad⟩ := hs
  exact bad (eq ▸ joint_core D u v hk)

/-- Dense four-cores exclude every larger full core in the plane. -/
theorem dense_small (D : I ↪ F) (u v : I → F) (S : Finset I)
    (dense : (S.card-5).choose 2 < 3*(localCores (cores D u v 4) S).card)
    (H : Finset I) (hH : IsCore D u v H) (hHS : H ⊆ S) : H.card ≤ 4 := by
  classical
  by_contra! big
  let L := localCores (cores D u v 4) S
  have hc : ∀ K ∈ L, IsCore D u v K := fun K hk => (mem_filter.mp (mem_filter.mp hk).1).2
  have sz : ∀ K ∈ L, K.card=4 := fun K hk =>
    (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  have cap := outside_pair_capacity D u v S H hH hHS L hc sz
    (fun K hk => (mem_filter.mp hk).2)
    (fun K hk eq => by have hh := sz K hk; rw [eq] at hh; omega)
  dsimp [L] at cap
  have le := Nat.choose_le_choose 2 (show S.card-H.card ≤ S.card-5 by omega)
  omega

/-- Exact weighted lower envelope when no full core is larger than four. -/
theorem small_charge_identity (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (S : Finset I) (hs : IsPlane D u v S)
    (small : ∀ K, IsCore D u v K → K ⊆ S → K.card ≤ 4) :
    charge D u v S = (triples D u v S).card+
      ((S.card.choose 3 : ℚ)-(triples D u v S).card-
        4*(localCores (cores D u v 4) S).card)*(S.card-3 : ℕ)/29+
      ((localCores (cores D u v 4) S).card : ℚ)*(S.card-4 : ℕ)/7 := by
  classical
  let L := fullCores D u v S
  have point (K : Finset I) (hk : K ∈ L) :
      coreCharge (Fintype.card I) S K =
        ((K.card.choose 3 : ℚ)-4*(if K.card=4 then 1 else 0))*(S.card-3 : ℕ)/29+
        (if K.card=4 then 1 else 0)*(S.card-4 : ℕ)/7 := by
    have hi := small K (mem_filter.mp hk).2.1 (mem_powerset.mp (mem_filter.mp hk).1)
    have lo := (mem_filter.mp hk).2.2
    interval_cases cc : K.card <;> simp only [coreCharge,cc,hn] <;> norm_num [Nat.choose]
    ring
  have hh := sum_congr rfl point
  simp only [sum_add_distrib,← sum_div,← sum_mul,sum_sub_distrib,← mul_sum,sum_boole] at hh
  have eq : L.filter (fun K => K.card=4) = localCores (cores D u v 4) S := by
    ext K
    simp only [L,fullCores,localCores,cores,mem_filter,mem_powerset,mem_powersetCard,
      subset_univ,true_and]
    constructor
    · rintro ⟨⟨sub,hc,_⟩,sz⟩
      exact ⟨⟨sz,hc⟩,sub⟩
    · rintro ⟨⟨sz,hc⟩,sub⟩
      exact ⟨⟨sub,hc,by omega⟩,sz⟩
  rw [eq] at hh
  have partition := joint_triple_partition D u v S hs
  have jq : (∑ K ∈ L, (K.card.choose 3 : ℚ))+(triples D u v S).card=(S.card.choose 3 : ℚ) := by
    exact_mod_cast partition
  unfold charge
  change (triples D u v S).card+∑ K ∈ L, coreCharge (Fintype.card I) S K = _
  rw [hh]
  rw [show (∑ K ∈ L, (K.card.choose 3 : ℚ)) = (S.card.choose 3 : ℚ)-(triples D u v S).card by linarith]

  ring

#print axioms small_charge_identity

#print axioms all_core_triple_resource
#print axioms total_charge
#print axioms four_charge_lower
end ProximityGap.AffineWeightedTransfer07h
