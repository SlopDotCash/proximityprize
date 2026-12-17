/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineMixedTransfer07h
import ArkLib.Research.ProximityGap.Frontier.FourteenGraphLines
import ArkLib.Research.ProximityGap.Frontier.SmallGraphLines

/-! # Actual-row transfer into the mixed-core envelope -/
set_option autoImplicit false
namespace ProximityGap.AffineMixedGeometry07i
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilTransfer07h AffineTripleEnvelope07h AffineWeightedTransfer07h
  AffineMixedTransfer07h
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Coverage retains the support of the global four-core family exactly. -/
theorem sharp_excess_cover (D : I ↪ F) (u v : I → F)
    (L : Finset (Finset I)) (hc : ∀ K ∈ L, IsCore D u v K)
    (sz : ∀ K ∈ L, K.card=4) :
    excess L ≤ ∑ S ∈ planes D u v 5, excess (localCores L S) := by
  classical
  have each (i : I) : degree L i-1 ≤
      ∑ S ∈ planes D u v 5, (degree (localCores L S) i-1) := by
    have hh : degree L i ≤ 1+∑ S ∈ planes D u v 5,
        (degree (localCores L S) i-1) := by
      apply AffineFourCoreRank.pencil_cover (L.filter fun K => i ∈ K)
        (planes D u v 5) (fun S => (localCores L S).filter fun K => i ∈ K)
      intro K hk H hh ne
      have ck := hc K (mem_filter.mp hk).1
      have ch := hc H (mem_filter.mp hh).1
      have meet : (K ∩ H).Nonempty := ⟨i,mem_inter.mpr ⟨(mem_filter.mp hk).2,(mem_filter.mp hh).2⟩⟩
      obtain ⟨S,hs,sub⟩ := core_pair_plane D u v ck ch
        (by rw [sz K (mem_filter.mp hk).1]; decide)
        (by rw [sz H (mem_filter.mp hh).1]; decide) ne.symm meet
      have big : 5 ≤ S.card := by
        have ci : (K ∩ H).card=1 := by
          rw [intersection_singleton D u v ck ch ne.symm meet.choose_spec]
          simp
        have cu := card_union_add_card_inter K H
        rw [sz K (mem_filter.mp hk).1,sz H (mem_filter.mp hh).1,ci] at cu
        have le := card_le_card sub
        omega
      refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,big⟩,?_,?_⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hk).1,subset_union_left.trans sub⟩,
          (mem_filter.mp hk).2⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hh).1,subset_union_right.trans sub⟩,
          (mem_filter.mp hh).2⟩
    omega
  have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => each i)
  rw [sum_comm] at h
  exact h

/-- The two small-size premises of the mixed certificate are geometric facts. -/
theorem small_planes (D : I ↪ F) (u v : I → F) (h3 : (3 : F) ≠ 0)
    (S : Finset I) (hs : IsPlane D u v S) :
    (S.card=5 → (family D u v S 3).card+2*(family D u v S 4).card ≤ 2) ∧
    (S.card=12 → (family D u v S 4).card=9 → (family D u v S 3).card=0) := by
  classical
  constructor
  · intro s5
    have joint := small_joint_identity D u v S hs (fun K hk sub => by
      have := proper_core D u v S K hs hk sub; omega)
    have base := five_base D u v hs (by omega)
    simp only [exceptional,s5,ite_true] at base
    rw [s5] at joint
    norm_num [Nat.choose] at joint
    change 8 ≤ (triples D u v S).card+2*(family D u v S 4).card at base
    omega
  · intro s12 b9
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro K hk
    exact SmallCoreBounds.twelve_no_three_core D u v S (family D u v S 4)
      s12 b9 (family_size D u v S 4) (family_sub D u v S 4)
      (family_core D u v S 4) h3 K (family_size D u v S 3 K hk)
      (family_sub D u v S 3 K hk) (family_core D u v S 3 K hk)

/-- Density, mixed flags, and the exact joint debit at the dense branch. -/
theorem triple_envelope (D : I ↪ F) (u v : I → F) (S : Finset I)
    (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    (S.card-1).choose 2 ≤ (triples D u v S).card ∧
    (S.card-3)*(family D u v S 3).card+2*(S.card-4)*(family D u v S 4).card ≤
      (triples D u v S).card ∧
    (triples D u v S).card+(family D u v S 3).card+4*(family D u v S 4).card ≤ S.card.choose 3 ∧
    (S.card=5 ∨ (S.card-5).choose 2 < (family D u v S 3).card+3*(family D u v S 4).card →
      (triples D u v S).card+(family D u v S 3).card+4*(family D u v S 4).card=S.card.choose 3) := by
  refine ⟨plane_density D u v hs (card_pos.mp (by omega)),mixed_flags D u v S,
    (mixed_resources D u v S hs).2,?_⟩
  intro dense
  apply small_joint_identity D u v S hs
  rcases dense with s5 | dense
  · intro K hk sub
    have := proper_core D u v S K hs hk sub
    omega
  · exact mixed_dense_small D u v S dense

#print axioms sharp_excess_cover
#print axioms small_planes
#print axioms triple_envelope
end ProximityGap.AffineMixedGeometry07i
