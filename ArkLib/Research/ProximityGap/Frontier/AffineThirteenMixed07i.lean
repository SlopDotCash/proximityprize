/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineMixedDirections07i

/-! # A mixed three/four-core exclusion on thirteen sites -/
set_option autoImplicit false
namespace ProximityGap.AffineThirteenMixed07i
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilTransfer07h AffineTripleEnvelope07h AffineWeightedTransfer07h
  AffineMixedTransfer07h
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Thirteen sites cannot support both six three-cores and ten four-cores. -/
theorem mixed_cap (D : I ↪ F) (u v : I → F) (S : Finset I)
    (hS : S.card=13) (h3 : (3 : F) ≠ 0) :
    3*(family D u v S 3).card+8*(family D u v S 4).card ≤ 96 := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  let H := S.filter fun i => degree B i=4
  let X := FourteenCoreBound.liftDomain D
  let Y := fun i => FourteenCoreBound.pack (u i) (v i)
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have ib := family_sub D u v S 4
  have cb := family_core D u v S 4
  have full (K : Finset I) (hk : K ∈ B) : FourteenGraphLines.Full X Y S K :=
    FourteenCoreBound.full_of_core D u v S K (cb K hk) (ib K hk)
  have nz3 : (3 : RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using (FourteenCoreBound.constMap F).injective.ne h3
  have b10 := SmallCoreBounds.at_most_ten_cores_of_three_ne_zero D u v S B hS sb ib cb h3
  have cap := SmallGraphLines.high_line_cap X Y S B 3 hS sb full
    (fun P hp m hm => AffineSmallGrids.no_three_triple_classes P hp m hm nz3)
  have ff := SmallGraphLines.full_family X Y S B sb full
  have high := ff.high_pairs_le H (filter_subset _ _)
    (fun i hi => by
      have hh := (mem_filter.mp hi).2
      change degree B i=4 at hh
      change 3*degree B i+1=S.card
      rw [hh,hS]) cap
  have hH : H.card ≤ 5 := by
    by_contra! big
    nlinarith [Nat.sub_add_cancel (show 1 ≤ H.card by omega)]
  have each (i : I) (hi : i ∈ S) : degree A i+2*degree B i ≤
      7+(if degree B i=4 then 1 else 0) := by
    have cc := mixed_site_capacity D u v S i
    change 2*degree A i+3*degree B i ≤ S.card-1 at cc
    rw [hS] at cc
    have up : degree B i ≤ 4 := by omega
    interval_cases j : degree B i <;> norm_num at cc ⊢ <;> omega
  have all := sum_le_sum each
  have sumA : ∑ i ∈ S, degree A i=3*A.card := by
    rw [← degree_sum A sa]
    apply sum_subset (subset_univ _)
    intro i _ hi
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro K hk ik
    exact hi (family_sub D u v S 3 K hk ik)
  have sumB : ∑ i ∈ S, degree B i=4*B.card := by
    exact FourLineHighSites.total_degree S B sb ib
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_boole,Nat.cast_id,sumA,sumB,hS] at all
  change 3*A.card+2*(4*B.card) ≤ 13*7+H.card at all
  dsimp [A,B] at all
  omega

#print axioms mixed_cap
end ProximityGap.AffineThirteenMixed07i
