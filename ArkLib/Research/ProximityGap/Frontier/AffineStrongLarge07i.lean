/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineMixedDirections07i
import ArkLib.Research.ProximityGap.Frontier.AffineStrongCertificate07i

/-! # Large planes paid directly by local point capacity -/
set_option autoImplicit false
namespace ProximityGap.AffineStrongLarge07i
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilTransfer07h AffineTripleEnvelope07h AffineWeightedTransfer07h
  AffineMixedTransfer07h AffineMixedGeometry07i
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Large planes require only the verified point capacity and mixed triple flags. -/
theorem plane_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32)
    (S : Finset I) (hs : IsPlane D u v S) (big : 20 ≤ S.card) :
    (10000000 : ℚ)+11553970*excess (family D u v S 4)+
      2477845*(edges (family D u v S 4)).card+
      1783600*(crossEdges (family D u v S 3) (family D u v S 4)).card+
      295805*(edges (family D u v S 3)).card ≤
    1000000*charge D u v S+613430*(family D u v S 3).card*(S.card-3 : ℕ)+
      3857150*(family D u v S 4).card*(S.card-4 : ℕ) := by
  classical
  let A := family D u v S 3
  let B := family D u v S 4
  have ca := family_core D u v S 3
  have cb := family_core D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have hi : S.card ≤ 32 := by simpa only [card_univ,hn] using card_le_card (subset_univ S)
  have hh := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    AffineStrongCertificate07i.large_point S.card (degree A i) (degree B i) big hi
      (mixed_site_capacity D u v S i))
  have eA : ∑ i : I, degree A i*(degree A i-1)=(edges A).card := by
    rw [edges_card,neighbor_sum D u v A ca]
  have eB : ∑ i : I, degree B i*(degree B i-1)=(edges B).card := by
    rw [edges_card,neighbor_sum D u v B cb]
  have cross := cross_anchor_sum D u v A B ca cb (sizes_disjoint A B 3 4 (by decide) sa sb)
  simp only [mul_assoc,sum_add_distrib,← mul_sum,
    degree_sum A sa,degree_sum B sb,eA,eB,← cross] at hh
  change 1218*(11553970*excess B+2477845*(edges B).card+
    1783600*(crossEdges A B).card+295805*(edges A).card) ≤
    628452580*((S.card-3)*(3*A.card))+1766102175*((S.card-4)*(4*B.card)) at hh
  have hq : (1218 : ℚ)*(11553970*excess B+2477845*(edges B).card+
    1783600*(crossEdges A B).card+295805*(edges A).card) ≤
    628452580*((S.card-3 : ℕ)*(3*A.card))+1766102175*((S.card-4 : ℕ)*(4*B.card)) := by
    exact_mod_cast hh
  have lower := mixed_charge_lower D u v hn S
  have flags := mixed_flags D u v S
  have fq : ((S.card-3 : ℕ) : ℚ)*A.card+2*(S.card-4 : ℕ)*B.card ≤
      (triples D u v S).card := by exact_mod_cast flags
  have density := plane_density D u v hs (card_pos.mp (by omega))
  have step := Nat.choose_le_choose 2 (show 19 ≤ S.card-1 by omega)
  have base : (100 : ℚ) ≤ (triples D u v S).card := by
    have h : 100 ≤ (triples D u v S).card := by norm_num [Nat.choose] at step; omega
    exact_mod_cast h
  dsimp [A,B] at hq fq
  linarith

#print axioms plane_price
end ProximityGap.AffineStrongLarge07i
