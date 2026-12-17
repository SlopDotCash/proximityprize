/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineStrongLarge07i
import ArkLib.Research.ProximityGap.Frontier.AffineFourteenPairs07i
import ArkLib.Research.ProximityGap.Frontier.AffineThirteenMixed07i
import ArkLib.Research.ProximityGap.Frontier.AffineStrongCertificate07i

/-! # End-to-end mixed accounting for 635 five-rich full planes -/
set_option autoImplicit false
set_option maxRecDepth 20000
namespace ProximityGap.AffineStrongBound07i
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
  AffinePencilTransfer07h AffineTripleEnvelope07h AffineWeightedTransfer07h
  AffineMixedTransfer07h AffineMixedGeometry07i
open scoped NNReal
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- The mixed price applies to every actual full plane, including vertical planes. -/
theorem plane_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32)
    (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (S : Finset I) (hs : IsPlane D u v S) (big : 5 ≤ S.card) :
    (10000000 : ℚ)+11553970*excess (family D u v S 4)+
      2477845*(edges (family D u v S 4)).card+
      1783600*(crossEdges (family D u v S 3) (family D u v S 4)).card+
      295805*(edges (family D u v S 3)).card ≤
    1000000*charge D u v S+613430*(family D u v S 3).card*(S.card-3 : ℕ)+
      3857150*(family D u v S 4).card*(S.card-4 : ℕ) := by
  classical
  by_cases large : 20 ≤ S.card
  · exact AffineStrongLarge07i.plane_price D u v hn S hs large
  let A := family D u v S 3
  let B := family D u v S 4
  let W := B.biUnion id
  have ca := family_core D u v S 3
  have cb := family_core D u v S 4
  have sa := family_size D u v S 3
  have sb := family_size D u v S 4
  have ia := family_sub D u v S 3
  have ib := family_sub D u v S 4
  have covered : ∀ K ∈ B, K ⊆ W := fun K hk i hi => mem_biUnion.mpr ⟨K,hk,hi⟩
  have ws : W ⊆ S := by
    intro i hi
    obtain ⟨K,hk,hi⟩ := mem_biUnion.mp hi
    exact ib K hk hi
  have pA := population_bounds D u v S A 3 (by decide) ca sa ia
  have pB := population_bounds D u v W B 4 (by decide) cb sb covered
  have upper : S.card ≤ 32 := by simpa only [card_univ,hn] using card_le_card (subset_univ S)
  have t1 := union_tangent D u v B 1 4 cb sb
  have t2 := union_tangent D u v B 2 4 cb sb
  norm_num at t1 t2
  have identity := excess_identity B 4 sb
  have xy := cross_caps D u v S
  have res := mixed_resources D u v S hs
  have small := small_planes D u v h3 S hs
  have env := triple_envelope D u v S hs big
  have c13 : W.card=13 → B.card ≤ 10 := fun hW =>
    SmallCoreBounds.at_most_ten_cores_of_three_ne_zero D u v W B hW sb covered cb h3
  have c14 : W.card=14 → B.card ≤ 12 := fun hW =>
    FourteenCoreBound.at_most_twelve_cores D u v W B hW sb covered cb h2 h3
  have cov (i : I) (hi : i ∈ W) : 1 ≤ degree B i := by
    obtain ⟨K,hk,hi⟩ := mem_biUnion.mp hi
    exact card_pos.mpr ⟨K,mem_filter.mpr ⟨hk,hi⟩⟩
  have c16 := fun hw => AffineMixedDirections07i.sixteen_resources p hp D u v W B cb sb covered cov hw
  have e44 : (edges B).card ≤ AffineStrongCertificate07i.n44 W.card B.card := by
    unfold AffineStrongCertificate07i.n44
    apply le_min (le_min pB.2.2 pB.2.1)
    split_ifs with hw hw14
    · exact (c16 hw).2
    · have hh := AffineFourteenPairs07i.core_pairs D u v W B hw14 sb covered cb cov h2 h3
      have even : 2 ∣ (edges B).card := by
        rw [edges_card,neighbor_sum D u v B cb]
        exact dvd_sum (fun i _ => (Nat.even_mul_pred_self (degree B i)).two_dvd)
      omega
    · exact pB.2.2
  have mix (m : ℕ) := AffineMixedDirections07i.cross_price D u v S upper m
  have e34 : (crossEdges A B).card ≤ AffineStrongCertificate07i.n34 S.card A.card B.card W.card := by
    unfold AffineStrongCertificate07i.n34
    refine le_min (le_min xy.1 (le_min xy.2.1 xy.2.2)) ?_
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    all_goals dsimp only [A,B,W]
    · nlinarith only [mix 1]
    · nlinarith only [mix 2]
    · nlinarith only [mix 3]
    · nlinarith only [mix 4]
    · nlinarith only [mix 5]
  have cert := AffineStrongCertificate07i.local_price S.card A.card B.card W.card
    (excess B) (triples D u v S).card (edges B).card (crossEdges A B).card (edges A).card
    big (by omega) (card_le_card ws) identity pA.1 res.1 pB.1
    (by simpa only [W,Nat.mul_comm] using t1) (by simpa only [W,Nat.mul_comm] using t2)
    e44 e34
    (le_min pA.2.2 pA.2.1) small.1 small.2 c13 c14 (fun hw => (c16 hw).1)
    (fun hs13 => AffineThirteenMixed07i.mixed_cap D u v S hs13 h3) env.1 env.2.1 env.2.2.1 env.2.2.2
  have cq : (203 : ℚ)*(10000000+11553970*excess B+2477845*(edges B).card+
      1783600*(crossEdges A B).card+295805*(edges A).card) ≤
      1000000*(203*(triples D u v S).card+7*A.card*(S.card-3 : ℕ)+29*B.card*(S.card-4 : ℕ))+
      2030*(61343*A.card*(S.card-3 : ℕ)+385715*B.card*(S.card-4 : ℕ)) := by exact_mod_cast cert
  have lower := mixed_charge_lower D u v hn S
  change (triples D u v S).card+(A.card : ℚ)*(S.card-3 : ℕ)/29+
    (B.card : ℚ)*(S.card-4 : ℕ)/7 ≤ charge D u v S at lower
  change (10000000 : ℚ)+11553970*excess B+2477845*(edges B).card+
    1783600*(crossEdges A B).card+295805*(edges A).card ≤
    1000000*charge D u v S+613430*A.card*(S.card-3 : ℕ)+3857150*B.card*(S.card-4 : ℕ)
  linarith

/-- All global mixed point resources hold on the actual row geometry. -/
theorem global_point_price (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32) :
    10673682*(cores D u v 3).card+64800120*(cores D u v 4).card ≤
      837211328+6932382*excess (cores D u v 4)+1486707*(edges (cores D u v 4)).card+
        1070160*(crossEdges (cores D u v 3) (cores D u v 4)).card+
        177483*(edges (cores D u v 3)).card := by
  classical
  let A := cores D u v 3
  let B := cores D u v 4
  have ca : ∀ K ∈ A, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have cb : ∀ K ∈ B, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have sa : ∀ K ∈ A, K.card=3 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have sb : ∀ K ∈ B, K.card=4 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have fam (r : ℕ) : family D u v univ r=cores D u v r := by
    simp only [family,localCores,subset_univ,filter_true]
  have cap (i : I) : 2*degree A i+3*degree B i ≤ 31 := by
    have h := mixed_site_capacity D u v univ i
    simpa only [fam,card_univ,hn] using h
  have hh := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    AffineStrongCertificate07i.point_price (degree A i) (degree B i) (cap i))
  have eA : ∑ i : I, degree A i*(degree A i-1)=(edges A).card := by
    rw [edges_card,neighbor_sum D u v A ca]
  have eB : ∑ i : I, degree B i*(degree B i-1)=(edges B).card := by
    rw [edges_card,neighbor_sum D u v B cb]
  have cross := cross_anchor_sum D u v A B ca cb (sizes_disjoint A B 3 4 (by decide) sa sb)
  simp only [mul_assoc,sum_add_distrib,← mul_sum,sum_const,card_univ,hn,
    nsmul_eq_mul,degree_sum A sa,degree_sum B sb,eA,eB,← cross] at hh
  change _ ≤ 837211328+6932382*excess B+1486707*(edges B).card+
    1070160*(crossEdges A B).card+177483*(edges A).card at hh
  dsimp [A,B] at hh
  nlinarith

/-- At most 635 five-rich full planes on any injective 32-site grid. -/
theorem five_plane_count (D : I ↪ F) (u v : I → F) (hn : Fintype.card I=32)
    (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (planes D u v 5).card ≤ 635 := by
  classical
  let A := cores D u v 3
  let B := cores D u v 4
  have ca : ∀ K ∈ A, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have cb : ∀ K ∈ B, IsCore D u v K := fun K hk => (mem_filter.mp hk).2
  have sa : ∀ K ∈ A, K.card=3 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have sb : ∀ K ∈ B, K.card=4 := fun K hk => (mem_powersetCard.mp (mem_filter.mp hk).1).2
  have rows := sum_le_sum (s := planes D u v 5) (fun S hs =>
    plane_price D u v hn p hp h2 h3 S (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2)
  simp only [mul_assoc,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at rows
  simp only [← Nat.cast_sum] at rows
  have epA := edge_partition D u v A (r := 3) (t := 5) (by decide) (by decide) ca sa
  have epB := edge_partition D u v B (r := 4) (t := 5) (by decide) (by decide) cb sb
  have epC := cross_partition D u v A B ca sa cb sb
  change (∑ S ∈ planes D u v 5, (edges (family D u v S 3)).card)=(edges A).card at epA
  change (∑ S ∈ planes D u v 5, (edges (family D u v S 4)).card)=(edges B).card at epB
  change (∑ S ∈ planes D u v 5, (crossEdges (family D u v S 3) (family D u v S 4)).card)=
    (crossEdges A B).card at epC
  rw [epA,epB,epC] at rows
  have pA := total_pencil_capacity D u v A 3 5 (by decide) ca sa
  have pB := total_pencil_capacity D u v B 4 5 (by decide) cb sb
  rw [hn] at pA pB
  have pAr : (∑ S ∈ planes D u v 5,
      ((family D u v S 3).card : ℚ)*(S.card-3 : ℕ)) ≤ 29*A.card := by exact_mod_cast pA
  have pBr : (∑ S ∈ planes D u v 5,
      ((family D u v S 4).card : ℚ)*(S.card-4 : ℕ)) ≤ 28*B.card := by exact_mod_cast pB
  have total := total_charge D u v 5
  rw [hn] at total
  norm_num [Nat.choose] at total
  have combined : (10000000 : ℚ)*(planes D u v 5).card+
      11553970*(∑ S ∈ planes D u v 5, excess (family D u v S 4) : ℕ)+
      2477845*(edges B).card+1783600*(crossEdges A B).card+295805*(edges A).card ≤
      4960000000+17789470*A.card+108000200*B.card := by linarith
  have integral : 10000000*(planes D u v 5).card+
      11553970*(∑ S ∈ planes D u v 5, excess (family D u v S 4))+
      2477845*(edges B).card+1783600*(crossEdges A B).card+295805*(edges A).card ≤
      4960000000+17789470*A.card+108000200*B.card := by exact_mod_cast combined
  have cover := sharp_excess_cover D u v B cb sb
  change excess B ≤ ∑ S ∈ planes D u v 5, excess (family D u v S 4) at cover
  have points := global_point_price D u v hn
  dsimp [A,B] at integral cover
  omega

open Classical in
/-- Literal nonjoint MCA at five agreements has at most 635 finite labels. -/
theorem mca_five_count [Fintype F] (D : I ↪ F) (u v : I → F)
    (hn : Fintype.card I=32) (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (δ : ℝ≥0)
    (hδ : ∀ S : Finset I, (1-δ)*(Fintype.card I : ℝ≥0) ≤ S.card → 5 ≤ S.card) :
    (univ.filter (mcaEvent (F := F) (ReedSolomon.code D 2 : Set (I → F)) δ u v)).card ≤ 635 :=
  (mca_count_le_planes D u v 5 δ hδ).trans (five_plane_count D u v hn p hp h2 h3)

#print axioms plane_price
#print axioms global_point_price
#print axioms five_plane_count
#print axioms mca_five_count
end ProximityGap.AffineStrongBound07i
