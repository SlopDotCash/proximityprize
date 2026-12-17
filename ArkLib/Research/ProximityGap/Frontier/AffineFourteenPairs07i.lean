/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineMixedDirections07i

/-! # A stronger ordered-pair bound on fourteen received sites -/
set_option autoImplicit false
namespace ProximityGap.AffineFourteenPairs07i
open Finset FourteenGraphLines FourLineHighSites AffineFourDirections
variable {I F : Type} [DecidableEq I] [Field F] [DecidableEq F]

/-- No full four-line can consist entirely of degree-four sites on fourteen sites. -/
theorem no_high_line (X : I ↪ F) (Y : I → F) (P : Finset I)
    (L : Finset (Finset I)) (hP : P.card=14)
    (hsize : ∀ K ∈ L, K.card=4) (hfull : ∀ K ∈ L, Full X Y P K)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (K : Finset I) (hk : K ∈ L) (hhigh : ∀ i ∈ K, degree L i=4) : False := by
  have hsub : ∀ K ∈ L, K ⊆ P := fun K hk => Full.subset X Y P (hfull K hk)
  have hu : ∀ K ∈ L, ∀ J ∈ L, ∀ i ∈ K, ∀ j ∈ K, i ∈ J → j ∈ J → i ≠ j → K = J :=
    fun K hk J hj _ hi _ hjk => Full.unique X Y P (hfull K hk) (hfull J hj) hi hjk
  obtain ⟨p,q,r,s,hpq,hpr,hps,hqr,hqs,hrs,hK⟩ := card_eq_four.mp (hsize K hk)
  obtain ⟨a,b,hbase⟩ := hfull K hk
  let H (i : I) := Y i - (a * X i + b)
  let C := chart X H p q
  let T := P \ K
  have ht : T.card = 10 := by
    dsimp [T]
    rw [card_sdiff_of_subset (hsub K hk), hP, hsize K hk]
  have hnz : ∀ i ∈ T, H i ≠ 0 := by
    intro i hi he
    have ⟨hip,hik⟩ := mem_sdiff.mp hi
    exact hik ((hbase i).mpr ⟨hip,sub_eq_zero.mp he⟩)
  have hc := chart_injective X H hpq T hnz
  have rich (j : I) (hj : j ∈ K) (f : F × F → F) (u : F) (hu' : u ≠ 0)
      (hf : ∀ i, f (C i) = u * (X i-X j)/H i) :
      ThreeTripleFibers (T.image C) f := by
    apply triples P hk hj (hhigh j hj) hsize hsub hu C hc
    intro J hjl hj' hne
    exact fiber_value X Y P hbase (hfull J hjl) hne hj hj' (fun i => f (C i)) u hu'
      (fun i _ => hf i)
  obtain ⟨hm,hmu,hmf⟩ := oblique X H hpq hpr hqr
  obtain ⟨hn,hnu,hnf⟩ := oblique X H hpq hps hqs
  have hmn := distinct_slopes X hpq hqr hqs hrs
  apply no_four_triple_classes (T.image C) (le_trans card_image_le ht.le) _ _ hm hn hmn h2 h3
  · exact rich p (by rw [hK]; simp) Prod.fst 1 one_ne_zero (by simp [C,chart])
  · exact rich q (by rw [hK]; simp) Prod.snd 1 one_ne_zero (by simp [C,chart])
  · exact rich r (by rw [hK]; simp) _ _ hmu hmf
  · exact rich s (by rw [hK]; simp) _ _ hnu hnf

/-- At most three high sites occur on each selected line. -/
theorem high_cap (X : I ↪ F) (Y : I → F) (P : Finset I)
    (L : Finset (Finset I)) (hP : P.card=14)
    (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full X Y P K)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (K : Finset I) (hk : K ∈ L) :
    (K ∩ P.filter (fun i => degree L i=4)).card ≤ 3 := by
  by_contra! bad
  have sub : K ∩ P.filter (fun i => degree L i=4) ⊆ K := inter_subset_left
  have eq : K ∩ P.filter (fun i => degree L i=4)=K :=
    eq_of_subset_of_card_le sub (by rw [hs K hk]; omega)
  apply no_high_line X Y P L hP hs hf h2 h3 K hk
  intro i hi
  have hii : i ∈ P.filter (fun i => degree L i=4) :=
    (mem_inter.mp (show i ∈ K ∩ P.filter (fun i => degree L i=4) from eq.symm ▸ hi)).2
  exact (mem_filter.mp hii).2

open SmallFourLineIncidence
/-- The missing incidence saving: each four-line has a deficient site. -/
theorem pair_bound (P : Finset I) (L : Finset (Finset I)) (h : FourFamily P L)
    (hP : P.card=14) (cover : ∀ i ∈ P, 1 ≤ degree L i)
    (cap : ∀ K ∈ L, (K ∩ P.filter (fun i => degree L i=4)).card ≤ 3) :
    4*(intersectingPairs L).card+12*P.card ≤ 57*L.card := by
  let H := P.filter fun i => degree L i=4
  have flags := h.restricted_flags H
  have each := sum_le_sum (s := L) cap
  have sumH : (∑ i ∈ H, degree L i)=4*H.card := by
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2)]
    simp [H,Nat.mul_comm]
  rw [flags,sumH,sum_const,nsmul_eq_mul] at each
  have point (i : I) (hi : i ∈ P) :
      degree L i*(degree L i-1)+3 ≤ 3*degree L i+3*(if degree L i=4 then 1 else 0) := by
    have cc := h.degree_capacity i hi
    have lo := cover i hi
    rw [hP] at cc
    have up : degree L i ≤ 4 := by omega
    interval_cases dd : degree L i <;> norm_num at *
  have all := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_boole,Nat.cast_id] at all
  rw [← h.intersection_count,total_degree P L h.size h.subset] at all
  change _ ≤ 3*(4*L.card)+3*H.card at all
  nlinarith

/-- The new fourteen-site pair saving applies to arbitrary received rows. -/
theorem core_pairs [Fintype I] (D : I ↪ F) (u v : I → F) (P : Finset I)
    (L : Finset (Finset I)) (hP : P.card=14)
    (hs : ∀ K ∈ L, K.card=4) (inside : ∀ K ∈ L, K ⊆ P)
    (hc : ∀ K ∈ L, AffineCoreExclusion.IsCore D u v K)
    (cover : ∀ i ∈ P, 1 ≤ AffineCoreExclusion.degree L i)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    4*(AffineCoreTriangleCharge.edges L).card+12*P.card ≤ 57*L.card := by
  classical
  let X := FourteenCoreBound.liftDomain D
  let Y := fun i => FourteenCoreBound.pack (u i) (v i)
  have full (K : Finset I) (hk : K ∈ L) : Full X Y P K :=
    FourteenCoreBound.full_of_core D u v P K (hc K hk) (inside K hk)
  have nz2 : (2 : RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using (FourteenCoreBound.constMap F).injective.ne h2
  have nz3 : (3 : RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using (FourteenCoreBound.constMap F).injective.ne h3
  have cap := high_cap X Y P L hP hs full nz2 nz3
  have hh := pair_bound P L (SmallGraphLines.full_family X Y P L hs full) hP cover cap
  have eq : intersectingPairs L=AffineCoreTriangleCharge.edges L := by
    ext e
    simp only [intersectingPairs,AffineCoreTriangleCharge.edges,mem_filter,product_eq_sprod,mem_product,mem_offDiag]
    tauto
  rwa [eq] at hh

#print axioms core_pairs
#print axioms no_high_line
#print axioms high_cap
#print axioms pair_bound
end ProximityGap.AffineFourteenPairs07i
