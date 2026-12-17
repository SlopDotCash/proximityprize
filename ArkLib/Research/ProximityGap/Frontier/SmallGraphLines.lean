/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineSmallGrids
import ArkLib.Research.ProximityGap.Frontier.SmallFourLineIncidence
import ArkLib.Research.ProximityGap.Frontier.FourteenGraphLines

/-! # Universal thirteen- and sixteen-site four-line exclusions

The affine grid lemmas are applied to actual full lines via the projective
chart of `FourteenGraphLines`. The transcendental lift then treats arbitrary
pairs of received rows on injective evaluation domains.
-/
set_option autoImplicit false

namespace ProximityGap.SmallGraphLines
open Finset AffineFourDirections AffineSmallGrids FourLineHighSites
open FourteenGraphLines SmallFourLineIncidence
variable {I F : Type*} [DecidableEq I] [Field F] [DecidableEq F]
variable (X : I ↪ F) (Y : I → F) (P : Finset I)

/-- Each additional four-line through a site gives a distinct triple fiber. -/
theorem triple_classes (k : ℕ) {K : Finset I} {L : Finset (Finset I)} {r : I}
    (hk : K ∈ L) (hr : r ∈ K) (hrich : degree L r = k+1)
    (hs : ∀ J ∈ L, J ≠ K → J.card = 4) (hl : ∀ J ∈ L, J ⊆ P)
    (hu : ∀ J ∈ L, ∀ H ∈ L, ∀ i ∈ J, ∀ j ∈ J, i ∈ H → j ∈ H → i ≠ j → J = H)
    (C : I → F × F) (hinj : Set.InjOn C (↑(P \ K) : Set I))
    (f : F × F → F)
    (hf : ∀ J ∈ L, r ∈ J → J ≠ K → ∃ t, ∀ i ∈ P \ K, i ∈ J ↔ f (C i) = t) :
    TripleClasses ((P \ K).image C) f k := by
  let M := (L.filter fun J => r ∈ J).erase K
  have hm : M.card = k := by
    have hx : K ∈ L.filter fun J => r ∈ J := mem_filter.mpr ⟨hk,hr⟩
    unfold degree at hrich
    dsimp [M]
    rw [card_erase_of_mem hx, hrich]
    omega
  have info (J : Finset I) (hj : J ∈ M) : J ∈ L ∧ r ∈ J ∧ J ≠ K := by
    obtain ⟨he,hf⟩ := mem_erase.mp hj
    exact ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2,he⟩
  have outside (J : Finset I) (hj : J ∈ M) : J.erase r ⊆ P \ K := by
    obtain ⟨hjl,hrj,hne⟩ := info J hj
    intro i hi
    obtain ⟨hir,hij⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨hl J hjl hij, fun hik => hne (hu J hjl K hk i hij r hrj hik hr hir)⟩
  have ht (J : Finset I) (hj : J ∈ M) :
      ∃ t, ∀ i ∈ P \ K, i ∈ J ↔ f (C i) = t := by
    obtain ⟨hjl,hrj,hne⟩ := info J hj
    exact hf J hjl hrj hne
  choose! t ht using ht
  have hcard (J : Finset I) (hj : J ∈ M) : (J.erase r).card = 3 := by
    obtain ⟨hjl,hrj,hne⟩ := info J hj
    rw [card_erase_of_mem hrj, hs J hjl hne]
  have htinj : Set.InjOn t (M : Set (Finset I)) := by
    intro J hj H hh he
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (J.erase r).card by rw [hcard J hj]; decide)
    obtain ⟨hir,hij⟩ := mem_erase.mp hi
    have hio := outside J hj hi
    have hih := (ht H hh i hio).mpr (((ht J hj i hio).mp hij).trans he)
    exact hu J (info J hj).1 H (info H hh).1 i hij r (info J hj).2.1 hih (info H hh).2.1 hir
  refine ⟨M.image t, (card_image_iff.mpr htinj).trans hm, ?_⟩
  intro u hu
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hu
  have inj : Set.InjOn C (↑(J.erase r) : Set I) :=
    hinj.mono (fun _ hi => outside J hj hi)
  rw [← hcard J hj, ← card_image_iff.mpr inj]
  apply card_le_card
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have hio := outside J hj hi
  exact mem_filter.mpr ⟨mem_image_of_mem C hio, (ht J hj i hio).mp (mem_erase.mp hi).2⟩

/-- Three saturated points on one four-line are impossible on thirteen or
sixteen sites, with the characteristic exclusions needed for four differences. -/
theorem no_three_high (L : Finset (Finset I)) (k : ℕ)
    (hP : P.card=3*k+4) (hs : ∀ K ∈ L, K.card=4)
    (hf : ∀ K ∈ L, Full X Y P K)
    (hgrid : ∀ (S : Finset (F × F)), S.card ≤ 3*k → ∀ m : F, m ≠ 0 →
      TripleClasses S Prod.fst k → TripleClasses S Prod.snd k →
      TripleClasses S (intercept m) k → False)
    (K : Finset I) (hK : K ∈ L) (p q r : I)
    (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdp : degree L p=k+1) (hdq : degree L q=k+1) (hdr : degree L r=k+1) : False := by
  have hsub : ∀ J ∈ L, J ⊆ P := fun J hj => Full.subset X Y P (hf J hj)
  have hu : ∀ J ∈ L, ∀ H ∈ L, ∀ i ∈ J, ∀ j ∈ J,
      i ∈ H → j ∈ H → i ≠ j → J = H :=
    fun J hj H hh _ hi _ hj' => Full.unique X Y P (hf J hj) (hf H hh) hi hj'
  obtain ⟨a,b,hbase⟩ := hf K hK
  let H (i : I) := Y i - (a*X i+b)
  let C := chart X H p q
  let T := P \ K
  have ht : T.card = 3*k := by
    dsimp [T]
    rw [card_sdiff_of_subset (hsub K hK),hP,hs K hK]
    omega
  have hnz : ∀ i ∈ T, H i ≠ 0 := by
    intro i hi he
    have ⟨hip,hik⟩ := mem_sdiff.mp hi
    exact hik ((hbase i).mpr ⟨hip,sub_eq_zero.mp he⟩)
  have hc := chart_injective X H hpq T hnz
  have rich (j : I) (hj : j ∈ K) (hdj : degree L j=k+1)
      (f : F × F → F) (u : F) (hu' : u ≠ 0)
      (hproj : ∀ i, f (C i)=u*(X i-X j)/H i) : TripleClasses (T.image C) f k := by
    apply triple_classes P k hK hj hdj (fun J hJ _ => hs J hJ) hsub hu C hc
    intro J hjl hj' hne
    exact fiber_value X Y P hbase (hf J hjl) hne hj hj' (fun i => f (C i)) u hu'
      (fun i _ => hproj i)
  have hx := rich p hp hdp Prod.fst 1 one_ne_zero (by simp [C,chart])
  have hy := rich q hq hdq Prod.snd 1 one_ne_zero (by simp [C,chart])
  obtain ⟨hm,hmu,hmf⟩ := oblique X H hpq hpr hqr
  have hmrich := rich r hr hdr _ _ hmu hmf
  have hcS : (T.image C).card ≤ 3*k := card_image_le.trans ht.le
  exact hgrid _ hcS _ hm hx hy hmrich

/-- The no-three-high condition is derived from the actual full lines. -/
theorem high_line_cap (L : Finset (Finset I)) (k : ℕ)
    (hP : P.card=3*k+4) (hs : ∀ K ∈ L, K.card=4)
    (hf : ∀ K ∈ L, Full X Y P K)
    (hgrid : ∀ (S : Finset (F × F)), S.card ≤ 3*k → ∀ m : F, m ≠ 0 →
      TripleClasses S Prod.fst k → TripleClasses S Prod.snd k →
      TripleClasses S (intercept m) k → False) :
    ∀ K ∈ L, (K ∩ P.filter (fun p => degree L p=k+1)).card ≤ 2 := by
  intro K hK
  by_contra! hbad
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp hbad
  exact no_three_high X Y P L k hP hs hf hgrid K hK p q r
    (mem_inter.mp hp).1 (mem_inter.mp hq).1 (mem_inter.mp hr).1 hpq hpr hqr
    (mem_filter.mp (mem_inter.mp hp).2).2
    (mem_filter.mp (mem_inter.mp hq).2).2
    (mem_filter.mp (mem_inter.mp hr).2).2

/-- Full graph lines form a finite linear incidence family. -/
theorem full_family (L : Finset (Finset I))
    (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full X Y P K) : FourFamily P L :=
  ⟨hs,fun K hk => Full.subset X Y P (hf K hk),
    fun K hk J hj _ hi _ hj' => Full.unique X Y P (hf K hk) (hf J hj) hi hj'⟩

/-- Thirteen arbitrary graph sites support at most ten full four-site lines. -/
theorem at_most_ten (L : Finset (Finset I)) (hP : P.card=13)
    (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full X Y P K)
    (h3 : (3 : F) ≠ 0) : L.card ≤ 10 :=
  thirteen_bound (full_family X Y P L hs hf) hP
    (high_line_cap X Y P L 3 hP hs hf
      (fun S hS m hm => no_three_triple_classes S hS m hm h3))

/-- Sixteen arbitrary graph sites support at most seventeen full four-site lines. -/
theorem at_most_seventeen (L : Finset (Finset I)) (hP : P.card=16)
    (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full X Y P K)
    (hsmall : ∀ n : ℕ, 0<n → n≤8 → (n : F) ≠ 0) : L.card ≤ 17 :=
  sixteen_bound (full_family X Y P L hs hf) hP
    (high_line_cap X Y P L 4 hP hs hf
      (fun S hS m hm => no_three_four_triple_classes S hS m hm hsmall))

/-- The sixteen-site intersection price bound for actual full graph lines. -/
theorem intersecting_pairs_bound (L : Finset (Finset I)) (hP : P.card=16)
    (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full X Y P K)
    (hcover : ∀ p ∈ P, 1 ≤ degree L p)
    (hsmall : ∀ n : ℕ, 0<n → n≤8 → (n : F) ≠ 0) :
    (intersectingPairs L).card / 2 ≤ 2*(4*L.card-P.card)+12 :=
  sixteen_intersections (full_family X Y P L hs hf) hP hcover
    (high_line_cap X Y P L 4 hP hs hf
      (fun S hS m hm => no_three_four_triple_classes S hS m hm hsmall))

/-- On twelve sites carrying nine full four-lines, there is no full three-line.
This proves the published dual exclusion directly in the original plane. -/
theorem twelve_no_three_line (L : Finset (Finset I)) (hP : P.card=12) (hL : L.card=9)
    (hs : ∀ K ∈ L, K.card=4) (hf : ∀ K ∈ L, Full X Y P K)
    (h3 : (3 : F) ≠ 0) (K : Finset I) (hK3 : K.card=3)
    (hK : Full X Y P K) : False := by
  have hregular := twelve_regular (full_family X Y P L hs hf) hP hL
  have hnot : K ∉ L := by intro hk; have := hs K hk; omega
  let M := insert K L
  have hmf (J : Finset I) (hj : J ∈ M) : Full X Y P J := by
    rcases mem_insert.mp hj with rfl | hj
    · exact hK
    · exact hf J hj
  have hsub : ∀ J ∈ M, J ⊆ P := fun J hj => Full.subset X Y P (hmf J hj)
  have hu : ∀ J ∈ M, ∀ H ∈ M, ∀ i ∈ J, ∀ j ∈ J,
      i ∈ H → j ∈ H → i ≠ j → J = H :=
    fun J hj H hh _ hi _ hj' => Full.unique X Y P (hmf J hj) (hmf H hh) hi hj'
  have hsize (J : Finset I) (hj : J ∈ M) (hne : J ≠ K) : J.card=4 :=
    hs J ((mem_insert.mp hj).resolve_left hne)
  have hdegree (j : I) (hj : j ∈ K) : degree M j=4 := by
    have hd := hregular j (Full.subset X Y P hK hj)
    have hn : K ∉ L.filter fun J => j ∈ J := fun he => hnot (mem_filter.mp he).1
    simp only [M,degree,filter_insert,if_pos hj,card_insert_of_notMem hn]
    change degree L j+1=4
    omega
  obtain ⟨p,q,r,hpq,hpr,hqr,hKeq⟩ := card_eq_three.mp hK3
  obtain ⟨a,b,hbase⟩ := hK
  let H (i : I) := Y i-(a*X i+b)
  let C := chart X H p q
  let T := P \ K
  have ht : T.card=9 := by
    dsimp [T]
    rw [card_sdiff_of_subset (hsub K (mem_insert_self _ _)),hP,hK3]
  have hnz : ∀ i ∈ T, H i ≠ 0 := by
    intro i hi he
    have ⟨hip,hik⟩ := mem_sdiff.mp hi
    exact hik ((hbase i).mpr ⟨hip,sub_eq_zero.mp he⟩)
  have hc := chart_injective X H hpq T hnz
  have rich (j : I) (hj : j ∈ K) (f : F × F → F) (u : F) (hu' : u ≠ 0)
      (hproj : ∀ i, f (C i)=u*(X i-X j)/H i) : TripleClasses (T.image C) f 3 := by
    apply triple_classes P 3 (mem_insert_self K L) hj (hdegree j hj) hsize hsub hu C hc
    intro J hjl hj' hne
    exact fiber_value X Y P hbase (hmf J hjl) hne hj hj' (fun i => f (C i)) u hu'
      (fun i _ => hproj i)
  obtain ⟨hm,hmu,hmf'⟩ := oblique X H hpq hpr hqr
  apply no_three_triple_classes (T.image C) (card_image_le.trans ht.le) _ hm h3
  · exact rich p (by rw [hKeq]; simp) Prod.fst 1 one_ne_zero (by simp [C,chart])
  · exact rich q (by rw [hKeq]; simp) Prod.snd 1 one_ne_zero (by simp [C,chart])
  · exact rich r (by rw [hKeq]; simp) _ _ hmu hmf'

end ProximityGap.SmallGraphLines

namespace ProximityGap.SmallCoreBounds
open Finset FourteenGraphLines FourteenCoreBound AffineCoreExclusion SmallGraphLines
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- All small nonzero constants stay nonzero after the transcendental lift. -/
theorem lifted_small (hsmall : ∀ n : ℕ, 0<n → n≤8 → (n : F) ≠ 0) :
    ∀ n : ℕ, 0<n → n≤8 → (n : RatFunc F) ≠ 0 := by
  intro n hn hn8
  simpa only [map_natCast,map_zero] using (constMap F).injective.ne (hsmall n hn hn8)

/-- The complete thirteen-site exclusion for arbitrary received pairs and
arbitrary injective grids, including extension fields. -/
theorem at_most_ten_cores (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (D : I ↪ F) (u v : I → F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=13) (hs : ∀ K ∈ L, K.card=4)
    (hl : ∀ K ∈ L, K ⊆ P) (hc : ∀ K ∈ L, IsCore D u v K) : L.card ≤ 10 := by
  classical
  exact at_most_ten (liftDomain D) (fun i => pack (u i) (v i)) P L hP hs
    (fun K hk => full_of_core D u v P K (hc K hk) (hl K hk))
    (lifted_small (FourPointDifferences.small_casts_ne_zero p hp) 3 (by decide) (by decide))

/-- The complete sixteen-site exclusion for arbitrary received pairs. -/
theorem at_most_seventeen_cores (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (D : I ↪ F) (u v : I → F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=16) (hs : ∀ K ∈ L, K.card=4)
    (hl : ∀ K ∈ L, K ⊆ P) (hc : ∀ K ∈ L, IsCore D u v K) : L.card ≤ 17 := by
  classical
  exact at_most_seventeen (liftDomain D) (fun i => pack (u i) (v i)) P L hP hs
    (fun K hk => full_of_core D u v P K (hc K hk) (hl K hk))
    (lifted_small (FourPointDifferences.small_casts_ne_zero p hp))

/-- The thirteen-site result in fact requires only characteristic different
from three; no restriction at two, five, or seven is necessary. -/
theorem at_most_ten_cores_of_three_ne_zero (D : I ↪ F) (u v : I → F)
    (P : Finset I) (L : Finset (Finset I)) (hP : P.card=13)
    (hs : ∀ K ∈ L, K.card=4) (hl : ∀ K ∈ L, K ⊆ P)
    (hc : ∀ K ∈ L, IsCore D u v K) (h3 : (3 : F) ≠ 0) : L.card ≤ 10 := by
  classical
  apply at_most_ten (liftDomain D) (fun i => pack (u i) (v i)) P L hP hs
    (fun K hk => full_of_core D u v P K (hc K hk) (hl K hk))
  simpa only [map_ofNat,map_zero] using (constMap F).injective.ne h3

/-- The sixteen-site intersecting-pair bound for actual simultaneous cores. -/
theorem core_intersecting_pairs_bound (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p)
    (D : I ↪ F) (u v : I → F) (P : Finset I) (L : Finset (Finset I))
    (hP : P.card=16) (hs : ∀ K ∈ L, K.card=4)
    (hl : ∀ K ∈ L, K ⊆ P) (hc : ∀ K ∈ L, IsCore D u v K)
    (hcover : ∀ i ∈ P, 1 ≤ FourLineHighSites.degree L i) :
    (SmallFourLineIncidence.intersectingPairs L).card / 2 ≤ 2*(4*L.card-P.card)+12 := by
  classical
  exact intersecting_pairs_bound (liftDomain D) (fun i => pack (u i) (v i)) P L hP hs
    (fun K hk => full_of_core D u v P K (hc K hk) (hl K hk)) hcover
    (lifted_small (FourPointDifferences.small_casts_ne_zero p hp))

/-- Nine four-site cores on twelve sites exclude every full three-site core
supported there. This is the twelve-site dual exclusion for arbitrary rows. -/
theorem twelve_no_three_core (D : I ↪ F) (u v : I → F) (P : Finset I)
    (L : Finset (Finset I)) (hP : P.card=12) (hL : L.card=9)
    (hs : ∀ K ∈ L, K.card=4) (hl : ∀ K ∈ L, K ⊆ P)
    (hc : ∀ K ∈ L, IsCore D u v K) (h3 : (3 : F) ≠ 0)
    (K : Finset I) (hK3 : K.card=3) (hKP : K ⊆ P) (hK : IsCore D u v K) : False := by
  classical
  apply twelve_no_three_line (liftDomain D) (fun i => pack (u i) (v i)) P L hP hL hs
    (fun K hk => full_of_core D u v P K (hc K hk) (hl K hk)) _ K hK3
    (full_of_core D u v P K hK hKP)
  simpa only [map_ofNat,map_zero] using (constMap F).injective.ne h3

end
end ProximityGap.SmallCoreBounds
