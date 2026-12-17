/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineFourDirections
import ArkLib.Research.ProximityGap.Frontier.FourLineHighSites
import ArkLib.Research.ProximityGap.Frontier.AffineFullPlanes
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Four-site lines on fourteen sites with distinct abscissas

Normalize a full line to height zero, project its complement into the
chart with two chosen points as directions, and count the fibers of
the four projections. This gives a concrete graph version of the
fourteen-site exclusion from `affine-four-directions.md`.
-/

set_option autoImplicit false

namespace ProximityGap.FourteenGraphLines

open Finset AffineFourDirections FourLineHighSites

variable {I F : Type*} [DecidableEq I] [Field F] [DecidableEq F]
variable (X : I ↪ F) (Y : I → F) (P : Finset I)

/-- The whole intersection with a nonvertical line. -/
def Full (K : Finset I) : Prop :=
  ∃ a b : F, ∀ i, i ∈ K ↔ i ∈ P ∧ Y i = a * X i + b

omit [DecidableEq F] [DecidableEq I] in
theorem Full.subset {K : Finset I} (hK : Full X Y P K) : K ⊆ P := by
  obtain ⟨a, b, h⟩ := hK
  exact fun i hi => ((h i).mp hi).1

omit [DecidableEq F] [DecidableEq I] in
/-- Distinct abscissas make interpolation on any two sites unique. -/
theorem Full.unique {K J : Finset I} (hK : Full X Y P K) (hJ : Full X Y P J)
    {p q : I} (hp : p ∈ K) (hq : q ∈ K) (hp' : p ∈ J) (hq' : q ∈ J)
    (hpq : p ≠ q) : K = J := by
  obtain ⟨a, b, hk⟩ := hK
  obtain ⟨c, d, hj⟩ := hJ
  have e := (((hk p).mp hp).2).symm.trans ((hj p).mp hp').2
  have f := (((hk q).mp hq).2).symm.trans ((hj q).mp hq').2
  have h : (a-c)*(X p-X q) = 0 := by linear_combination e - f
  have hac := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (X.injective.ne hpq)))
  subst c
  have hbd := add_left_cancel e
  subst d
  exact Finset.ext fun i => (hk i).trans (hj i).symm

/-- A projective chart adapted to two sites p,q at height zero. -/
def chart (H : I → F) (p q i : I) : F × F :=
  ((X i-X p) / H i, (X i-X q) / H i)

omit [DecidableEq F] [DecidableEq I] in
theorem chart_injective (H : I → F) {p q : I} (hpq : p ≠ q)
    (T : Finset I) (hT : ∀ i ∈ T, H i ≠ 0) :
    Set.InjOn (chart X H p q) (T : Set I) := by
  intro i hi j hj he
  have h1 := (div_eq_div_iff (hT i hi) (hT j hj)).mp (congrArg Prod.fst he)
  have h2 := (div_eq_div_iff (hT i hi) (hT j hj)).mp (congrArg Prod.snd he)
  have hz : (X p-X q) * (H i-H j) = 0 := by linear_combination h1 - h2
  have hH := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (X.injective.ne hpq)))
  rw [hH] at h1
  exact X.injective (sub_left_injective (mul_right_cancel₀ (hT j hj) h1))

omit [DecidableEq F] in
/-- Each other line through r becomes one complete fiber off the base line.
The projection is allowed a nonzero scale, as needed for the two oblique directions. -/
theorem fiber_value {K J : Finset I} {r : I} {a b : F}
    (hK : ∀ i, i ∈ K ↔ i ∈ P ∧ Y i = a * X i + b)
    (hJ : Full X Y P J) (hne : J ≠ K) (hr : r ∈ K) (hr' : r ∈ J)
    (g : I → F) (u : F) (hu : u ≠ 0)
    (hg : ∀ i ∈ P \ K, g i = u * (X i-X r) / (Y i - (a * X i + b))) :
    ∃ t, ∀ i ∈ P \ K, i ∈ J ↔ g i = t := by
  obtain ⟨c, d, h⟩ := hJ
  have e := (((hK r).mp hr).2).symm.trans ((h r).mp hr').2
  have hc : c - a ≠ 0 := by
    intro hz
    have hca := sub_eq_zero.mp hz
    subst c
    have hbd := add_left_cancel e
    subst d
    exact hne (Finset.ext fun i => (h i).trans (hK i).symm)
  refine ⟨u / (c-a), ?_⟩
  intro i hi
  obtain ⟨hip,hik⟩ := mem_sdiff.mp hi
  have hd : Y i - (a * X i + b) ≠ 0 :=
    sub_ne_zero.mpr fun he => hik ((hK i).mpr ⟨hip,he⟩)
  rw [hg i hi, div_eq_div_iff hd hc, mul_assoc, mul_right_inj' hu, h i, and_iff_right hip]
  constructor
  · intro he
    linear_combination e - he
  · intro he
    linear_combination e - he

/-- Three other lines through a high site give three different triple fibers.
The input is just the coordinate change, with no fiber count assumed. -/
theorem triples {K : Finset I} {L : Finset (Finset I)} {r : I}
    (hk : K ∈ L) (hr : r ∈ K) (hrich : degree L r = 4)
    (hs : ∀ J ∈ L, J.card = 4) (hl : ∀ J ∈ L, J ⊆ P)
    (hu : ∀ J ∈ L, ∀ H ∈ L, ∀ i ∈ J, ∀ j ∈ J, i ∈ H → j ∈ H → i ≠ j → J = H)
    (C : I → F × F) (hinj : Set.InjOn C (↑(P \ K) : Set I))
    (f : F × F → F)
    (hf : ∀ J ∈ L, r ∈ J → J ≠ K → ∃ t, ∀ i ∈ P \ K, i ∈ J ↔ f (C i) = t) :
    ThreeTripleFibers ((P \ K).image C) f := by
  let M := (L.filter fun J => r ∈ J).erase K
  have hm : M.card = 3 := by
    have hx : K ∈ L.filter fun J => r ∈ J := mem_filter.mpr ⟨hk,hr⟩
    unfold degree at hrich
    dsimp [M]
    rw [card_erase_of_mem hx, hrich]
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
    obtain ⟨hjl,hrj,_⟩ := info J hj
    rw [card_erase_of_mem hrj, hs J hjl]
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

omit [DecidableEq F] [DecidableEq I] in
/-- The third or fourth point at infinity induces the corresponding
oblique projection. The two scalars are nonzero. -/
theorem oblique (H : I → F) {p q r : I} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let m := (X r-X p)/(X r-X q)
    m ≠ 0 ∧ 1-m ≠ 0 ∧ ∀ i, intercept m (chart X H p q i) =
      (1-m)*(X i-X r) / H i := by
  let m := (X r-X p)/(X r-X q)
  have h := sub_ne_zero.mpr (X.injective.ne hqr.symm)
  have hm : m * (X r-X q) = X r-X p := div_mul_cancel₀ _ h
  refine ⟨div_ne_zero (sub_ne_zero.mpr (X.injective.ne hpr.symm)) h, ?_, ?_⟩
  · intro he
    have h1 : 1 = m := sub_eq_zero.mp he
    rw [← h1, one_mul] at hm
    exact hpq (X.injective (sub_right_injective hm.symm))
  · intro i
    change (X i-X p)/H i - m*((X i-X q)/H i) = (1-m)*(X i-X r)/H i
    rw [← mul_div_assoc, ← sub_div]
    congr 1
    linear_combination -hm

omit [DecidableEq F] [DecidableEq I] in
theorem distinct_slopes {p q r s : I}
    (hpq : p ≠ q) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    (X r-X p)/(X r-X q) ≠ (X s-X p)/(X s-X q) := by
  intro h
  have he := (div_eq_div_iff (sub_ne_zero.mpr (X.injective.ne hqr.symm))
    (sub_ne_zero.mpr (X.injective.ne hqs.symm))).mp h
  apply mul_ne_zero (sub_ne_zero.mpr (X.injective.ne hrs))
    (sub_ne_zero.mpr (X.injective.ne hpq))
  linear_combination he

/-- In a graph on fourteen sites every family of full four-site lines has
size at most twelve, even in the presence of longer lines. -/
theorem at_most_twelve (L : Finset (Finset I)) (hP : P.card = 14)
    (hsize : ∀ K ∈ L, K.card = 4) (hfull : ∀ K ∈ L, Full X Y P K)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : L.card ≤ 12 := by
  by_contra! h
  have hsub : ∀ K ∈ L, K ⊆ P := fun K hk => Full.subset X Y P (hfull K hk)
  have hu : ∀ K ∈ L, ∀ J ∈ L, ∀ i ∈ K, ∀ j ∈ K, i ∈ J → j ∈ J → i ≠ j → K = J :=
    fun K hk J hj _ hi _ hjk => Full.unique X Y P (hfull K hk) (hfull J hj) hi hjk
  obtain ⟨K,hk,hhigh⟩ := exists_all_high_line P L hP h hsize hsub hu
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

end ProximityGap.FourteenGraphLines

namespace ProximityGap.FourteenCoreBound

open Finset FourteenGraphLines AffineCoreExclusion

noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Constants in a transcendental extension. -/
def constMap (F : Type) [Field F] : F →+* RatFunc F :=
  (algebraMap (Polynomial F) (RatFunc F)).comp Polynomial.C

/-- Store the two ordinates as the constant and linear coefficients. -/
def pack (u v : F) : RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F) (Polynomial.C u + Polynomial.X * Polynomial.C v)

omit [DecidableEq F] in
theorem pack_eq (a b u v : F) : pack a b = pack u v ↔ a = u ∧ b = v := by
  refine ⟨fun h => ?_, fun ⟨h,g⟩ => by rw [h,g]⟩
  have he := RatFunc.algebraMap_injective F h
  constructor
  · simpa using congrArg (fun p : Polynomial F => p.coeff 0) he
  · simpa using congrArg (fun p : Polynomial F => p.coeff 1) he

omit [DecidableEq F] in
theorem pack_affine (a b c d x : F) :
    pack (a*x+b) (c*x+d) = pack a c * constMap F x + pack b d := by
  simp only [pack,constMap,RingHom.comp_apply,map_add,map_mul]
  ring

/-- The evaluation abscissas remain distinct in the extension. -/
def liftDomain (D : I ↪ F) : I ↪ RatFunc F :=
  ⟨fun i => constMap F (D i), (constMap F).injective.comp D.injective⟩

omit [DecidableEq F] [DecidableEq I] [Fintype I] in
theorem code_affine (D : I ↪ F) (w : I → F) (hw : w ∈ ReedSolomon.code D 2) :
    ∃ a b : F, ∀ i, w i = a * D i + b := by
  obtain ⟨p,deg,he⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hw
  refine ⟨p.coeff 1, p.coeff 0, fun i => ?_⟩
  rw [← he]
  nth_rw 1 [p.eq_X_add_C_of_natDegree_le_one (by omega)]
  simp

omit [DecidableEq I] in
/-- The transcendental projection preserves all full simultaneous agreement sets,
without choosing a generic element of the base field or assuming coplanarity. -/
theorem full_of_core (D : I ↪ F) (u v : I → F) (P K : Finset I)
    (hk : IsCore D u v K) (hs : K ⊆ P) :
    Full (liftDomain D) (fun i => pack (u i) (v i)) P K := by
  obtain ⟨a,ha,b,hb,hk⟩ := hk
  obtain ⟨r,s,ha'⟩ := code_affine D a ha
  obtain ⟨t,z,hb'⟩ := code_affine D b hb
  refine ⟨pack r t, pack s z, ?_⟩
  intro i
  change i ∈ K ↔ i ∈ P ∧ pack (u i) (v i) = pack r t * constMap F (D i) + pack s z
  rw [← pack_affine, ← ha' i, ← hb' i, pack_eq]
  constructor
  · intro hi
    have he := (mem_filter.mp (show i ∈ core u v a b by rwa [← hk])).2
    exact ⟨hs hi, he.1.symm, he.2.symm⟩
  · rintro ⟨_,hu,hv⟩
    rw [hk]
    exact mem_filter.mpr ⟨mem_univ _,hu.symm,hv.symm⟩

/-- On any fourteen sites, at most twelve distinct four-site full cores
are supported. The rows can be arbitrary, and the field may be finite or infinite. -/
theorem at_most_twelve_cores (D : I ↪ F) (u v : I → F) (P : Finset I)
    (L : Finset (Finset I)) (hP : P.card = 14) (hs : ∀ K ∈ L, K.card = 4)
    (hl : ∀ K ∈ L, K ⊆ P) (hc : ∀ K ∈ L, IsCore D u v K)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    L.card ≤ 12 := by
  classical
  apply at_most_twelve (liftDomain D) (fun i => pack (u i) (v i)) P L hP hs
    (fun K hk => full_of_core D u v P K (hc K hk) (hl K hk))
  · simpa only [map_ofNat, map_zero] using (constMap F).injective.ne h2
  · simpa only [map_ofNat, map_zero] using (constMap F).injective.ne h3

end
end ProximityGap.FourteenCoreBound
