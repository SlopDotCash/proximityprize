/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineFiveHitBound

/-! # Full affine planes of a received pair, including the vertical direction -/
set_option autoImplicit false
namespace ProximityGap.AffineFullPlanes
open Finset AffineCoreExclusion AffineFourHitBound
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

/-- Simultaneous affine interpolation on a support. -/
def Joint (D : I ↪ F) (u v : I → F) (S : Finset I) : Prop :=
  ∃ a ∈ ReedSolomon.code D 2, ∃ b ∈ ReedSolomon.code D 2,
    ∀ i ∈ S, a i=u i ∧ b i=v i

theorem joint_mono (D : I ↪ F) (u v : I → F) {S T : Finset I}
    (h : Joint D u v T) (sub : S ⊆ T) : Joint D u v S := by
  obtain ⟨a,ha,b,hb,eq⟩ := h
  exact ⟨a,ha,b,hb,fun i hi => eq i (sub hi)⟩

theorem joint_core (D : I ↪ F) (u v : I → F) {K : Finset I}
    (h : IsCore D u v K) : Joint D u v K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  exact ⟨a,ha,b,hb,fun _ hi => (mem_filter.mp hi).2⟩

theorem joint_iff_core (D : I ↪ F) (u v : I → F) (S : Finset I) :
    Joint D u v S ↔ ∃ K, IsCore D u v K ∧ S ⊆ K := by
  constructor
  · rintro ⟨a,ha,b,hb,eq⟩
    exact ⟨core u v a b,⟨a,ha,b,hb,rfl⟩,fun i hi => mem_filter.mpr ⟨mem_univ _,eq i hi⟩⟩
  · rintro ⟨K,hk,ss⟩
    exact joint_mono D u v (joint_core D u v hk) ss

/-- Full solutions to a nonzero scalar linear combination of the received rows. -/
def plane (u v f : I → F) (a b : F) : Finset I :=
  univ.filter fun i => f i=a*u i+b*v i

def IsPlane (D : I ↪ F) (u v : I → F) (S : Finset I) : Prop :=
  ∃ a b : F, ∃ f ∈ ReedSolomon.code D 2,
    (a ≠ 0 ∨ b ≠ 0) ∧ S=plane u v f a b ∧ ¬Joint D u v S

/-- Every full joint core meeting a plane twice lies in that plane. -/
theorem core_subset_plane (D : I ↪ F) (u v : I → F) {K S : Finset I}
    (hk : IsCore D u v K) (hs : IsPlane D u v S) (h : 2 ≤ (K ∩ S).card) : K ⊆ S := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hk
  obtain ⟨c,d,f,hf,_,rfl,_⟩ := hs
  have eq : c • a+d • b=f := ReedSolomon.eq_of_agree_of_card_le
    ((ReedSolomon.code D 2).add_mem ((ReedSolomon.code D 2).smul_mem c ha)
      ((ReedSolomon.code D 2).smul_mem d hb)) hf h (by
        intro i hi
        obtain ⟨hu,hv⟩ := (mem_filter.mp (mem_inter.mp hi).1).2
        change c*a i+d*b i=f i
        rw [hu,hv]
        exact (mem_filter.mp (mem_inter.mp hi).2).2.symm)
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [← eq]
  change c*a i+d*b i=c*u i+d*v i
  rw [(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2]

private theorem proportional {a b c d : F} (h : a*d-c*b=0)
    (ab : a ≠ 0 ∨ b ≠ 0) (cd : c ≠ 0 ∨ d ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ c=t*a ∧ d=t*b := by
  by_cases ha : a=0
  · have hb : b ≠ 0 := ab.resolve_left (not_not.mpr ha)
    have hc : c=0 := by rw [ha] at h; simpa [hb] using h
    have hd : d ≠ 0 := cd.resolve_left (not_not.mpr hc)
    refine ⟨d/b,div_ne_zero hd hb,?_,?_⟩
    · simp [ha,hc]
    · exact (div_mul_cancel₀ d hb).symm
  · have hc : c ≠ 0 := by
      intro hc
      have hd : d=0 := by simpa [hc,ha] using h
      exact cd.elim (fun hh => hh hc) (fun hh => hh hd)
    refine ⟨c/a,div_ne_zero hc ha,(div_mul_cancel₀ c ha).symm,?_⟩
    field_simp
    linear_combination h

/-- A nonjoint triple determines its full plane uniquely. -/
theorem plane_eq (D : I ↪ F) (u v : I → F) {S T U : Finset I}
    (hs : IsPlane D u v S) (ht : IsPlane D u v T)
    (us : U ⊆ S) (ut : U ⊆ T) (hu : 2 ≤ U.card) (bad : ¬Joint D u v U) : S=T := by
  obtain ⟨a,b,f,hf,ab,rfl,_⟩ := hs
  obtain ⟨c,d,g,hg,cd,rfl,_⟩ := ht
  have det : a*d-c*b=0 := by
    by_contra ne
    apply bad
    let C := ReedSolomon.code D 2
    refine ⟨(a*d-c*b)⁻¹ • (d • f-b • g),
      C.smul_mem _ (C.sub_mem (C.smul_mem d hf) (C.smul_mem b hg)),
      (a*d-c*b)⁻¹ • (a • g-c • f),
      C.smul_mem _ (C.sub_mem (C.smul_mem a hg) (C.smul_mem c hf)),?_⟩
    intro i hi
    have ef := (mem_filter.mp (us hi)).2
    have eg := (mem_filter.mp (ut hi)).2
    constructor
    · change (a*d-c*b)⁻¹*(d*f i-b*g i)=u i
      rw [ef,eg,show d*(a*u i+b*v i)-b*(c*u i+d*v i)=(a*d-c*b)*u i by ring]
      exact inv_mul_cancel_left₀ ne _
    · change (a*d-c*b)⁻¹*(a*g i-c*f i)=v i
      rw [ef,eg,show a*(c*u i+d*v i)-c*(a*u i+b*v i)=(a*d-c*b)*v i by ring]
      exact inv_mul_cancel_left₀ ne _
  obtain ⟨t,tn,ct,dt⟩ := proportional det ab cd
  have eq : g=t • f := ReedSolomon.eq_of_agree_of_card_le hg
    ((ReedSolomon.code D 2).smul_mem t hf) hu (by
      intro i hi
      change g i=t*f i
      rw [(mem_filter.mp (ut hi)).2,(mem_filter.mp (us hi)).2,ct,dt]
      ring)
  ext i
  simp only [plane,mem_filter,mem_univ,true_and]
  rw [eq,Pi.smul_apply,smul_eq_mul,ct,dt]
  rw [show t*a*u i+t*b*v i=t*(a*u i+b*v i) by ring]
  exact ⟨fun h => congrArg (t * ·) h, fun h => mul_left_cancel₀ tn h⟩

/-- Two distinct full cores have a nonjoint union. -/
theorem core_union_bad (D : I ↪ F) (u v : I → F) {K H : Finset I}
    (hk : IsCore D u v K) (hh : IsCore D u v H)
    (ck : 2 ≤ K.card) (ch : 2 ≤ H.card) (ne : K ≠ H) : ¬Joint D u v (K ∪ H) := by
  rintro hj
  obtain ⟨M,hm,sub⟩ := (joint_iff_core D u v _).mp hj
  have km : K ⊆ M := subset_union_left.trans sub
  have hm' : H ⊆ M := subset_union_right.trans sub
  have ke := core_eq D u v hk hm (by rw [inter_eq_left.mpr km]; exact ck)
  have he := core_eq D u v hh hm (by rw [inter_eq_left.mpr hm']; exact ch)
  exact ne (ke.trans he.symm)

/-- Intersecting distinct full cores span an actual nonjoint full plane. -/
theorem core_pair_plane (D : I ↪ F) (u v : I → F) {K H : Finset I}
    (hk : IsCore D u v K) (hh : IsCore D u v H)
    (ck : 2 ≤ K.card) (ch : 2 ≤ H.card) (ne : K ≠ H)
    (meet : (K ∩ H).Nonempty) : ∃ S, IsPlane D u v S ∧ K ∪ H ⊆ S := by
  obtain ⟨i,hi⟩ := meet
  have off : ∃ j ∈ H, j ∉ K := by
    by_contra! sub
    apply ne
    exact (core_eq D u v hh hk (by rw [inter_eq_left.mpr sub]; exact ch)).symm
  obtain ⟨j,hj,jk⟩ := off
  obtain ⟨a,ha,b,hb,ek⟩ := hk
  obtain ⟨c,hc,d,hd,eh⟩ := hh
  let A := b j-d j
  let B := c j-a j
  have nonzero : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! both
    apply jk
    rw [ek]
    apply mem_filter.mpr
    have ej := (mem_filter.mp (eh ▸ hj)).2
    dsimp [A,B] at both
    exact ⟨mem_univ _,by linear_combination ej.1-both.2,
      by linear_combination ej.2+both.1⟩
  let f := A • a+B • b
  have hf : f ∈ ReedSolomon.code D 2 :=
    (ReedSolomon.code D 2).add_mem ((ReedSolomon.code D 2).smul_mem A ha)
      ((ReedSolomon.code D 2).smul_mem B hb)
  have fg : f=A • c+B • d := by
    apply ReedSolomon.eq_of_agree_of_card_le hf
      ((ReedSolomon.code D 2).add_mem ((ReedSolomon.code D 2).smul_mem A hc)
        ((ReedSolomon.code D 2).smul_mem B hd)) (T := {i,j})
    · have ij : i ≠ j := fun eq => jk (eq ▸ (mem_inter.mp hi).1)
      simp [ij]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · have ei := (mem_filter.mp (ek ▸ (mem_inter.mp hi).1)).2
        have ei' := (mem_filter.mp (eh ▸ (mem_inter.mp hi).2)).2
        change A*a x+B*b x=A*c x+B*d x
        rw [ei.1,ei.2,ei'.1,ei'.2]
      · have eq : x=j := mem_singleton.mp hx
        subst x
        change (b j-d j)*a j+(c j-a j)*b j=(b j-d j)*c j+(c j-a j)*d j
        ring
  let S := plane u v f A B
  have sub : K ∪ H ⊆ S := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with hK | hH
    · have ex := (mem_filter.mp (ek ▸ hK)).2
      change A*a x+B*b x=A*u x+B*v x
      rw [ex.1,ex.2]
    · have ex := (mem_filter.mp (eh ▸ hH)).2
      rw [fg]
      change A*c x+B*d x=A*u x+B*v x
      rw [ex.1,ex.2]
  refine ⟨S,⟨A,B,f,hf,nonzero,rfl,?_⟩,sub⟩
  exact fun joint => core_union_bad D u v ⟨a,ha,b,hb,ek⟩ ⟨c,hc,d,hd,eh⟩ ck ch ne
    (joint_mono D u v joint sub)

/-- On a finite fold, nonjointness is exactly the direction obstruction. -/
theorem joint_iff_fits (D : I ↪ F) (u v : I → F) {z : F} {f : I → F}
    (hf : f ∈ ReedSolomon.code D 2) {S : Finset I} (sub : S ⊆ hits u v z f) :
    Joint D u v S ↔ Fits D v S := by
  constructor
  · rintro ⟨a,ha,b,hb,eq⟩
    exact ⟨b,hb,fun i hi => (eq i hi).2⟩
  · rintro ⟨b,hb,eq⟩
    refine ⟨f-z • b,(ReedSolomon.code D 2).sub_mem hf
      ((ReedSolomon.code D 2).smul_mem z hb),b,hb,fun i hi => ⟨?_,eq i hi⟩⟩
    change f i-z*b i=u i
    rw [eq i hi,(mem_filter.mp (sub hi)).2]
    ring

/-- Every full plane can be normalized in one of two affine charts. -/
theorem plane_charts (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) :
    (∃ z f, f ∈ ReedSolomon.code D 2 ∧ S=hits u v z f) ∨
    (∃ f, f ∈ ReedSolomon.code D 2 ∧ S=hits v u 0 f) := by
  obtain ⟨a,b,f,hf,ab,rfl,_⟩ := hs
  by_cases ha : a=0
  · have hb : b ≠ 0 := ab.resolve_left (not_not.mpr ha)
    right
    refine ⟨b⁻¹ • f,(ReedSolomon.code D 2).smul_mem _ hf,?_⟩
    ext i
    simp only [plane,hits,mem_filter,mem_univ,true_and,Pi.smul_apply,smul_eq_mul,ha,
      zero_mul,zero_add,add_zero]
    constructor
    · intro h
      rw [h,inv_mul_cancel_left₀ hb]
    · intro h
      calc
        f i = b*(b⁻¹*f i) := (mul_inv_cancel_left₀ hb _).symm
        _ = b*v i := by rw [h]
  · left
    refine ⟨a⁻¹*b,a⁻¹ • f,(ReedSolomon.code D 2).smul_mem _ hf,?_⟩
    ext i
    simp only [plane,hits,mem_filter,mem_univ,true_and,Pi.smul_apply,smul_eq_mul]
    constructor
    · intro h
      rw [h,mul_add,inv_mul_cancel_left₀ ha]
      ring
    · intro h
      calc
        f i = a*(a⁻¹*f i) := (mul_inv_cancel_left₀ ha _).symm
        _ = a*u i+b*v i := by rw [h]; field_simp

open Classical in
/-- The number of nonjoint triples in a full plane. -/
noncomputable def triples (D : I ↪ F) (u v : I → F) (S : Finset I) : Finset (Finset I) :=
  (S.powersetCard 3).filter fun T => ¬Joint D u v T

/-- Every nonjoint full plane has the ordinary detecting-circuit density. -/
theorem plane_density (D : I ↪ F) (u v : I → F) {S : Finset I}
    (hs : IsPlane D u v S) (pos : S.Nonempty) :
    (S.card-1).choose 2 ≤ (triples D u v S).card := by
  classical
  have bad : ¬Joint D u v S := by obtain ⟨_,_,_,_,_,_,h⟩ := hs; exact h
  have one (u v : I → F) {z : F} {f : I → F}
      (hf : f ∈ ReedSolomon.code D 2) (eq : S=hits u v z f)
      (bad : ¬Joint D u v S) :
      (S.card-1).choose 2 ≤ (triples D u v S).card := by
    have nb : ¬Fits D v S := fun h => bad ((joint_iff_fits D u v hf eq.subset).mpr h)
    have den := CircuitDensity.detecting_density (ReedSolomon.code D 2 : Set (I → F)) v S 2
      (fun _ hc _ hd _ hcard hag => ReedSolomon.eq_of_agree_of_card_le hc hd hcard hag) pos nb
    have seteq : triples D u v S = (S.powersetCard 3).filter fun T => ¬Fits D v T := by
      apply filter_congr
      intro T ht
      exact not_congr (joint_iff_fits D u v hf ((mem_powersetCard.mp ht).1.trans eq.subset))
    rwa [seteq]
  rcases plane_charts D u v hs with ⟨z,f,hf,eq⟩ | ⟨f,hf,eq⟩
  · exact one u v hf eq bad
  · have symm (T : Finset I) : Joint D u v T ↔ Joint D v u T := by
      constructor <;> rintro ⟨a,ha,b,hb,h⟩ <;> exact ⟨b,hb,a,ha,fun i hi => (h i hi).symm⟩
    have den := one v u hf eq (fun h => bad ((symm S).mpr h))
    have teq : triples D v u S=triples D u v S := by
      apply filter_congr
      intro T _
      exact not_congr (symm T).symm
    rwa [teq] at den

#print axioms core_subset_plane
#print axioms plane_eq
#print axioms core_pair_plane
#print axioms plane_density
end ProximityGap.AffineFullPlanes
