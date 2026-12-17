/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound
/-! # The Fano obstruction derived on actual received rows

This module extracts the seven-point Steiner configuration from full cores,
proves its scalar collinearities using Reed–Solomon membership, and derives
joint interpolation in characteristic different from two. The projective
triangle identity is the algebraic argument of FanoMaskRigidity; no incidence
classification or characteristic transfer is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ProximityGap.AffineFanoRowsKernel
variable {F : Type} [Field F]
private theorem triangle_obstruction (h2 : (2 : F) ≠ 0)
    (a b c d e f x y z : F) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hx : x ≠ 0)
    (hxy : a*y=b*x) (hxz : c*z=d*x) (hyz : e*z=f*y)
    (hline : a*d*e+b*c*f=0) : False := by
  have heq : (a*d*e-b*c*f)*x=0 := by
    linear_combination c*f*hxy-a*e*hxz+a*c*hyz
  have hz := (mul_eq_zero.mp heq).resolve_right hx
  have : (2:F)*b*c*f=0 := by linear_combination hline-hz
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hb) hc) hf) this

/-- The seven Fano lines force a normalized affine row to vanish in odd characteristic. -/
theorem normalized_fano (h2 : (2:F) ≠ 0) (a b c d e f g t q r s : F)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (_ea : e ≠ a) (ce : c ≠ e) (fb : f ≠ b) (gc : g ≠ c)
    (ace : (c-a)*q=(e-a)*t)
    (bcf : (c-b)*r=(f-b)*t)
    (afg : (f-a)*s=(g-a)*r)
    (beg : (e-b)*s=(g-b)*q)
    (cdg : (c-d)*s=(g-d)*t)
    (def' : (e-d)*r=(f-d)*q) : t=0 := by
  by_contra tn
  let A := t*(d-b)
  let B := t*(a-d)
  let C := t*(e-b)+(b-c)*q
  let D := (a-b)*q
  let E := t*(a-f)+(c-a)*r
  let G := (a-b)*r
  let X := t*(g-b)+(b-c)*s
  let Y := t*(a-g)+(c-a)*s
  let Z := (a-b)*s
  have rn : r ≠ 0 := by
    intro rz
    have hz : (f-b)*t=0 := by simpa [rz] using bcf.symm
    exact (mul_ne_zero (sub_ne_zero.mpr fb) tn) hz
  have cn : C ≠ 0 := by
    intro cz
    have hz : t*(a-b)*(c-e)=0 := by
      calc
        t*(a-b)*(c-e) = C*(c-a) := by dsimp [C]; linear_combination (c-b)*ace
        _ = 0 := by rw [cz,zero_mul]
    exact (mul_ne_zero (mul_ne_zero tn (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr ce)) hz
  have xn : X ≠ 0 := by
    intro xz
    have hz : t*(b-d)*(g-c)=0 := by
      calc
        t*(b-d)*(g-c) = X*(c-d) := by dsimp [X]; linear_combination (c-b)*cdg
        _ = 0 := by rw [xz,zero_mul]
    exact (mul_ne_zero (mul_ne_zero tn (sub_ne_zero.mpr bd)) (sub_ne_zero.mpr gc)) hz
  apply triangle_obstruction h2 A B C D E G X Y Z
    (mul_ne_zero tn (sub_ne_zero.mpr ad)) cn
    (mul_ne_zero (sub_ne_zero.mpr ab) rn) xn
  · dsimp [A,B,X,Y]
    linear_combination t*(a-b)*cdg
  · dsimp [C,D,X,Z]
    linear_combination t*(a-b)*beg
  · dsimp [E,G,Y,Z]
    linear_combination -t*(a-b)*afg
  · dsimp [A,B,C,D,E,G]
    linear_combination t*(d-b)*(a-b)*r*ace-t*(a-d)*(a-b)*q*bcf+(a-b)^2*t^2*def'

open Finset
variable [DecidableEq F]

/-- Scalar collinearity on three evaluation sites. -/
def OnLine (x y : Fin 7 → F) (i j k : Fin 7) : Prop :=
  (x j-x i)*(y k-y i)=(x k-x i)*(y j-y i)

omit [DecidableEq F] in
/-- Seven Fano collinearities force all scalar values onto one affine line. -/
theorem fano_affine (h2 : (2:F) ≠ 0) (x y : Fin 7 → F)
    (inj : Function.Injective x)
    (h013 : OnLine x y 0 1 3) (h024 : OnLine x y 0 2 4)
    (h125 : OnLine x y 1 2 5) (h056 : OnLine x y 0 5 6)
    (h146 : OnLine x y 1 4 6) (h236 : OnLine x y 2 3 6)
    (h345 : OnLine x y 3 4 5) :
    ∃ a b : F, ∀ i, y i=a+b*x i := by
  let b := (y 1-y 0)/(x 1-x 0)
  let a := y 0-b*x 0
  let z (i : Fin 7) := y i-(a+b*x i)
  have ne (i j : Fin 7) (h : i ≠ j) : x i ≠ x j := fun e => h (inj e)
  have ab : x 1-x 0 ≠ 0 := sub_ne_zero.mpr (ne 1 0 (by decide))
  have z0 : z 0=0 := by dsimp [z,a]; ring
  have z1 : z 1=0 := by dsimp [z,a,b]; field_simp; ring
  have trans (i j k : Fin 7) (h : OnLine x y i j k) : OnLine x z i j k := by
    dsimp [OnLine,z] at *
    linear_combination h
  have z3 : z 3=0 := by
    have h := trans 0 1 3 h013
    dsimp [OnLine] at h
    simp only [z0,z1,sub_zero,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ab
  have h2z : z 2=0 := by
    apply normalized_fano h2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
      (z 2) (z 4) (z 5) (z 6)
      (ne 0 1 (by decide)) (ne 0 3 (by decide)) (ne 1 3 (by decide))
      (ne 4 0 (by decide)) (ne 2 4 (by decide)) (ne 5 1 (by decide))
      (ne 6 2 (by decide))
    · simpa [OnLine,z0] using trans 0 2 4 h024
    · simpa [OnLine,z1] using trans 1 2 5 h125
    · simpa [OnLine,z0] using trans 0 5 6 h056
    · simpa [OnLine,z1] using trans 1 4 6 h146
    · have h := trans 2 3 6 h236
      dsimp [OnLine] at h
      rw [z3] at h
      linear_combination -h
    · simpa [OnLine,z3] using trans 3 4 5 h345
  have z4 : z 4=0 := by
    have h := trans 0 2 4 h024
    simp only [OnLine,z0,h2z,sub_zero,sub_self,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ne 2 0 (by decide)))
  have z5 : z 5=0 := by
    have h := trans 1 2 5 h125
    simp only [OnLine,z1,h2z,sub_zero,sub_self,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ne 2 1 (by decide)))
  have z6 : z 6=0 := by
    have h := trans 0 5 6 h056
    simp only [OnLine,z0,z5,sub_zero,sub_self,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ne 5 0 (by decide)))
  refine ⟨a,b,fun i => ?_⟩
  have hz : z i=0 := by fin_cases i <;> assumption
  exact sub_eq_zero.mp hz

/-- Completion of the seven-point Steiner incidence pattern. -/
theorem steiner_completion (J : Finset (Fin 7) → Prop)
    (pair : ∀ i j : Fin 7, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ J {i,j,k})
    (unique : ∀ A B, J A → J B → 2 ≤ (A ∩ B).card → A=B)
    (h013 : J {0,1,3}) (h024 : J {0,2,4}) (h125 : J {1,2,5}) :
    J {0,5,6} ∧ J {1,4,6} ∧ J {2,3,6} ∧ J {3,4,5} := by
  have bad (A B : Finset (Fin 7)) (ha : J A) (hb : J B)
      (overlap : 2 ≤ (A ∩ B).card) (ne : A ≠ B) : False := ne (unique A B ha hb overlap)
  have h056 : J {0,5,6} := by
    obtain ⟨k,ki,kj,hk⟩ := pair 0 5 (by decide)
    fin_cases k
    all_goals first
    | exact hk
    | exact (ki rfl).elim
    | exact (kj rfl).elim
    | exact (bad _ _ hk h013 (by decide) (by decide)).elim
    | exact (bad _ _ hk h024 (by decide) (by decide)).elim
  have h146 : J {1,4,6} := by
    obtain ⟨k,ki,kj,hk⟩ := pair 1 4 (by decide)
    fin_cases k
    all_goals first
    | exact hk
    | exact (ki rfl).elim
    | exact (kj rfl).elim
    | exact (bad _ _ hk h013 (by decide) (by decide)).elim
    | exact (bad _ _ hk h024 (by decide) (by decide)).elim
    | exact (bad _ _ hk h125 (by decide) (by decide)).elim
  have h236 : J {2,3,6} := by
    obtain ⟨k,ki,kj,hk⟩ := pair 2 3 (by decide)
    fin_cases k
    all_goals first
    | exact hk
    | exact (ki rfl).elim
    | exact (kj rfl).elim
    | exact (bad _ _ hk h013 (by decide) (by decide)).elim
    | exact (bad _ _ hk h024 (by decide) (by decide)).elim
    | exact (bad _ _ hk h125 (by decide) (by decide)).elim
  have h345 : J {3,4,5} := by
    obtain ⟨k,ki,kj,hk⟩ := pair 3 4 (by decide)
    fin_cases k
    all_goals first
    | exact hk
    | exact (ki rfl).elim
    | exact (kj rfl).elim
    | exact (bad _ _ hk h013 (by decide) (by decide)).elim
    | exact (bad _ _ hk h024 (by decide) (by decide)).elim
    | exact (bad _ _ hk h146 (by decide) (by decide)).elim
  exact ⟨h056,h146,h236,h345⟩

open AffineCoreExclusion AffineFullPlanes
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq F] [Fintype I] [DecidableEq I] in
theorem code_affine (D : I ↪ F) (w : I → F) (hw : w ∈ ReedSolomon.code D 2) :
    ∃ a b : F, ∀ i, w i=a+b*D i := by
  obtain ⟨p,hp,he⟩ := ReedSolomon.mem_code_iff_eval_of_ne_zero.mp hw
  have hp1 : p.natDegree ≤ 1 := by omega
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp1] at he
  refine ⟨p.coeff 0,p.coeff 1,fun i => ?_⟩
  simpa [add_comm] using (he i).symm

omit [DecidableEq F] [Fintype I] [DecidableEq I] in
theorem affine_code (D : I ↪ F) (a b : F) : (fun i => a+b*D i) ∈ ReedSolomon.code D 2 := by
  apply ReedSolomon.mem_code_of_polynomial_of_degree_lt_of_eval
    (Polynomial.C b*Polynomial.X+Polynomial.C a)
  · exact (Polynomial.degree_add_le_of_degree_le (Polynomial.degree_C_mul_X_le b)
      (Polynomial.degree_C_le.trans (by norm_num))).trans_lt (by norm_num)
  · intro i
    simp [add_comm]

omit [DecidableEq F] [Fintype I] in
theorem joint_collinearity (D : I ↪ F) (u v : I → F) (f : Fin 7 → I)
    (i j k : Fin 7) (h : Joint D u v (({i,j,k} : Finset (Fin 7)).image f)) :
    OnLine (D ∘ f) (u ∘ f) i j k ∧ OnLine (D ∘ f) (v ∘ f) i j k := by
  obtain ⟨a,ha,b,hb,eq⟩ := h
  obtain ⟨a0,a1,ea⟩ := code_affine D a ha
  obtain ⟨b0,b1,eb⟩ := code_affine D b hb
  have ei := eq (f i) (mem_image.mpr ⟨i,by simp,rfl⟩)
  have ej := eq (f j) (mem_image.mpr ⟨j,by simp,rfl⟩)
  have ek := eq (f k) (mem_image.mpr ⟨k,by simp,rfl⟩)
  dsimp [OnLine,Function.comp_def]
  rw [← ei.1,← ej.1,← ek.1,← ei.2,← ej.2,← ek.2,ea,ea,ea,eb,eb,eb]
  constructor <;> ring

omit [DecidableEq F] [Fintype I] in
/-- Actual received rows with canonical Fano triples are jointly affine. -/
theorem fano_joint (h2 : (2:F) ≠ 0) (D : I ↪ F) (u v : I → F)
    (f : Fin 7 → I) (inj : Function.Injective f)
    (h013 : Joint D u v (({0,1,3} : Finset (Fin 7)).image f)) (h024 : Joint D u v (({0,2,4} : Finset (Fin 7)).image f))
    (h125 : Joint D u v (({1,2,5} : Finset (Fin 7)).image f)) (h056 : Joint D u v (({0,5,6} : Finset (Fin 7)).image f))
    (h146 : Joint D u v (({1,4,6} : Finset (Fin 7)).image f)) (h236 : Joint D u v (({2,3,6} : Finset (Fin 7)).image f))
    (h345 : Joint D u v (({3,4,5} : Finset (Fin 7)).image f)) : Joint D u v (univ.image f) := by
  have h013' := joint_collinearity D u v f 0 1 3 h013
  have h024' := joint_collinearity D u v f 0 2 4 h024
  have h125' := joint_collinearity D u v f 1 2 5 h125
  have h056' := joint_collinearity D u v f 0 5 6 h056
  have h146' := joint_collinearity D u v f 1 4 6 h146
  have h236' := joint_collinearity D u v f 2 3 6 h236
  have h345' := joint_collinearity D u v f 3 4 5 h345
  obtain ⟨a,b,eq⟩ := fano_affine h2 (D ∘ f) (u ∘ f) (D.injective.comp inj)
    h013'.1 h024'.1 h125'.1 h056'.1 h146'.1 h236'.1 h345'.1
  obtain ⟨c,d,eq'⟩ := fano_affine h2 (D ∘ f) (v ∘ f) (D.injective.comp inj)
    h013'.2 h024'.2 h125'.2 h056'.2 h146'.2 h236'.2 h345'.2
  refine ⟨_,affine_code D a b,_,affine_code D c d,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨(eq j).symm,(eq' j).symm⟩

/-- A full three-core is determined by two of its received sites. -/
theorem core_eq_pair (D : I ↪ F) (u v : I → F) {K H : Finset I}
    (hk : IsCore D u v K) (hh : IsCore D u v H) {a b : I} (ab : a ≠ b)
    (ak : a ∈ K) (bk : b ∈ K) (ah : a ∈ H) (bh : b ∈ H) : K=H := by
  apply core_eq D u v hk hh
  have sub : {a,b} ⊆ K ∩ H := by simp [insert_subset_iff,ak,bk,ah,bh]
  simpa [ab] using card_le_card sub

omit [Fintype I] in
/-- The third site on a three-element core through a prescribed pair. -/
theorem third_site {K : Finset I} (ck : K.card=3) {a b : I} (ab : a ≠ b)
    (ha : a ∈ K) (hb : b ∈ K) : ∃ c, c ≠ a ∧ c ≠ b ∧ K={a,b,c} := by
  have sub : {a,b} ⊆ K := by simp [insert_subset_iff,ha,hb]
  have cc : (K \ {a,b}).card=1 := by rw [card_sdiff_of_subset sub,ck]; simp [ab]
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < (K \ {a,b}).card)
  have ca : c ≠ a := by intro eq; exact (mem_sdiff.mp hc).2 (by simp [eq])
  have cb : c ≠ b := by have := (mem_sdiff.mp hc).2; simp_all
  refine ⟨c,ca,cb,?_⟩
  exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,ha,hb,(mem_sdiff.mp hc).1])
    (by simp [ab,ca.symm,cb.symm,ck])).symm

/-- Seven full three-cores on seven sites cover every pair exactly once. -/
theorem seven_pair_cover (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (cs : S.card=7) (cl : L.card=7)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=3)
    (inside : ∀ K ∈ L, K ⊆ S) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ K ∈ L, a ∈ K ∧ b ∈ K := by
  classical
  let U := L.biUnion fun K => K.powersetCard 2
  have dis : (↑L : Set (Finset I)).PairwiseDisjoint (fun K => K.powersetCard 2) := by
    intro K hk H hh ne
    apply disjoint_left.mpr
    intro T ht ht'
    apply ne
    apply core_eq D u v (hc K hk) (hc H hh)
    have h := card_le_card (subset_inter (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht').1)
    rwa [(mem_powersetCard.mp ht).2] at h
  have uc : U.card=21 := by
    rw [card_biUnion dis]
    have each (K : Finset I) (hk : K ∈ L) : (K.powersetCard 2).card=3 := by
      rw [card_powersetCard,sz K hk]; decide
    rw [sum_congr rfl each]
    simp [cl]
  have us : U ⊆ S.powersetCard 2 := by
    intro T ht
    obtain ⟨K,hk,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (inside K hk),(mem_powersetCard.mp ht).2⟩
  have eq : U=S.powersetCard 2 := eq_of_subset_of_card_le us (by rw [uc,card_powersetCard,cs]; decide)
  intro a ha b hb ab
  have mem : {a,b} ∈ U := by rw [eq]; exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,ha,hb],by simp [ab]⟩
  obtain ⟨K,hk,hp⟩ := mem_biUnion.mp mem
  exact ⟨K,hk,(mem_powersetCard.mp hp).1 (by simp),(mem_powersetCard.mp hp).1 (by simp)⟩

/-- Seven full three-cores in a nonjoint seven-site plane are impossible in odd characteristic. -/
theorem seven_cores_joint (h2 : (2:F) ≠ 0) (D : I ↪ F) (u v : I → F)
    (S : Finset I) (L : Finset (Finset I)) (cs : S.card=7) (cl : L.card=7)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=3)
    (inside : ∀ K ∈ L, K ⊆ S) : Joint D u v S := by
  classical
  have pair := seven_pair_cover D u v S L cs cl hc sz inside
  obtain ⟨K,hk⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨a,b,d,ab,ad,bd,kdef⟩ := card_eq_three.mp (sz K hk)
  have ak : a ∈ K := by simp [kdef]
  have bk : b ∈ K := by simp [kdef]
  have dk : d ∈ K := by simp [kdef]
  have off : ∃ c ∈ S, c ∉ K := by
    by_contra! h
    have hh := card_le_card h
    rw [cs,sz K hk] at hh
    omega
  obtain ⟨c,cs',ck⟩ := off
  have ca : c ≠ a := fun e => ck (e ▸ ak)
  have cb : c ≠ b := fun e => ck (e ▸ bk)
  have cd : c ≠ d := fun e => ck (e ▸ dk)
  obtain ⟨A,hA,aA,cA⟩ := pair a (inside K hk ak) c cs' ca.symm
  obtain ⟨e,ea,ec,Adef⟩ := third_site (sz A hA) ca.symm aA cA
  have eA : e ∈ A := by simp [Adef]
  have ek : e ∉ K := by
    intro ek
    have eq := core_eq_pair D u v (hc A hA) (hc K hk) ea.symm aA eA ak ek
    exact ck (eq ▸ cA)
  have eb : e ≠ b := fun eq => ek (eq ▸ bk)
  have ed : e ≠ d := fun eq => ek (eq ▸ dk)
  obtain ⟨B,hB,bB,cB⟩ := pair b (inside K hk bk) c cs' cb.symm
  obtain ⟨f,fb,fc,Bdef⟩ := third_site (sz B hB) cb.symm bB cB
  have fB : f ∈ B := by simp [Bdef]
  have fk : f ∉ K := by
    intro fk
    have eq := core_eq_pair D u v (hc B hB) (hc K hk) fb.symm bB fB bk fk
    exact ck (eq ▸ cB)
  have fa : f ≠ a := fun eq => fk (eq ▸ ak)
  have fd : f ≠ d := fun eq => fk (eq ▸ dk)
  have fe : f ≠ e := by
    intro fe
    have eq := core_eq_pair D u v (hc A hA) (hc B hB) ec.symm cA eA cB (fe ▸ fB)
    have bA : b ∈ A := eq.symm ▸ bB
    have eq' := core_eq_pair D u v (hc A hA) (hc K hk) ab aA bA ak bk
    exact ck (eq' ▸ cA)
  have gex : ∃ g ∈ S, g ∉ ({a,b,c,d,e,f} : Finset I) := by
    by_contra! h
    have hh := card_le_card h
    rw [cs] at hh
    simp [ab,ad,bd,ca.symm,cb.symm,cd,ea.symm,ec.symm,eb.symm,ed.symm,
      fa.symm,fb.symm,fc.symm,fd.symm,fe.symm] at hh
  obtain ⟨g,gs,gn⟩ := gex
  have gne : g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ g ≠ d ∧ g ≠ e ∧ g ≠ f := by simpa using gn
  let idx : Fin 7 → I := ![a,b,c,d,e,f,g]
  have inj : Function.Injective idx := by
    intro i j he
    fin_cases i <;> fin_cases j <;> dsimp [idx] at he
    all_goals first
    | rfl
    | exact (ab he).elim
    | exact (ab he.symm).elim
    | exact (ad he).elim
    | exact (ad he.symm).elim
    | exact (bd he).elim
    | exact (bd he.symm).elim
    | exact (ca he).elim
    | exact (ca he.symm).elim
    | exact (cb he).elim
    | exact (cb he.symm).elim
    | exact (cd he).elim
    | exact (cd he.symm).elim
    | exact (ea he).elim
    | exact (ea he.symm).elim
    | exact (ec he).elim
    | exact (ec he.symm).elim
    | exact (eb he).elim
    | exact (eb he.symm).elim
    | exact (ed he).elim
    | exact (ed he.symm).elim
    | exact (fa he).elim
    | exact (fa he.symm).elim
    | exact (fb he).elim
    | exact (fb he.symm).elim
    | exact (fc he).elim
    | exact (fc he.symm).elim
    | exact (fd he).elim
    | exact (fd he.symm).elim
    | exact (fe he).elim
    | exact (fe he.symm).elim
    | exact (gne.1 he).elim
    | exact (gne.1 he.symm).elim
    | exact (gne.2.1 he).elim
    | exact (gne.2.1 he.symm).elim
    | exact (gne.2.2.1 he).elim
    | exact (gne.2.2.1 he.symm).elim
    | exact (gne.2.2.2.1 he).elim
    | exact (gne.2.2.2.1 he.symm).elim
    | exact (gne.2.2.2.2.1 he).elim
    | exact (gne.2.2.2.2.1 he.symm).elim
    | exact (gne.2.2.2.2.2 he).elim
    | exact (gne.2.2.2.2.2 he.symm).elim
  have mem (i : Fin 7) : idx i ∈ S := by
    fin_cases i <;> simp only [idx]
    · exact inside K hk ak
    · exact inside K hk bk
    · exact cs'
    · exact inside K hk dk
    · exact inside A hA eA
    · exact inside B hB fB
    · exact gs
  have image : univ.image idx=S := eq_of_subset_of_card_le
    (by intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact mem j)
    (by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,cs])
  let J (T : Finset (Fin 7)) : Prop := ∃ H ∈ L, T.image idx=H
  have pair' (i j : Fin 7) (ij : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j ∧ J {i,j,k} := by
    obtain ⟨H,hH,iH,jH⟩ := pair (idx i) (mem i) (idx j) (mem j) (fun e => ij (inj e))
    obtain ⟨x,xi,xj,eqH⟩ := third_site (sz H hH) (fun e => ij (inj e)) iH jH
    have xs : x ∈ S := inside H hH (by simp [eqH])
    rw [← image] at xs
    obtain ⟨k,_,kx⟩ := mem_image.mp xs
    refine ⟨k,(fun e => xi (by rw [← kx,e])),(fun e => xj (by rw [← kx,e])),H,hH,?_⟩
    simp [eqH,kx]
  have unique (U V : Finset (Fin 7)) (hU : J U) (hV : J V)
      (two : 2 ≤ (U ∩ V).card) : U=V := by
    obtain ⟨H,hH,he⟩ := hU
    obtain ⟨T,hT,te⟩ := hV
    have ht : H=T := by
      apply core_eq D u v (hc H hH) (hc T hT)
      have sub : (U ∩ V).image idx ⊆ H ∩ T := by
        rw [← he,← te]
        exact image_inter_subset _ _ _
      have hh := card_le_card sub
      rw [card_image_of_injective _ inj] at hh
      omega
    exact (image_injective inj) (he.trans (ht.trans te.symm))
  have h013 : J {0,1,3} := ⟨K,hk,by simp [idx,kdef]⟩
  have h024 : J {0,2,4} := ⟨A,hA,by simp [idx,Adef]⟩
  have h125 : J {1,2,5} := ⟨B,hB,by simp [idx,Bdef]⟩
  obtain ⟨h056,h146,h236,h345⟩ := steiner_completion J pair' unique h013 h024 h125
  have joint (T : Finset (Fin 7)) (ht : J T) : Joint D u v (T.image idx) := by
    obtain ⟨H,hH,he⟩ := ht
    exact he.symm ▸ joint_core D u v (hc H hH)
  rw [← image]
  exact fano_joint h2 D u v idx inj (joint _ h013) (joint _ h024) (joint _ h125)
    (joint _ h056) (joint _ h146) (joint _ h236) (joint _ h345)

#print axioms seven_cores_joint
#print axioms fano_joint
#print axioms steiner_completion
#print axioms fano_affine
end ProximityGap.AffineFanoRowsKernel
