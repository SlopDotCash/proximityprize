/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The four-direction obstruction for ten affine sites

The affine core of the fourteen-site
four-line exclusion. All characteristic assumptions are explicit.
-/

set_option autoImplicit false

namespace ProximityGap.AffineFourDirections

variable {F : Type*} [Field F] [DecidableEq F]

/-- Two distinct ordered pairs realizing the same nonzero difference. -/
def RepeatedDifference (S : Finset F) (d : F) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ e ∈ S,
    a - b = d ∧ c - e = d ∧ a ≠ c

/-- A repeated nonzero difference in a three-element set makes it a
three-term arithmetic progression (in either orientation). -/
theorem repeated_difference_progression (S : Finset F) (hS : S.card = 3)
    (d : F) (hd : d ≠ 0) (h2 : (2 : F) ≠ 0)
    (h : RepeatedDifference S d) :
    ∃ a : F, S = {a, a + d, a + 2*d} := by
  classical
  rcases h with ⟨a, ha, b, hb, c, hc, e, he, hab, hce, hac⟩
  have hab' : a ≠ b := by intro h; apply hd; linear_combination -hab + h
  have hce' : c ≠ e := by intro h; apply hd; linear_combination -hce + h
  have hbe : b ≠ e := by intro h; apply hac; linear_combination hab - hce + h
  by_cases hea : e = a
  · have hbval : a = b+d := by linear_combination hab
    have hcval : c = b+2*d := by linear_combination hab + hce + hea
    have hbc : b ≠ c := by
      intro hbc
      have hz : 2*d = 0 := by linear_combination -hab - hce - hea - hbc
      exact (mul_ne_zero h2 hd) hz
    have ht : ({b,a,c} : Finset F) = S := Finset.eq_of_subset_of_card_le
      (by simp_all [Finset.insert_subset_iff]) (by simp_all [ne_comm])
    exact ⟨b, by rw [← ht, hbval, hcval]⟩
  · have ht : ({a,b,e} : Finset F) = S := Finset.eq_of_subset_of_card_le
      (by simp_all [Finset.insert_subset_iff]) (by simp_all [ne_comm])
    have hc_mem : c ∈ ({a,b,e} : Finset F) := by rw [ht]; exact hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
    rcases hc_mem with hca | hcb | hce0
    · exact (hac hca.symm).elim
    · have hbval : b = e+d := by linear_combination hce - hcb
      have haval : a = e+2*d := by linear_combination hab + hce - hcb
      exact ⟨e, by rw [← ht, hbval, haval]; ext x; simp; tauto⟩
    · exact (hce' hce0).elim

/-- The only repeated nonzero differences of a three-term progression
are the step and its negative; characteristic two is excluded. -/
theorem progression_repeated_difference (a d e : F) (hd : d ≠ 0)
    (he : e ≠ 0) (h2 : (2 : F) ≠ 0)
    (h : RepeatedDifference {a,a+d,a+2*d} e) : e = d ∨ e = -d := by
  rcases h with ⟨w, hw, x, hx, y, hy, z, hz, hwx, hyz, hwy⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw hx hy hz
  have h4 : (4 : F) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1; ring
  rcases hw with rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact (hwy rfl).elim
    | left; linear_combination -hwx
    | right; linear_combination -hwx
    | left; linear_combination -hyz
    | right; linear_combination -hyz
    | exfalso; apply he; linear_combination -hwx
    | exfalso; apply he; linear_combination -hyz
    | exfalso; apply mul_ne_zero h4 hd; linear_combination hwx - hyz
    | exfalso; apply mul_ne_zero h4 hd; linear_combination hyz - hwx

/-- All nonzero repeated differences of a triple are opposite or equal. -/
theorem repeated_differences_equal_or_neg (S : Finset F) (hS : S.card = 3)
    (d e : F) (hd : d ≠ 0) (he : e ≠ 0) (h2 : (2 : F) ≠ 0)
    (h : RepeatedDifference S d) (h' : RepeatedDifference S e) :
    e = d ∨ e = -d := by
  obtain ⟨a, rfl⟩ := repeated_difference_progression S hS d hd h2 h
  exact progression_repeated_difference a d e hd he h2 h'

omit [Field F] in
/-- Eight occupied cells of a three by three grid contain two complete rows. -/
theorem two_full_rows (S : Finset (F × F)) (X Y : Finset F)
    (hX : X.card = 3) (hY : Y.card = 3)
    (hgrid : 8 ≤ (S ∩ X ×ˢ Y).card) :
    ∃ y ∈ Y, ∃ z ∈ Y, y ≠ z ∧
      (∀ x ∈ X, (x,y) ∈ S) ∧ (∀ x ∈ X, (x,z) ∈ S) := by
  classical
  let missing := X ×ˢ Y \ S
  have hm : missing.card ≤ 1 := by
    dsimp [missing]
    rw [Finset.card_sdiff]
    simp only [Finset.card_product, hX, hY]
    omega
  let bad := missing.image Prod.snd
  have hb : bad.card ≤ 1 := (Finset.card_image_le).trans hm
  have hgood : 1 < (Y \ bad).card := by
    have := Finset.le_card_sdiff bad Y
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hgood
  have complete : ∀ t ∈ Y \ bad, ∀ x ∈ X, (x,t) ∈ S := by
    intro t ht x hx
    by_contra hnot
    have hmiss : (x,t) ∈ missing := by
      simp only [missing, Finset.mem_sdiff, Finset.mem_product]
      exact ⟨⟨hx, (Finset.mem_sdiff.mp ht).1⟩, hnot⟩
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_image.mpr ⟨(x,t),hmiss,rfl⟩)
  exact ⟨y,(Finset.mem_sdiff.mp hy).1,z,(Finset.mem_sdiff.mp hz).1,
    hyz,complete y hy,complete z hz⟩

/-- The parallel classes have three rich fibers covering at least nine
sites, and at most four fibers in total. -/
def RichProjection (S : Finset (F × F)) (f : F × F → F) : Prop :=
  ∃ A : Finset F, A.card = 3 ∧
    9 ≤ (S.filter fun p => f p ∈ A).card ∧ (S.image f).card ≤ 4

omit [Field F] in
/-- Two such coordinate partitions of at most ten sites force two
complete rows on the same triple of x coordinates. -/
theorem rich_coordinates_two_rows (S : Finset (F × F)) (hS : S.card ≤ 10)
    (hx : RichProjection S Prod.fst) (hy : RichProjection S Prod.snd) :
    ∃ X : Finset F, X.card = 3 ∧ ∃ y z : F, y ≠ z ∧
      (∀ x ∈ X, (x,y) ∈ S) ∧ (∀ x ∈ X, (x,z) ∈ S) := by
  classical
  obtain ⟨X,hX,hxc,_⟩ := hx
  obtain ⟨Y,hY,hyc,_⟩ := hy
  let U := S.filter fun p => p.1 ∈ X
  let V := S.filter fun p => p.2 ∈ Y
  have hu : (U ∪ V).card ≤ 10 :=
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hS
  have hi : 8 ≤ (U ∩ V).card := by
    have := Finset.card_union_add_card_inter U V
    change 9 ≤ U.card at hxc
    change 9 ≤ V.card at hyc
    omega
  have heq : U ∩ V = S ∩ X ×ˢ Y := by
    ext p
    simp only [U,V,Finset.mem_inter,Finset.mem_filter,Finset.mem_product]
    tauto
  rw [heq] at hi
  obtain ⟨y,_,z,_,hyz,hrow,hrow'⟩ := two_full_rows S X Y hX hY hi
  exact ⟨X,hX,y,z,hyz,hrow,hrow'⟩

/-- The affine intercept of slope parameter m. -/
def intercept (m : F) (p : F × F) : F := p.1 - m*p.2

/-- Two full rows whose projection has at most four values produce a
repeated difference in their common three-element x set. -/
theorem rows_repeated_difference (S : Finset (F × F)) (X : Finset F)
    (hX : X.card = 3) (y z m : F)
    (hy : ∀ x ∈ X, (x,y) ∈ S) (hz : ∀ x ∈ X, (x,z) ∈ S)
    (hp : (S.image (intercept m)).card ≤ 4) :
    RepeatedDifference X (m*(y-z)) := by
  classical
  let A := X.image fun x => x-m*y
  let B := X.image fun x => x-m*z
  have ha : A.card = 3 := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ sub_left_injective,hX]
  have hb : B.card = 3 := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ sub_left_injective,hX]
  have hsub : A ∪ B ⊆ S.image (intercept m) := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨(x,y),hy x hx,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨(x,z),hz x hx,rfl⟩
  have hi : 1 < (A ∩ B).card := by
    have := Finset.card_union_add_card_inter A B
    have := (Finset.card_le_card hsub).trans hp
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hi
  obtain ⟨a,ha,hae⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
  obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
  obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
  obtain ⟨e,he,hee⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
  refine ⟨a,ha,b,hb,c,hc,e,he,?_,?_,?_⟩
  · linear_combination hae - hbe
  · linear_combination hce - hee
  · intro hac
    apply huv
    linear_combination -hae + hce + hac

/-- Once there are two complete rows, any two other distinct nonzero
four-value directions must be opposite. -/
theorem rows_force_opposite (S : Finset (F × F)) (X : Finset F)
    (hX : X.card = 3) (y z m n : F) (hyz : y ≠ z)
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n) (h2 : (2 : F) ≠ 0)
    (hy : ∀ x ∈ X, (x,y) ∈ S) (hz : ∀ x ∈ X, (x,z) ∈ S)
    (hpm : (S.image (intercept m)).card ≤ 4)
    (hpn : (S.image (intercept n)).card ≤ 4) : n = -m := by
  have hd : y-z ≠ 0 := sub_ne_zero.mpr hyz
  have hr := repeated_differences_equal_or_neg X hX (m*(y-z)) (n*(y-z))
    (mul_ne_zero hm hd) (mul_ne_zero hn hd) h2
    (rows_repeated_difference S X hX y z m hy hz hpm)
    (rows_repeated_difference S X hX y z n hy hz hpn)
  rcases hr with heq | hneg
  · exact (hmn (mul_right_cancel₀ hd heq).symm).elim
  · apply mul_right_cancel₀ hd
    linear_combination hneg

omit [Field F] in
/-- Three fibers covering nine of at most ten sites automatically leave
at most one further projection value. -/
theorem rich_of_covered (S : Finset (F × F)) (hS : S.card ≤ 10)
    (f : F × F → F) (A : Finset F) (hA : A.card = 3)
    (hcover : 9 ≤ (S.filter fun p => f p ∈ A).card) :
    RichProjection S f := by
  let C := S.filter fun p => f p ∈ A
  let R := S \ C
  have hR : R.card ≤ 1 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change S.card - C.card ≤ 1
    change 9 ≤ C.card at hcover
    omega
  have him : S.image f ⊆ A ∪ R.image f := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    by_cases ha : f p ∈ A
    · exact Finset.mem_union_left _ ha
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨p,Finset.mem_sdiff.mpr ⟨hp,?_⟩,rfl⟩
      simpa [C,hp] using ha
  refine ⟨A,hA,hcover,?_⟩
  have h1 := Finset.card_le_card him
  have h2 := Finset.card_union_le A (R.image f)
  have h3 := Finset.card_image_le (s := R) (f := f)
  omega

/-- The direct geometric condition: three distinct parallel lines each
contain at least three of the sites. -/
def ThreeTripleFibers (S : Finset (F × F)) (f : F × F → F) : Prop :=
  ∃ A : Finset F, A.card = 3 ∧ ∀ a ∈ A, 3 ≤ (S.filter fun p => f p = a).card

omit [Field F] in
theorem ThreeTripleFibers.rich {S : Finset (F × F)} (hS : S.card ≤ 10)
    {f : F × F → F} (h : ThreeTripleFibers S f) : RichProjection S f := by
  obtain ⟨A,hA,hfib⟩ := h
  apply rich_of_covered S hS f A hA
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  have hh := Finset.sum_le_sum hfib
  simpa [hA] using hh

omit [Field F] in
/-- Transport rich fibers along an injective change of coordinates. -/
theorem RichProjection.image {S : Finset (F × F)} {f : F × F → F}
    (g : F × F → F × F) (hg : Function.Injective g)
    (h : RichProjection S (f ∘ g)) : RichProjection (S.image g) f := by
  obtain ⟨A,hA,hcover,hcard⟩ := h
  refine ⟨A,hA,?_,?_⟩
  · rw [Finset.filter_image, Finset.card_image_of_injective _ hg]
    exact hcover
  · rw [Finset.image_image]
    exact hcard

/-- Shear preserving the horizontal parallel class. -/
def shear (m : F) (p : F × F) : F × F := (intercept m p,p.2)

omit [DecidableEq F] in
theorem shear_injective (m : F) : Function.Injective (shear m) := by
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  dsimp [shear,intercept] at h1 h2
  apply Prod.ext
  · linear_combination h1 + m*h2
  · exact h2

/-- Ten or fewer distinct affine sites cannot have four parallel classes,
each consisting of three rich triples and at most one further fiber,
over a field of characteristic different from two and three. -/
theorem no_four_rich_directions (S : Finset (F × F)) (hS : S.card ≤ 10)
    (m n : F) (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hx : RichProjection S Prod.fst) (hy : RichProjection S Prod.snd)
    (hmr : RichProjection S (intercept m))
    (hnr : RichProjection S (intercept n)) : False := by
  obtain ⟨X,hX,y,z,hyz,hrow,hrow'⟩ := rich_coordinates_two_rows S hS hx hy
  have hpm := hmr.choose_spec.2.2
  have hpn := hnr.choose_spec.2.2
  have hnm : n = -m := rows_force_opposite S X hX y z m n hyz hm hn hmn
    h2 hrow hrow' hpm hpn
  let T := S.image (shear m)
  have hT : T.card ≤ 10 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ (shear_injective m)]
    exact hS
  have hTx : RichProjection T Prod.fst := by
    apply RichProjection.image (shear m) (shear_injective m)
    exact hmr
  have hTy : RichProjection T Prod.snd := by
    apply RichProjection.image (shear m) (shear_injective m)
    exact hy
  obtain ⟨U,hU,v,w,hvw,hr,hr'⟩ := rich_coordinates_two_rows T hT hTx hTy
  have hzero : intercept (-m) ∘ shear m = Prod.fst := by
    funext p
    simp [intercept,shear]
  have hnshift : intercept (n-m) ∘ shear m = intercept n := by
    funext p
    simp only [intercept,shear,Function.comp_def]
    ring
  have hpzero : (T.image (intercept (-m))).card ≤ 4 := by
    dsimp [T]
    rw [Finset.image_image,hzero]
    exact hx.choose_spec.2.2
  have hpshift : (T.image (intercept (n-m))).card ≤ 4 := by
    dsimp [T]
    rw [Finset.image_image,hnshift]
    exact hpn
  have hdistinct : -m ≠ n-m := by
    intro h
    apply hn
    linear_combination -h
  have hop := rows_force_opposite T U hU v w (-m) (n-m) hvw
    (neg_ne_zero.mpr hm) (sub_ne_zero.mpr hmn.symm) hdistinct h2 hr hr'
    hpzero hpshift
  apply mul_ne_zero h3 hm
  linear_combination -hop + hnm

/-- The affine grid-model bottleneck without any auxiliary image bound:
four distinct directions with three parallel rich triples each require
at least eleven affine sites in characteristic different from two and three. -/
theorem no_four_triple_classes (S : Finset (F × F)) (hS : S.card ≤ 10)
    (m n : F) (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m ≠ n)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hx : ThreeTripleFibers S Prod.fst) (hy : ThreeTripleFibers S Prod.snd)
    (hmr : ThreeTripleFibers S (intercept m))
    (hnr : ThreeTripleFibers S (intercept n)) : False :=
  no_four_rich_directions S hS m n hm hn hmn h2 h3
    (hx.rich hS) (hy.rich hS) (hmr.rich hS) (hnr.rich hS)

/-- Eleven sites can support four triple-rich directions in characteristic
five. This proves the ten-site cutoff is sharp over the allowed field class. -/
def elevenSites : Finset (ZMod 5 × ZMod 5) :=
  {(0,0),(0,3),(0,4),(1,0),(1,2),(1,4),(2,1),(3,0),(3,3),(3,4),(4,3)}

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem eleven_sites_sharp : elevenSites.card = 11 ∧
    ThreeTripleFibers elevenSites Prod.fst ∧
    ThreeTripleFibers elevenSites Prod.snd ∧
    ThreeTripleFibers elevenSites (intercept 2) ∧
    ThreeTripleFibers elevenSites (intercept 3) := by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · exact ⟨{0,1,3},by decide,by decide⟩
  · exact ⟨{0,3,4},by decide,by decide⟩
  · exact ⟨{0,2,3},by decide,by decide⟩
  · exact ⟨{0,1,4},by decide,by decide⟩

#print axioms eleven_sites_sharp

#print axioms no_four_triple_classes

#print axioms no_four_rich_directions

#print axioms repeated_differences_equal_or_neg
#print axioms rich_coordinates_two_rows
#print axioms rows_force_opposite

end ProximityGap.AffineFourDirections
