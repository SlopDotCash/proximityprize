/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FourPointDifferences

/-! # Three triple-rich directions on nine and twelve affine sites

These are the affine obstructions for the thirteen- and sixteen-site
four-line exclusions. The input consists of actual fibers of finite point
sets; the required coordinate grids and difference repetitions are derived.
-/

set_option autoImplicit false

namespace ProximityGap.AffineSmallGrids

open Finset AffineFourDirections FourPointDifferences
variable {F : Type*} [Field F] [DecidableEq F]

/-- A specified number of distinct fibers each containing at least three sites. -/
def TripleClasses (S : Finset (F × F)) (f : F × F → F) (k : ℕ) : Prop :=
  ∃ A : Finset F, A.card = k ∧ ∀ a ∈ A, 3 ≤ (S.filter fun p => f p = a).card

/-- At the cardinality limit the rich fibers exhaust all projection values. -/
theorem TripleClasses.saturated {S : Finset (F × F)} {f : F × F → F} {k : ℕ}
    (h : TripleClasses S f k) (hS : S.card ≤ 3*k) :
    (S.image f).card = k ∧ ∀ a ∈ S.image f, 3 ≤ (S.filter fun p => f p = a).card := by
  obtain ⟨A,hA,hfib⟩ := h
  have hc : 3*k ≤ (S.filter fun p => f p ∈ A).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    have he := sum_le_sum hfib
    simpa [hA,Nat.mul_comm] using he
  have heq : S.filter (fun p => f p ∈ A) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (hS.trans hc)
  have him : S.image f = A := by
    apply subset_antisymm
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      have hp' : p ∈ S.filter fun p => f p ∈ A := by rwa [heq]
      exact (mem_filter.mp hp').2
    · intro a ha
      have hc := hfib a ha
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (S.filter fun p => f p = a).card by omega)
      exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  exact ⟨by rw [him,hA],fun a ha => hfib a (by rwa [← him])⟩

/-- A finite nonempty set cannot be invariant under a nonzero translation
when its cardinality is nonzero in the field. -/
theorem translate_eq_forces_zero (A : Finset F) (d : F)
    (hcard : (A.card : F) ≠ 0) (heq : A.image (fun x => x+d) = A) : d = 0 := by
  have he := congrArg (fun B : Finset F => ∑ x ∈ B, x) heq
  rw [sum_image] at he
  · simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp (add_eq_left.mp he)).resolve_left hcard
  · intro x _ y _ h
    exact add_right_cancel h

/-- Two complete rows of width three cannot have only three oblique intercepts. -/
theorem full_rows_not_three (S : Finset (F × F)) (X : Finset F)
    (hX : X.card = 3) (y z m : F) (hyz : y ≠ z) (hm : m ≠ 0)
    (h3 : (3 : F) ≠ 0)
    (hy : ∀ x ∈ X, (x,y) ∈ S) (hz : ∀ x ∈ X, (x,z) ∈ S)
    (hp : (S.image (intercept m)).card ≤ 3) : False := by
  let A := X.image fun x => x-m*y
  let B := X.image fun x => x-m*z
  have ha : A.card = 3 := by
    dsimp [A]
    rw [card_image_of_injective _ sub_left_injective,hX]
  have hb : B.card = 3 := by
    dsimp [B]
    rw [card_image_of_injective _ sub_left_injective,hX]
  have hA : A = S.image (intercept m) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨(x,y),hy x hx,rfl⟩
    · omega
  have hB : B = S.image (intercept m) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨(x,z),hz x hx,rfl⟩
    · omega
  have ht : A.image (fun x => x + m*(y-z)) = A := by
    calc
      _ = B := by
        dsimp [A,B]
        rw [image_image]
        congr 1
        funext x
        dsimp [Function.comp_def]
        ring
      _ = A := hB.trans hA.symm
  have hd := translate_eq_forces_zero A (m*(y-z)) (by simpa [ha] using h3) ht
  exact mul_ne_zero hm (sub_ne_zero.mpr hyz) hd

/-- A full three-by-three grid has no third triple-rich direction. -/
theorem no_three_triple_classes (S : Finset (F × F)) (hS : S.card ≤ 9)
    (m : F) (hm : m ≠ 0) (h3 : (3 : F) ≠ 0)
    (hx : TripleClasses S Prod.fst 3) (hy : TripleClasses S Prod.snd 3)
    (hp : TripleClasses S (intercept m) 3) : False := by
  have hx' : ThreeTripleFibers S Prod.fst := hx
  have hy' : ThreeTripleFibers S Prod.snd := hy
  obtain ⟨X,hX,y,z,hyz,hr,hs⟩ := rich_coordinates_two_rows S (by omega)
    (hx'.rich (by omega)) (hy'.rich (by omega))
  exact full_rows_not_three S X hX y z m hyz hm h3 hr hs (hp.saturated hS).1.le

/-- Abscissas present in a particular row. -/
def row (S : Finset (F × F)) (y : F) : Finset F :=
  (S.filter fun p => p.2 = y).image Prod.fst

theorem mem_row (S : Finset (F × F)) (x y : F) : x ∈ row S y ↔ (x,y) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    dsimp at he hb
    subst a
    subst b
    exact hp
  · intro h
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem card_row (S : Finset (F × F)) (y : F) :
    (row S y).card = (S.filter fun p => p.2 = y).card := by
  apply card_image_iff.mpr
  intro p hp q hq he
  apply Prod.ext he
  exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

/-- Any two three-point rows projected to at most four values create a
repeated difference of the full abscissa set, even when their holes differ. -/
theorem partial_rows_repeated (S : Finset (F × F)) (y z m : F)
    (hy : 3 ≤ (S.filter fun p => p.2 = y).card)
    (hz : 3 ≤ (S.filter fun p => p.2 = z).card)
    (hp : (S.image (intercept m)).card ≤ 4) :
    RepeatedDifference (S.image Prod.fst) (m*(y-z)) := by
  let A := (row S y).image fun x => x-m*y
  let B := (row S z).image fun x => x-m*z
  have ha : 3 ≤ A.card := by
    dsimp [A]
    rw [card_image_of_injective _ sub_left_injective,card_row]
    exact hy
  have hb : 3 ≤ B.card := by
    dsimp [B]
    rw [card_image_of_injective _ sub_left_injective,card_row]
    exact hz
  have hsub : A ∪ B ⊆ S.image (intercept m) := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨(x,y),(mem_row S x y).mp hx,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨(x,z),(mem_row S x z).mp hx,rfl⟩
  have hi : 1 < (A ∩ B).card := by
    have := card_union_add_card_inter A B
    have := (card_le_card hsub).trans hp
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hi
  obtain ⟨a,ha,hae⟩ := mem_image.mp (mem_inter.mp hu).1
  obtain ⟨b,hb,hbe⟩ := mem_image.mp (mem_inter.mp hu).2
  obtain ⟨c,hc,hce⟩ := mem_image.mp (mem_inter.mp hv).1
  obtain ⟨d,hd,hde⟩ := mem_image.mp (mem_inter.mp hv).2
  have present (x t : F) (hx : x ∈ row S t) : x ∈ S.image Prod.fst :=
    mem_image.mpr ⟨(x,t),(mem_row S x t).mp hx,rfl⟩
  refine ⟨a,present a y ha,b,present b z hb,c,present c y hc,d,present d z hd,?_,?_,?_⟩
  · linear_combination hae-hbe
  · linear_combination hce-hde
  · intro hac
    apply huv
    linear_combination -hae+hce+hac

/-- Swapping the coordinate axes replaces the slope by its reciprocal and
rescales every intercept by a nonzero scalar. -/
theorem swap_intercept_card (S : Finset (F × F)) (m : F) (hm : m ≠ 0) :
    ((S.image Prod.swap).image (intercept m⁻¹)).card ≤
      (S.image (intercept m)).card := by
  have he : intercept m⁻¹ ∘ Prod.swap = (fun t => -m⁻¹*t) ∘ intercept m := by
    funext p
    simp only [intercept,Function.comp_def,Prod.fst_swap,Prod.snd_swap]
    field_simp
    <;> ring
  rw [image_image,he,← image_image]
  exact card_image_le

/-- Coordinate swap transports a rich vertical partition into a horizontal one. -/
theorem TripleClasses.swap {S : Finset (F × F)} {k : ℕ}
    (h : TripleClasses S Prod.fst k) : TripleClasses (S.image Prod.swap) Prod.snd k := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  intro a ha'
  rw [filter_image,card_image_of_injective _ Prod.swap_injective]
  exact ha a ha'

/-- Twelve points cannot have three directions each partitioning them into
four triples in characteristic zero or greater than seven. -/
theorem no_three_four_triple_classes (S : Finset (F × F)) (hS : S.card ≤ 12)
    (m : F) (hm : m ≠ 0)
    (hsmall : ∀ n : ℕ, 0 < n → n ≤ 8 → (n : F) ≠ 0)
    (hx : TripleClasses S Prod.fst 4) (hy : TripleClasses S Prod.snd 4)
    (hp : TripleClasses S (intercept m) 4) : False := by
  obtain ⟨hX,hxf⟩ := hx.saturated hS
  obtain ⟨_,hyf⟩ := hy.saturated hS
  have hproj := (hp.saturated hS).1.le
  apply not_all_repeated (S.image Prod.fst) hX hsmall
  intro a ha b hb hab
  let T := S.image Prod.swap
  have hT : T.card ≤ 12 := card_image_le.trans hS
  have hTy := (hx.swap.saturated hT).2
  have haT : a ∈ T.image Prod.snd := by simpa [T,image_image,Function.comp_def] using ha
  have hbT : b ∈ T.image Prod.snd := by simpa [T,image_image,Function.comp_def] using hb
  have hc := partial_rows_repeated T a b m⁻¹ (hTy a haT) (hTy b hbT)
    ((swap_intercept_card S m hm).trans hproj)
  have hTF : T.image Prod.fst = S.image Prod.snd := by simp [T,image_image,Function.comp_def]
  rw [hTF] at hc
  obtain ⟨y,hy,z,hz,_,_,_,_,hyz,_,_⟩ := hc
  have hr := partial_rows_repeated S y z m (hyf y hy) (hyf z hz) hproj
  have he : m*(y-z) = a-b := by rw [hyz]; field_simp
  rw [he] at hr
  obtain ⟨c,hc,d,hd,e,he,f,hf,hcd,hef,hce⟩ := hr
  by_cases hca : c = a
  · exact ⟨e,he,f,hf,hef,by intro hea; exact hce (hca.trans hea.symm)⟩
  · exact ⟨c,hc,d,hd,hcd,hca⟩

/-- Characteristic-only form, including arbitrary extension fields. -/
theorem no_three_four_triple_classes_of_char (p : ℕ) [CharP F p]
    (hp : p = 0 ∨ 7 < p) (S : Finset (F × F)) (hS : S.card ≤ 12)
    (m : F) (hm : m ≠ 0)
    (hx : TripleClasses S Prod.fst 4) (hy : TripleClasses S Prod.snd 4)
    (hd : TripleClasses S (intercept m) 4) : False :=
  no_three_four_triple_classes S hS m hm (small_casts_ne_zero p hp) hx hy hd

end ProximityGap.AffineSmallGrids
