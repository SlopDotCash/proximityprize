/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Common pairs in the cubic shortening problem

Through two fixed hits a cubic decoder becomes affine. Distinct projective
directions that agree with their affine decoders at three sites force every
section through the first two sites to cover the third. This rules out the
last 5+5+6 deletion pattern with two saturated four-site lines.
-/

set_option autoImplicit false

namespace ProximityGap.CubicPairClosure

open Finset

variable {ι Λ : Type*}

/-- Supports of full decoders are closed under this three-row implication. -/
def Closed (H : Λ → ι → Prop) : Prop :=
  ∀ {i j k x y z}, i ≠ j → x ≠ y →
    H i x → H i y → H i z → H j x → H j y → H j z → H k x → H k y → H k z

section
variable {F W : Type*} [Field F] (X : ι → F) (u v : ι → W → F)
  (a b : Λ → F) (r t : Λ → W → F)

/-- Projective labels use both coordinates, including the point at infinity. -/
def Hit (i : Λ) (x : ι) : Prop :=
  ∀ w, a i * u x w + b i * v x w = r i w + X x * t i w

/-- No width bound or characteristic restriction is needed. -/
theorem affine_closed (grid : Function.Injective X)
    (labels : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0) :
    Closed (Hit X u v a b r t) := by
  intro i j k x y z hij hxy ix iy iz jx jy jz kx ky w
  let D (f : ι → W → F) :=
    (X y - X z) * f x w + (X z - X x) * f y w + (X x - X y) * f z w
  have vanish (l : Λ) (hx : Hit X u v a b r t l x)
      (hy : Hit X u v a b r t l y) (hz : Hit X u v a b r t l z) :
      a l * D u + b l * D v = 0 := by
    dsimp [D]
    linear_combination (X y - X z) * hx w + (X z - X x) * hy w + (X x - X y) * hz w
  have hi := vanish i ix iy iz
  have hj := vanish j jx jy jz
  have du : D u = 0 := by
    apply (mul_eq_zero.mp (show (a i * b j - a j * b i) * D u = 0 from ?_)).resolve_left
      (labels i j hij)
    linear_combination b j * hi - b i * hj
  have dv : D v = 0 := by
    apply (mul_eq_zero.mp (show (a i * b j - a j * b i) * D v = 0 from ?_)).resolve_left
      (labels i j hij)
    linear_combination a i * hj - a j * hi
  apply mul_left_cancel₀ (sub_ne_zero.mpr (grid.ne hxy))
  dsimp [D] at du dv
  linear_combination a k * du + b k * dv - (X y - X z) * kx w - (X z - X x) * ky w

end

section
variable {H : Λ → ι → Prop}
  {B L M : Finset ι} {g : ι → Λ}

/-- The sections through a fixed triple, indexed by their one hit in
the opposite triple. Each also meets the saturated four-line B. -/
structure Fan (H : Λ → ι → Prop) (B L M : Finset ι) where
  row : ι → Λ
  mark : ι → ι
  inj : Set.InjOn row M
  onB : ∀ m ∈ M, mark m ∈ B
  joint : ∀ m ∈ M, ∀ l ∈ L, H (row m) l
  tip : ∀ m ∈ M, H (row m) m
  hit : ∀ m ∈ M, H (row m) (mark m)

private theorem Fan.mark_inj (fan : Fan H B L M) (cl : Closed H) (dis : Disjoint B L)
    (enough : 2 < L.card) (onB : ∀ l ∈ L, ∀ b ∈ B, H (g l) b)
    (here : ∀ l ∈ L, H (g l) l)
    (small : ∀ l ∈ L, ∀ S : Finset ι, S ⊆ L → (∀ x ∈ S, H (g l) x) → S.card ≤ 2) :
    Set.InjOn fan.mark M := by
  intro i hi j hj eq
  by_contra ne
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < L.card by omega)
  have hb := fan.onB i hi
  have hbl : fan.mark i ≠ l := fun he => disjoint_left.mp dis hb (he.symm ▸ hl)
  have hrows := fun h => ne (fan.inj hi hj h)
  have hmark : H (fan.row j) (fan.mark i) := eq.symm ▸ fan.hit j hj
  apply (Nat.not_le.mpr enough)
  apply small l hl L (Subset.refl _)
  intro z hz
  exact cl hrows hbl (fan.hit i hi) (fan.joint i hi l hl) (fan.joint i hi z hz)
    hmark (fan.joint j hj l hl) (fan.joint j hj z hz) (onB l hl _ hb) (here l hl)

/-- If two opposite fans cover the remaining six sites, their images
on B overlap at least twice. Each overlap uses a different fresh pair
joining the two triples. This leaves at most three of B's five pairs
available to cover the four sites of A. -/
theorem no_two_fans [DecidableEq ι] (cl : Closed H) (A : Finset ι)
    (ha : A.card = 4) (hb : B.card = 4) (hl : L.card = 3) (hm : M.card = 3)
    (bl : Disjoint B L) (bm : Disjoint B M) (lm : Disjoint L M)
    (al : Disjoint A L) (am : Disjoint A M)
    (U : Finset Λ) (cnt : U.card = 5) (all : ∀ x ∈ A ∪ L ∪ M, g x ∈ U)
    (diff : Set.InjOn g A)
    (onB : ∀ i ∈ U, ∀ b ∈ B, H i b) (own : ∀ x ∈ A ∪ L ∪ M, H (g x) x)
    (small : ∀ i ∈ U, ∀ S : Finset ι, S ⊆ A ∪ L ∪ M →
      (∀ x ∈ S, H i x) → S.card ≤ 2)
    (left : Fan H B L M) (right : Fan H B M L)
    (apart : ∀ m ∈ M, ∀ l ∈ L, left.row m ≠ right.row l) : False := by
  classical
  have subL : L ⊆ A ∪ L ∪ M := fun _ h => mem_union_left _ (mem_union_right _ h)
  have subM : M ⊆ A ∪ L ∪ M := subset_union_right
  have subA : A ⊆ A ∪ L ∪ M := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hi := left.mark_inj (g := g) cl bl (by omega)
    (fun l h => onB _ (all l (subL h))) (fun l h => own l (subL h))
    (fun l h S hs => small _ (all l (subL h)) S (Subset.trans hs subL))
  have hj := right.mark_inj (g := g) cl bm (by omega)
    (fun m h => onB _ (all m (subM h))) (fun m h => own m (subM h))
    (fun m h S hs => small _ (all m (subM h)) S (Subset.trans hs subM))
  let P := M.filter fun m => left.mark m ∈ L.image right.mark
  have overlap : 2 ≤ P.card := by
    have sub : M.image left.mark ∪ L.image right.mark ⊆ B :=
      union_subset (image_subset_iff.mpr left.onB) (image_subset_iff.mpr right.onB)
    have take : M.image left.mark ∩ L.image right.mark ⊆ P.image left.mark := by
      intro z hz
      obtain ⟨hx, hy⟩ := mem_inter.mp hz
      obtain ⟨m, hm', rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨hm', hy⟩, rfl⟩
    have h := card_union_add_card_inter (M.image left.mark) (L.image right.mark)
    rw [card_image_of_injOn hi, card_image_of_injOn hj] at h
    have := card_le_card sub
    have := (card_le_card take).trans card_image_le
    omega
  have cross (m : ι) (h : m ∈ P) : ∃ l ∈ L, H (g m) l := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    obtain ⟨l, h₃, h₄⟩ := mem_image.mp h₂
    have h₅ := left.onB m h₁
    have e : left.mark m ≠ m := fun he => disjoint_left.mp bm h₅ (he.symm ▸ h₁)
    refine ⟨l, h₃, cl (apart m h₁ l h₃) e (left.hit m h₁) (left.tip m h₁)
      (left.joint m h₁ l h₃) ?_ (right.joint l h₃ m h₁) (right.tip l h₃)
      (onB _ (all _ (subM h₁)) _ h₅) (own _ (subM h₁))⟩
    exact h₄ ▸ right.hit l h₃
  have ss : P ⊆ M := filter_subset _ _
  have unique (m : ι) (h : m ∈ P) (x : ι) (hx : x ∈ A ∪ M)
      (eq : g x = g m) : x = m := by
    obtain ⟨l, hl', hgl⟩ := cross m h
    have h₁ := ss h
    have h₂ : x ∈ A ∪ L ∪ M := (mem_union.mp hx).elim (fun h => subA h) (fun h => subM h)
    have xl : x ≠ l := by
      rintro rfl
      exact (mem_union.mp hx).elim (fun ha' => disjoint_left.mp al ha' hl')
        (fun hm' => disjoint_left.mp lm hl' hm')
    have ml : m ≠ l := fun he => disjoint_left.mp lm hl' (he ▸ h₁)
    by_contra ne
    have h₃ : H (g m) x := eq ▸ own x h₂
    have h₄ := small _ (all _ (subM h₁)) {x, m, l}
      (by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact h₂
        · exact subM h₁
        · exact subL hl') (by simp [h₃, own _ (subM h₁), hgl])
    simp [ne, xl, ml] at h₄
  have inj : Set.InjOn g P := fun x hx y hy eq => unique y hy x (mem_union_right _ (ss hx)) eq
  have sub : P.image g ⊆ U \ A.image g := by
    intro z hz
    obtain ⟨m, h, rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨all _ (subM (ss h)), ?_⟩
    intro hin
    obtain ⟨a, ha', he⟩ := mem_image.mp hin
    have e := unique m h a (mem_union_left _ ha') he
    exact disjoint_left.mp am ha' (e.symm ▸ ss h)
  have h := card_le_card sub
  rw [card_image_of_injOn inj, card_sdiff_of_subset
    (image_subset_iff.mpr (fun x hx => all _ (subA hx))), card_image_of_injOn diff] at h
  omega

end

#print axioms affine_closed
#print axioms no_two_fans

end ProximityGap.CubicPairClosure
