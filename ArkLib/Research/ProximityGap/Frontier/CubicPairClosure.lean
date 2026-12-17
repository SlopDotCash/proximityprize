/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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

section

variable [DecidableEq ι] (grid : Finset ι) (users : Finset Λ) (S : Λ → Finset ι)

/-- Count incidences by their two projections. The rows are indexed,
so repeated supports in different directions retain their multiplicity. -/
private theorem incidence_sum (inside : ∀ i ∈ users, S i ⊆ grid) :
    ∑ a ∈ grid, (users.filter fun i => a ∈ S i).card = ∑ i ∈ users, (S i).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter]
  congr 1
  ext a
  exact mem_filter.trans ⟨And.right, fun ha => ⟨inside i hi ha, ha⟩⟩

/-- A site without a full pair has at most thirty users. -/
theorem degree_of_pair_cap (a : ι) (ha : a ∈ grid) (size : grid.card = 16)
    (inside : ∀ i ∈ users, S i ⊆ grid) (large : ∀ i ∈ users, 8 ≤ (S i).card)
    (cap : ∀ b ∈ grid.erase a,
      ((users.filter fun i => a ∈ S i).filter fun i => b ∈ S i).card ≤ 14) :
    (users.filter fun i => a ∈ S i).card ≤ 30 := by
  let U := users.filter fun i => a ∈ S i
  have bound : U.card * 7 ≤ (grid.erase a).card * 14 := calc
    _ = ∑ _i ∈ U, 7 := by simp
    _ ≤ ∑ i ∈ U, ((S i).erase a).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hu, h⟩ := mem_filter.mp hi
      rw [card_erase_of_mem h]
      have := large i hu
      omega
    _ = ∑ b ∈ grid.erase a, (U.filter fun i => b ∈ (S i).erase a).card :=
      (incidence_sum _ _ (fun i => (S i).erase a)
        fun i hi => erase_subset_erase _ (inside i (mem_filter.mp hi).1)).symm
    _ ≤ ∑ _b ∈ grid.erase a, 14 := by
      refine sum_le_sum fun b hb => ?_
      refine le_trans (card_le_card ?_) (cap b hb)
      intro i hi
      obtain ⟨hu, h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hu, (mem_erase.mp h).2⟩
    _ = _ := by simp
  rw [card_erase_of_mem ha, size] at bound
  change U.card ≤ 30
  omega

/-- Local bounds at the ends of full pairs suffice. For sites of higher
degree, the pair-cap lemma supplies a full pair automatically. -/
theorem weak_of_full_pair (size : grid.card = 16) (inside : ∀ i ∈ users, S i ⊆ grid)
    (large : ∀ i ∈ users, 8 ≤ (S i).card)
    (full : ∀ a ∈ grid, ∀ b ∈ grid.erase a,
      15 ≤ ((users.filter fun i => a ∈ S i).filter fun i => b ∈ S i).card →
      (users.filter fun i => a ∈ S i).card ≤ 30) : users.card ≤ 60 := by
  have bound : users.card * 8 ≤ grid.card * 30 := calc
    _ = ∑ _i ∈ users, 8 := by simp
    _ ≤ ∑ i ∈ users, (S i).card := sum_le_sum large
    _ = ∑ a ∈ grid, (users.filter fun i => a ∈ S i).card :=
      (incidence_sum grid users S inside).symm
    _ ≤ ∑ _a ∈ grid, 30 := by
      refine sum_le_sum fun a ha => ?_
      by_contra! hn
      apply Nat.not_le.mpr hn
      refine degree_of_pair_cap grid users S a ha size inside large fun b hb => ?_
      by_contra! h
      exact Nat.not_le.mpr hn (full a ha b hb h)
    _ = _ := by simp
  omega

/-- Equality in the incidence estimate forces equality for every row and site. -/
private theorem tight_incidence {r s : ℕ} (inside : ∀ i ∈ users, S i ⊆ grid)
    (lo : ∀ i ∈ users, r ≤ (S i).card)
    (hi : ∀ a ∈ grid, (users.filter fun i => a ∈ S i).card ≤ s)
    (total : users.card * r = grid.card * s) :
    (∀ i ∈ users, (S i).card = r) ∧
    ∀ a ∈ grid, (users.filter fun i => a ∈ S i).card = s := by
  have h₁ := sum_le_sum lo
  have h₂ := sum_le_sum hi
  have h₃ := incidence_sum grid users S inside
  have h₄ : ∑ _i ∈ users, r = ∑ _a ∈ grid, s := by simpa using total
  exact ⟨fun i hi' => ((sum_eq_sum_iff_of_le lo).mp (by omega) i hi').symm,
    (sum_eq_sum_iff_of_le hi).mp (by omega)⟩

/-- In the equality case all selected supports are short. The stronger
extension test for short rows then forces a 2-(16,8,14) design. -/
theorem equality_design (size : grid.card = 16) (inside : ∀ i ∈ users, S i ⊆ grid)
    (large : ∀ i ∈ users, 8 ≤ (S i).card) (count : users.card = 60)
    (full : ∀ a ∈ grid, ∀ b ∈ grid.erase a,
      15 ≤ ((users.filter fun i => a ∈ S i).filter fun i => b ∈ S i).card →
      (users.filter fun i => a ∈ S i).card ≤ 30 ∧
      ((∀ i ∈ users, (S i).card = 8) → (users.filter fun i => a ∈ S i).card ≤ 28)) :
    (∀ i ∈ users, (S i).card = 8) ∧
    ∀ a ∈ grid, (users.filter fun i => a ∈ S i).card = 30 ∧
      ∀ b ∈ grid.erase a, ((users.filter fun i => a ∈ S i).filter fun i => b ∈ S i).card = 14 := by
  have hi : ∀ a ∈ grid, (users.filter fun i => a ∈ S i).card ≤ 30 := by
    intro a ha
    by_contra! hn
    apply Nat.not_le.mpr hn
    refine degree_of_pair_cap grid users S a ha size inside large fun b hb => ?_
    by_contra! h
    exact Nat.not_le.mpr hn (full a ha b hb h).1
  obtain ⟨short, reg⟩ := tight_incidence grid users S inside large hi (by omega)
  refine ⟨short, fun a ha => ⟨reg a ha, ?_⟩⟩
  let U := users.filter fun i => a ∈ S i
  let T := fun i => (S i).erase a
  have sub : ∀ i ∈ U, T i ⊆ grid.erase a :=
    fun i hi' => erase_subset_erase _ (inside i (mem_filter.mp hi').1)
  have low : ∀ i ∈ U, 7 ≤ (T i).card := by
    intro i hi'
    obtain ⟨hu, h⟩ := mem_filter.mp hi'
    simp [T, card_erase_of_mem h, short i hu]
  have eq (b : ι) (hb : b ∈ grid.erase a) :
      U.filter (fun i => b ∈ T i) = U.filter (fun i => b ∈ S i) := by
    ext i
    simp [T, (mem_erase.mp hb).1]
  have up : ∀ b ∈ grid.erase a, (U.filter fun i => b ∈ T i).card ≤ 14 := by
    intro b hb
    rw [eq b hb]
    by_contra! h
    have := (full a ha b hb h).2 short
    rw [reg a ha] at this
    omega
  have total : U.card * 7 = (grid.erase a).card * 14 := by
    simp [U, reg a ha, card_erase_of_mem ha, size]
  intro b hb
  rw [← eq b hb]
  exact (tight_incidence _ _ _ sub low up total).2 b hb

end

#print axioms equality_design
#print axioms degree_of_pair_cap
#print axioms weak_of_full_pair

#print axioms affine_closed
#print axioms no_two_fans

end ProximityGap.CubicPairClosure
