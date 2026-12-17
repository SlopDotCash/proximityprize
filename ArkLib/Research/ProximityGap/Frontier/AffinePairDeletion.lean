/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PairDeletion
import ArkLib.Data.CodingTheory.ProximityGap.InterleavedListMCACollapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Pair deletion for the actual bad scalars of the dimension-two evaluation code -/

set_option autoImplicit false
open Finset InterleavedMCACollapse
namespace ProximityGap.PairDeletion
variable {I F : Type} [Fintype I] [Field F] [DecidableEq F] [Fintype F]

/-- All evaluations of a constant plus a constant times the coordinate. -/
def affine (D : I ↪ F) : Finset (I → F) :=
  (univ : Finset (F × F)).image fun p i => p.1 + p.2 * D i

private theorem interpolate (D : I ↪ F) (P : Finset I) (hp : P.card = 2) (u : I → F) :
    ∃ f ∈ affine D, ∀ i ∈ P, f i = u i := by
  classical
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hp
  let b := (u x - u y) / (D x - D y)
  let a := u x - b * D x
  refine ⟨fun i => a + b * D i, mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩,?_⟩
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · simp [a]
  · have he : D x - D i ≠ 0 := sub_ne_zero.mpr (D.injective.ne hxy)
    dsimp [a,b]
    field_simp
    ring

private theorem unique (D : I ↪ F) (P : Finset I) (hp : P.card = 2)
    (f g : I → F) (hf : f ∈ affine D) (hg : g ∈ affine D)
    (eq : ∀ i ∈ P, f i = g i) : f = g := by
  classical
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hp
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hf
  obtain ⟨⟨c,d⟩,_,rfl⟩ := mem_image.mp hg
  have h₁ : a + b * D x = c + d * D x := eq x (by simp)
  have h₂ : a + b * D y = c + d * D y := eq y (by simp)
  have hd : (b - d) * (D x - D y) = 0 := by linear_combination h₁ - h₂
  have hbd := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
    (sub_ne_zero.mpr (D.injective.ne hxy)))
  subst d
  have hac := add_right_cancel h₁
  subst c
  rfl

private theorem fold_mem (D : I ↪ F) (f g : I → F)
    (hf : f ∈ affine D) (hg : g ∈ affine D) (z : F) :
    (fun i => f i + z * g i) ∈ affine D := by
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hf
  obtain ⟨⟨c,d⟩,_,rfl⟩ := mem_image.mp hg
  refine mem_image.mpr ⟨(a + z * c,b + z * d),mem_univ _,?_⟩
  funext i
  dsimp
  ring

variable [DecidableEq I]

/-- The recurrence is necessary for every subfamily of the actual bad set. -/
private theorem bad_certificate (D : I ↪ F) (u v : I → F) (t : ℕ)
    (Z : Finset F) (hz : Z ⊆ mcaBadSet (affine D) u v t) :
    possible t (Fintype.card I) (Fintype.card I - t + 1) Z.card = true ∧
    (Fintype.card I = 32 → t = 12 → Z.card ≠ 54) := by
  classical
  have witnesses : ∀ z : Z, ∃ S : Finset I, ∃ f ∈ affine D,
      t ≤ S.card ∧ (∀ i ∈ S, u i + z.val * v i = f i) ∧
      ¬ ∃ a ∈ affine D, ∃ b ∈ affine D, ∀ i ∈ S, a i = u i ∧ b i = v i := by
    intro z
    obtain ⟨s,h,⟨f,hf,e⟩,ne⟩ := (mem_filter.mp (hz z.property)).2
    exact ⟨s,f,hf,h,e,ne⟩
  choose S f hf ht ha hn using witnesses
  let H (z : Z) := univ.filter fun i => u i + z.val * v i = f z i
  have sub (z : Z) : S z ⊆ H z := fun i hi => mem_filter.mpr ⟨mem_univ _,ha z i hi⟩
  have agree (P : Finset I) (hp : P.card = 2) :
      ∃ a ∈ affine D, ∃ b ∈ affine D, ∀ z : Z, P ⊆ H z →
        ∀ i, f z i = a i + z.val * b i := by
    obtain ⟨a,ca,ea⟩ := interpolate D P hp u
    obtain ⟨b,cb,eb⟩ := interpolate D P hp v
    refine ⟨a,ca,b,cb,?_⟩
    intro z hz'
    have he := unique D P hp (f z) (fun i => a i + z.val * b i) (hf z)
      (fold_mem D a b ca cb z.val) (fun i hi => by
        rw [ea i hi, eb i hi]; exact (mem_filter.mp (hz' hi)).2.symm)
    exact fun i => congrFun he i
  have rect : Rectangles H := by
    intro P hp x y z ne hx hy hz' i hi
    obtain ⟨a,_,b,_,e⟩ := agree P hp
    obtain ⟨u₁,u₂⟩ := mem_inter.mp hi
    have pin : a i = u i ∧ b i = v i := by
      by_contra bad
      exact ne (Subtype.ext (scalar_pin ((mem_filter.mp u₁).2.trans (e x hx i))
        ((mem_filter.mp u₂).2.trans (e y hy i)) bad))
    exact mem_filter.mpr ⟨mem_univ _,by rw [e z hz' i, pin.1, pin.2]⟩
  have large (z : Z) (_ : z ∈ univ) : t ≤ (univ ∩ H z).card := by
    rw [univ_inter]
    exact (ht z).trans (card_le_card (sub z))
  have bound (P : Finset I) (hp : P ∈ univ.powersetCard 2) :
      (through H univ P).card ≤ Fintype.card I - t + 1 := by
    let W := through H univ P
    obtain ⟨a,ca,b,cb,e⟩ := agree P (mem_powersetCard.mp hp).2
    have outside : ∀ z : W, ∃ i ∈ S z.val, ¬ (a i = u i ∧ b i = v i) := by
      intro z
      by_contra! bad
      exact hn z.val ⟨a,ca,b,cb,bad⟩
    choose x hx off using outside
    have pin (z r : W) (h : x z ∈ S r.val) : z = r := by
      apply Subtype.ext
      apply Subtype.ext
      exact scalar_pin ((ha z.val _ (hx z)).trans (e z.val (mem_filter.mp z.property).2 (x z)))
        ((ha r.val _ h).trans (e r.val (mem_filter.mp r.property).2 (x z))) (off z)
    by_cases hw : W.Nonempty
    · obtain ⟨z,hz'⟩ := hw
      let w : W := ⟨z,hz'⟩
      have hc := card_le_card_of_injOn (s := (univ : Finset W).erase w)
        (t := univ \ S w.val) (f := x)
        (fun z h => mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_erase.mp h).1 (pin z w hh)⟩)
        (fun z _ r _ eq => pin z r (by rw [eq]; exact hx r))
      rw [card_erase_of_mem (mem_univ w), card_sdiff, inter_univ, card_univ, card_univ,
        Fintype.card_coe] at hc
      change W.card ≤ Fintype.card I - t + 1
      have := ht w.val
      omega
    · change W.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp hw]
  have ok := necessary H rect t (Fintype.card I) (Fintype.card I - t + 1)
    univ univ (le_of_eq card_univ) large bound
  refine ⟨by simpa using ok,?_⟩
  intro n twelve count
  subst t
  apply no_fifty_four H rect univ univ (by rw [card_univ, n])
    (by rw [card_univ, Fintype.card_coe, count]) large
  · simpa only [n] using bound
  intro a _ b _ ne sub'
  have aa := ht a
  obtain ⟨P,hP,cP⟩ := exists_subset_card_eq (show 2 ≤ (S a).card by omega)
  have P₁ := hP.trans (sub a)
  have P₂ : P ⊆ H b := P₁.trans ((by simpa using sub') : H a ⊆ H b)
  obtain ⟨g,cg,h,ch,e⟩ := agree P cP
  apply hn a
  refine ⟨g,cg,h,ch,?_⟩
  intro i hi
  by_contra off
  have hb : i ∈ H b := sub' (mem_inter.mpr ⟨mem_univ _,sub a hi⟩)
  exact ne (Subtype.ext (scalar_pin ((ha a i hi).trans (e a P₁ i))
    ((mem_filter.mp hb).2.trans (e b P₂ i)) off))

theorem bad_possible (D : I ↪ F) (u v : I → F) (t : ℕ)
    (Z : Finset F) (hz : Z ⊆ mcaBadSet (affine D) u v t) :
    possible t (Fintype.card I) (Fintype.card I - t + 1) Z.card = true :=
  (bad_certificate D u v t Z hz).1

/-- Fifty-four scalars cannot have twelve nonjoint agreements on thirty-two sites. -/
theorem bad_twelve (D : I ↪ F) (u v : I → F) (hn : Fintype.card I = 32) :
    (mcaBadSet (affine D) u v 12).card ≤ 53 := by
  by_contra! many
  obtain ⟨Z,hz,hc⟩ := exists_subset_card_eq (show 54 ≤
    (mcaBadSet (affine D) u v 12).card by omega)
  exact (bad_certificate D u v 12 Z hz).2 hn rfl hc

/-- A failed numerical test gives an upper bound without enumerating the receivers. -/
theorem bad_le (D : I ↪ F) (u v : I → F) {t n m : ℕ} (hn : Fintype.card I = n)
    (h : possible t n (n - t + 1) (m + 1) = false) :
    (mcaBadSet (affine D) u v t).card ≤ m := by
  by_contra! more
  obtain ⟨Z,hz,hc⟩ := exists_subset_card_eq more
  have ok := bad_possible D u v t Z hz
  rw [hn,hc,h] at ok
  contradiction

/-- Three adjacent upper bounds for the length-sixteen, dimension-two bad set. -/
theorem bad_sixteen (D : I ↪ F) (u v : I → F) (hn : Fintype.card I = 16) :
    (mcaBadSet (affine D) u v 8).card ≤ 18 ∧
    (mcaBadSet (affine D) u v 7).card ≤ 20 ∧
    (mcaBadSet (affine D) u v 6).card ≤ 33 :=
  ⟨bad_le D u v hn sixteen.2.2.1, bad_le D u v hn sixteen.2.1, bad_le D u v hn sixteen.1⟩

/-- Three bounds beyond the 53-label construction at length thirty-two. -/
theorem bad_thirty_two (D : I ↪ F) (u v : I → F) (hn : Fintype.card I = 32) :
    (mcaBadSet (affine D) u v 11).card ≤ 66 ∧
    (mcaBadSet (affine D) u v 10).card ≤ 69 ∧
    (mcaBadSet (affine D) u v 9).card ≤ 96 :=
  ⟨bad_le D u v hn thirty_two_low.2.2, bad_le D u v hn thirty_two_low.2.1,
    bad_le D u v hn thirty_two_low.1⟩

#print axioms bad_twelve
#print axioms bad_sixteen
#print axioms bad_thirty_two
#print axioms bad_possible
#print axioms bad_le
end ProximityGap.PairDeletion
