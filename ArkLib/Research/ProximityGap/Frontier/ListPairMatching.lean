/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListPairSupport

/-! # Concentration of joint hits and the number of exceptional endpoints

A pair can be charged to a word with few hits outside a prescribed set.
Two different partners of that word cannot both be charged when the set
plus two allowances is smaller than the adjacent-pair bound.
-/

set_option autoImplicit false
namespace ProximityGap.ListSidon
open Finset

variable {X G : Type*} [Fintype X] [DecidableEq G] [DecidableEq X]

/-- All agreements of the pair, including simultaneous errors with identical symbols. -/
def eqSites (a b : X → G) : Finset X := univ.filter fun i => a i = b i

/-- Count only sites agreeing also with the received word. -/
def common (u a b : X → G) : Finset X :=
  univ.filter fun i => a i = u i ∧ b i = u i

/-- Words with at most half the combined outside budget. -/
def fewOutside (L : Finset (X → G)) (u : X → G) (S : Finset X) (e : ℕ) :
    Finset (X → G) :=
  L.filter fun f => 2 * (eqSites f u \ S).card ≤ Fintype.card X - S.card + e

variable {S : Finset X} {e t K : ℕ} {u a b c : X → G}

theorem joint_outside (h : (common u a b \ S).card ≤ e) :
    (eqSites a u \ S).card + (eqSites b u \ S).card ≤ Fintype.card X - S.card + e := by
  have sub : (eqSites a u \ S) ∪ (eqSites b u \ S) ⊆ univ \ S := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_union.mp hx).elim
      (fun z => (mem_sdiff.mp z).2) (fun z => (mem_sdiff.mp z).2)⟩
  have inter : (eqSites a u \ S) ∩ (eqSites b u \ S) ⊆ common u a b \ S := by
    intro x hx
    simp only [eqSites, common, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add ((card_le_card sub).trans_eq ?_) ((card_le_card inter).trans h)
  rw [card_sdiff_of_subset (subset_univ _), card_univ]

theorem local_partner (sa : t ≤ agreements a u) (sb : t ≤ agreements b u)
    (sc : t ≤ agreements c u) (bc : b ≠ c → agreements b c ≤ K)
    (small : Fintype.card X + K + S.card + 2*e < 3*t)
    (ab : (common u a b \ S).card ≤ e) (ac : (common u a c \ S).card ≤ e) :
    b = c := by
  let Z := S ∪ ((common u a b \ S) ∪ (common u a c \ S))
  have cov (d : X → G) (sub : common u a d \ S ⊆ Z) : Covered u Z a d := by
    intro i x y
    by_cases h : i ∈ S
    · exact mem_union_left _ h
    exact sub (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, x, y⟩, h⟩)
  have hb := cov b (subset_union_left.trans subset_union_right)
  have hc := cov c (subset_union_right.trans subset_union_right)
  have hz : Z.card ≤ S.card + (e + e) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add ab ac)) _)
  by_contra ne
  have := hb.adjacent hc sa sb sc (bc ne)
  omega

/-- Both orientations are allowed in P. A single charge for each endpoint
and orientation suffices, even when the outside exception sites vary. -/
theorem matched_count (L : Finset (X → G)) (P : Finset ((X → G) × (X → G)))
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ K)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (small : Fintype.card X + K + S.card + 2*e < 3*t)
    (valid : ∀ p ∈ P, p.1 ∈ L ∧ p.2 ∈ L ∧ (common u p.1 p.2 \ S).card ≤ e) :
    P.card ≤ 2 * (fewOutside L u S e).card := by
  classical
  let U := fewOutside L u S e
  let A := P.filter fun p => p.1 ∈ U
  let B := P.filter fun p => p.2 ∈ U
  have sub : P ⊆ A ∪ B := by
    intro p hp
    obtain ⟨h, k, c⟩ := valid p hp
    have := joint_outside c
    simp only [A, B, U, fewOutside, mem_union, mem_filter, hp, h, k, true_and]
    omega
  have one : A.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2)
    rintro ⟨x,y⟩ h ⟨x',z⟩ h' eq
    change x = x' at eq
    subst x'
    obtain ⟨hx, hy, xy⟩ := valid _ (mem_filter.mp h).1
    obtain ⟨_, hz, xz⟩ := valid _ (mem_filter.mp h').1
    exact Prod.ext rfl (local_partner (score _ hx) (score _ hy) (score _ hz)
      (dist _ hy _ hz) small xy xz)
  have two : B.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.snd (fun _ h => (mem_filter.mp h).2)
    rintro ⟨y,x⟩ h ⟨z,x'⟩ h' eq
    change x = x' at eq
    subst x'
    obtain ⟨hy, hx, yx⟩ := valid _ (mem_filter.mp h).1
    obtain ⟨hz, _, zx⟩ := valid _ (mem_filter.mp h').1
    have sym (a b : X → G) : common u a b = common u b a := by simp [common, and_comm]
    change (common u y x \ S).card ≤ e at yx
    change (common u z x \ S).card ≤ e at zx
    rw [sym] at yx zx
    exact Prod.ext (local_partner (score _ hx) (score _ hy) (score _ hz)
      (dist _ hy _ hz) small yx zx) rfl
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add one two))

#print axioms local_partner
#print axioms matched_count
end ProximityGap.ListSidon
