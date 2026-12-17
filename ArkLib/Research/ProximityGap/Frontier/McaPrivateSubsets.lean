/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-! # Private subsets in agreement masks

A joint explanation is represented abstractly by its set of successful
blocks. On a fixed label, explanations of two large subsets agree by the
overlap hypothesis. The polynomial interpretation of this hypothesis and
the reduction to a punctured quotient are external arguments.
-/

set_option autoImplicit false
namespace ProximityGap.McaPrivateSubsets
open Finset

variable {I X C : Type*} [DecidableEq X]

/-- If shared subsets all have the same explanation, there must be a
block missed by every shared subset, since the full mask is bad. -/
theorem distinguished (S : Finset I) (T : I → Finset X)
    (works : C → Finset X) (k : ℕ) (i : I)
    (pos : (T i).Nonempty)
    (bad : ∀ c, ¬ T i ⊆ works c)
    (joint : ∀ j ∈ S, i ≠ j → ∃ c, T i ∩ T j ⊆ works c)
    (uniq : ∀ c d, k ≤ ((T i) ∩ works c).card → k ≤ ((T i) ∩ works d).card → c = d) :
    ∃ x ∈ T i, ∀ R ∈ (T i).powersetCard k, x ∈ R → ∀ j ∈ S, R ⊆ T j → i = j := by
  by_contra! h
  have explain (x : X) (hx : x ∈ T i) :
      ∃ c, x ∈ works c ∧ k ≤ (T i ∩ works c).card := by
    obtain ⟨R, hR, hxr, j, hj, hsub, hne⟩ := h x hx
    obtain ⟨c, hc⟩ := joint j hj hne
    obtain ⟨hin, hsize⟩ := mem_powersetCard.mp hR
    have hcover : R ⊆ works c := (subset_inter hin hsub).trans hc
    exact ⟨c, hcover hxr, hsize ▸ card_le_card (subset_inter hin hcover)⟩
  obtain ⟨x, hx⟩ := pos
  obtain ⟨c, _, hc⟩ := explain x hx
  apply bad c
  intro y hy
  obtain ⟨d, hyd, hd⟩ := explain y hy
  rw [uniq c d hc hd]
  exact hyd

/-- Count private subsets by the block they must contain. -/
theorem count (S : Finset I) (Ω : Finset X) (T : I → Finset X)
    {r k : ℕ} (sub : ∀ i ∈ S, T i ⊆ Ω) (size : ∀ i ∈ S, (T i).card = r)
    (priv : ∀ i ∈ S, ∃ x ∈ T i, ∀ R ∈ (T i).powersetCard (k+1),
      x ∈ R → ∀ j ∈ S, R ⊆ T j → i = j) :
    S.card * (r-1).choose k ≤ Ω.card.choose (k+1) := by
  classical
  let P (i : I) := ((T i).powersetCard (k+1)).filter
    (fun R => ∀ j ∈ S, R ⊆ T j → i = j)
  have lower (i : I) (hi : i ∈ S) : (r-1).choose k ≤ (P i).card := by
    obtain ⟨x, hx, hpriv⟩ := priv i hi
    let D := ((T i).erase x).powersetCard k
    have hmap : D.image (insert x) ⊆ P i := by
      intro R hR
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hR
      obtain ⟨hsub, heq⟩ := mem_powersetCard.mp hs
      have hx' : x ∉ s := fun h => notMem_erase x _ (hsub h)
      have hm : insert x s ∈ (T i).powersetCard (k+1) := by
        apply mem_powersetCard.mpr
        exact ⟨insert_subset hx (hsub.trans (erase_subset _ _)),
          (card_insert_of_notMem hx').trans (by rw [heq])⟩
      exact mem_filter.mpr ⟨hm, hpriv _ hm (mem_insert_self _ _)⟩
    have hinj : Set.InjOn (insert x) (D : Set (Finset X)) := by
      intro a ha b hb eq
      have hna : x ∉ a := fun h => notMem_erase x _ ((mem_powersetCard.mp ha).1 h)
      have hnb : x ∉ b := fun h => notMem_erase x _ ((mem_powersetCard.mp hb).1 h)
      simpa [hna, hnb] using congrArg (fun s : Finset X => s.erase x) eq
    have h := card_le_card hmap
    rw [card_image_of_injOn hinj] at h
    simpa only [D, card_powersetCard, card_erase_of_mem hx, size i hi] using h
  have disj : (S : Set I).PairwiseDisjoint P := by
    intro i _ j hj ne
    apply disjoint_left.mpr
    intro R hi' hj'
    exact ne ((mem_filter.mp hi').2 j hj (mem_powersetCard.mp (mem_filter.mp hj').1).1)
  have inner : S.biUnion P ⊆ Ω.powersetCard (k+1) := by
    intro R hR
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hR
    exact powersetCard_mono (sub i hi) (mem_filter.mp h).1
  have h := card_le_card inner
  rw [card_biUnion disj, card_powersetCard] at h
  simpa using (sum_le_sum lower).trans h

/-- A nonjoint set has at most one deletion that makes it joint.
This abstract induction uses that fact at all sizes above the cutoff.
Membership in `B` stands for nonjointness. -/
theorem descend (B : Finset X → Prop) [DecidablePred B] (k : ℕ)
    (step : ∀ T : Finset X, k+1 < T.card → B T →
      ∀ x ∈ T, ∀ y ∈ T, ¬ B (T.erase x) → ¬ B (T.erase y) → x = y)
    (T : Finset X) (n : ℕ) (sz : T.card = n+1) (big : k ≤ n) (bad : B T) :
    n.choose k ≤ ((T.powersetCard (k+1)).filter B).card := by
  classical
  induction n, big using Nat.le_induction generalizing T with
  | base =>
    rw [Nat.choose_self]
    apply card_pos.mpr
    exact ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.rfl, sz⟩, bad⟩⟩
  | succ n hn ih =>
    let P := (T.powersetCard (k+1)).filter B
    let D := T.filter fun x => B (T.erase x)
    have hD : n+1 ≤ D.card := by
      have one : (T \ D).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx, ax⟩ := mem_sdiff.mp hx
        obtain ⟨hy, ay⟩ := mem_sdiff.mp hy
        exact step T (by omega) bad x hx y hy
          (fun h => ax (mem_filter.mpr ⟨hx,h⟩)) (fun h => ay (mem_filter.mpr ⟨hy,h⟩))
      have sub : D ⊆ T := filter_subset _ _
      rw [card_sdiff_of_subset sub] at one
      omega
    have lb (x : X) (hx : x ∈ D) : n.choose k ≤ (P.filter fun R => x ∉ R).card := by
      obtain ⟨hxt,hb⟩ := mem_filter.mp hx
      have h := ih (T.erase x) (by rw [card_erase_of_mem hxt]; omega) hb
      refine h.trans (card_le_card ?_)
      intro R hR
      obtain ⟨hpow,hr⟩ := mem_filter.mp hR
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨powersetCard_mono (erase_subset _ _) hpow, hr⟩, ?_⟩
      exact fun h' => notMem_erase x _ ((mem_powersetCard.mp hpow).1 h')
    have ub (R : Finset X) (hR : R ∈ P) :
        (D.filter fun x => x ∉ R).card ≤ n+1-k := by
      obtain ⟨hs, he⟩ := mem_powersetCard.mp (mem_filter.mp hR).1
      have sub : D.filter (fun x => x ∉ R) ⊆ T \ R := by
        intro x hx
        obtain ⟨hx, he'⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, he'⟩
      have h := card_le_card sub
      rw [card_sdiff_of_subset hs] at h
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1-k by omega)
    change (n+1).choose k * (n+1-k) ≤ P.card * (n+1-k)
    rw [← Nat.choose_mul_succ_eq]
    calc
      _ ≤ n.choose k * D.card := Nat.mul_le_mul_left _ hD
      _ = ∑ _x ∈ D, n.choose k := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ D, (P.filter fun R => x ∉ R).card := sum_le_sum lb
      _ = ∑ R ∈ P, (D.filter fun x => x ∉ R).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _R ∈ P, (n+1-k) := sum_le_sum ub
      _ = _ := by simp

/-- The overlap threshold for two deletion sets at a single step. -/
theorem overlap {r d k a t z : ℕ} (size : a = z+r*d) (room : k+(t+1)*d ≤ a) :
    k ≤ z+(r-(t+1))*d := by
  rw [Nat.sub_mul]
  omega

/-- The rank-132 example uses 65 of 131 blocks of size m/2.
A chain of seven deletions still has the required overlaps. -/
theorem exampleBound {M : ℕ}
    (h : M * (64 : ℕ).choose 57 ≤ (131 : ℕ).choose 58) : M < 2^97 := by
  have hi : (131 : ℕ).choose 58 < 2^97 * (64 : ℕ).choose 57 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact Nat.lt_of_mul_lt_mul_right (h.trans_lt hi)

#print axioms distinguished
#print axioms count
#print axioms descend
#print axioms overlap
#print axioms exampleBound

end ProximityGap.McaPrivateSubsets
