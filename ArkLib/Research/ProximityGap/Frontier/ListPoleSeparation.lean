/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.MobiusSubgroupBound
import Mathlib.Tactic

/-!
# Product collisions after taking correlations of shifted characters

The map x ↦ (B - v * x)/(B - x) removes the ordinary product twist.
One exceptional product can have an entire graph of representations.
The other products obey a uniform bound at the production grid size.
-/

set_option autoImplicit false
namespace ProximityGap.ListPoleSeparation
open Finset MobiusSubgroupBound

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

/-- The equation for a fixed product of two translated linear fractions.
The exceptional product v and the involutions v = ±1 are excluded. -/
theorem pair_bound (hp : p.Prime) (hbig : 2 ^ 40 < p)
    {I : Type*} [Fintype I] (x y : I → F) (hi : Function.Injective x)
    (hx : ∀ i, (x i) ^ (2 ^ 30 : ℕ) = 1)
    (hy : ∀ i, (y i) ^ (2 ^ 30 : ℕ) = 1)
    {B v z : F} (hb : B ≠ 0) (hv : v ^ 2 ≠ 1) (hz : z ≠ 0) (hne : z ≠ v)
    (hxy : ∀ i, (B - v * x i) * (B - v * y i) =
      z * ((B - x i) * (B - y i))) :
    Fintype.card I ≤ 3143679 := by
  have hv1 : v ≠ 1 := fun e => hv (by rw [e, one_pow])
  have det : (B * (z - v)) * (-(B * (z - v))) - B ^ 2 * (1 - z) * (z - v ^ 2) ≠ 0 := by
    rw [show (B * (z - v)) * (-(B * (z - v))) - B ^ 2 * (1 - z) * (z - v ^ 2) =
      -(B ^ 2 * z * (v - 1) ^ 2) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) hz)
      (pow_ne_zero _ (sub_ne_zero.mpr hv1)))
  have diag : B ^ 2 * (1 - z) ≠ 0 ∨ z - v ^ 2 ≠ 0 := by
    by_cases e : z = 1
    · exact Or.inr (sub_ne_zero.mpr (e.trans_ne hv.symm))
    exact Or.inl (mul_ne_zero (pow_ne_zero _ hb) (sub_ne_zero.mpr (Ne.symm e)))
  have bound := production_graph_graded hp hbig
    x y hi hx hy det diag
    (Or.inl (mul_ne_zero hb (sub_ne_zero.mpr hne))) (by
      intro i
      linear_combination hxy i)
  omega

/-- Fourth-moment input including the exceptional product. Here S can be
a punctured subgroup. The map is only evaluated on its regular locus. -/
theorem collision_bound [DecidableEq F] [Fintype F] (hp : p.Prime) (hbig : 2 ^ 40 < p)
    {B v : F} (hb : B ≠ 0) (hv : v ^ 2 ≠ 1)
    (S : Finset F) (hs : S.card ≤ 2 ^ 30)
    (hpow : ∀ x ∈ S, x ^ (2 ^ 30 : ℕ) = 1)
    (M : F → F) (inj : Set.InjOn M S) (reg : ∀ x ∈ S, M x ≠ 0)
    (hM : ∀ x ∈ S, M x * (B - x) = B - v * x) :
    (∑ z : F, ((S ×ˢ S).filter fun w => M w.1 * M w.2 = z).card ^ 2)
      ≤ 3143679 * (2 ^ 30) ^ 2 + (2 ^ 30) ^ 2 := by
  let pairs (z : F) := (S ×ˢ S).filter fun w => M w.1 * M w.2 = z
  have data (z : F) (w : pairs z) :
      w.val.1 ∈ S ∧ w.val.2 ∈ S ∧ M w.val.1 * M w.val.2 = z := by
    obtain ⟨h,he⟩ := mem_filter.mp w.property
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, he⟩
  have first (z : F) : Function.Injective (fun w : pairs z => w.val.1) := by
    intro i j e
    change i.val.1 = j.val.1 at e
    obtain ⟨h₁,h₂,hi⟩ := data z i
    obtain ⟨_,h₃,hj⟩ := data z j
    apply Subtype.ext
    apply Prod.ext e
    apply inj h₂ h₃
    apply mul_left_cancel₀ (reg _ h₁)
    rw [hi, e, hj]
  have special : (pairs v).card ≤ 2 ^ 30 := by
    have h := Fintype.card_le_of_injective
      (fun w : pairs v => (⟨w.val.1,(data v w).1⟩ : S))
      (fun _ _ e => first v (congrArg Subtype.val e))
    simp only [Fintype.card_coe] at h
    exact h.trans hs
  have other (z : F) (hz : z ≠ v) : (pairs z).card ≤ 3143679 := by
    rcases (pairs z).eq_empty_or_nonempty with h | ⟨w,hw⟩
    · simp [h]
    obtain ⟨hx,hy,he⟩ := data z ⟨w,hw⟩
    have nz : z ≠ 0 := he ▸ mul_ne_zero (reg _ hx) (reg _ hy)
    rw [← Fintype.card_coe]
    apply pair_bound hp hbig _ (fun w : pairs z => w.val.2) (first z)
      (fun i => hpow _ (data z i).1) (fun i => hpow _ (data z i).2.1) hb hv nz hz
    intro i
    obtain ⟨h₁,h₂,hi⟩ := data z i
    rw [← hM _ h₁, ← hM _ h₂, mul_mul_mul_comm, hi]
  have total : ∑ z : F, (pairs z).card ≤ (2 ^ 30) ^ 2 := by
    have eq : (S ×ˢ S).card = ∑ z : F, (pairs z).card :=
      card_eq_sum_card_fiberwise (f := fun w : F × F => M w.1 * M w.2) (fun _ _ => mem_univ _)
    rw [← eq, card_product, sq]
    exact Nat.mul_le_mul hs hs
  change (∑ z : F, (pairs z).card ^ 2) ≤ _
  calc
    _ ≤ ∑ z : F, (3143679 * (pairs z).card + if z = v then (2 ^ 30) ^ 2 else 0) := by
      apply sum_le_sum
      intro z _
      split
      next h =>
        rw [h]
        exact Nat.le_add_left _ _ |>.trans' (Nat.pow_le_pow_left special 2)
      next h =>
        rw [add_zero, sq]
        exact Nat.mul_le_mul_right _ (other z h)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_ite_eq', mem_univ, ite_true]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ total) _

omit [CharP F p] in
/-- At a frequency not fixed by the rotation, the two equations force
both signs to vanish, unless a fourth root is allowed on both sides. -/
private theorem mode_pair {z u v : F} (hz : z ≠ 0) (hne : z ≠ 1)
    (left : (z ^ 3 - 1) * u + (1 - z) * v = 0)
    (right : (1 - z ^ 3) * v + (z ^ 3 - z ^ 2) * u = 0)
    (exclude : u ≠ 0 → v ≠ 0 → z ^ 4 ≠ 1) : u = 0 ∧ v = 0 := by
  have h₁ : (z ^ 2 + z + 1) * u - v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination left
  have h₂ : z ^ 2 * u - (z ^ 2 + z + 1) * v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination right
  by_cases hu : u = 0
  · exact ⟨hu, by simpa [hu] using h₁⟩
  have hv : v ≠ 0 := by
    intro h
    rw [h, mul_zero, sub_zero] at h₂
    exact mul_ne_zero (pow_ne_zero _ hz) hu h₂
  have h₃ : (z ^ 4 - 1) * (z ^ 2 - 1) * u = 0 := by
    linear_combination (z - 1) ^ 2 * ((z ^ 2 + z + 1) * h₁ - h₂)
  have hz4 := exclude hu hv
  have hz2 : z ^ 2 ≠ 1 := fun h => hz4 (by rw [show 4 = 2 * 2 by decide, pow_mul, h, one_pow])
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz4) (sub_ne_zero.mpr hz2)) hu h₃).elim

omit [CharP F p] in
/-- Coefficient descent for the eight-factor identity. The inputs u and v
are the coefficients at positive and negative orders. The left equation
has been multiplied by the cube of the rotation. Only modes fixed by
the rotation can remain. -/
theorem fixed_modes {a : F} (ha : a ≠ 0) (u v : ℕ → F) {j l : ℕ}
    (pos : ∀ i, j < i → u i = 0) (neg : ∀ i, l < i → v i = 0)
    (order : ∀ i : ℕ, 0 < i → i ≤ 4 * min j l → a ^ i ≠ 1)
    (left : ∀ i : ℕ, 0 < i → let z := a ^ i
      (z ^ 3 - 1) * u i + (1 - z) * v i = 2 * z * (z ^ 2 - 1) * u (2 * i))
    (right : ∀ i : ℕ, 0 < i → let z := a ^ i
      (1 - z ^ 3) * v i + (z ^ 3 - z ^ 2) * u i = 2 * (1 - z ^ 2) * v (2 * i)) :
    ∀ i : ℕ, a ^ i ≠ 1 → u i = 0 ∧ v i = 0 := by
  classical
  let bad := (range (max j l + 1)).filter fun i => a ^ i ≠ 1 ∧ (u i ≠ 0 ∨ v i ≠ 0)
  have enter (i : ℕ) (hi : a ^ i ≠ 1) (live : u i ≠ 0 ∨ v i ≠ 0) : i ∈ bad := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hi, live⟩
    by_contra! h
    exact live.elim (fun e => e (pos i (by omega))) (fun e => e (neg i (by omega)))
  intro k hk
  by_contra! h
  have live : u k ≠ 0 ∨ v k ≠ 0 := by
    by_cases z : u k = 0
    · exact Or.inr (h z)
    exact Or.inl z
  obtain ⟨i, hi, top⟩ := bad.exists_max_image id ⟨k, enter k hk live⟩
  obtain ⟨hne, active⟩ := (mem_filter.mp hi).2
  have ip : 0 < i := Nat.pos_of_ne_zero fun h => hne (by rw [h, pow_zero])
  have doubled : (a ^ i) ^ 2 = 1 ∨ (u (2 * i) = 0 ∧ v (2 * i) = 0) := by
    by_cases e : (a ^ i) ^ 2 = 1
    · exact Or.inl e
    have small (h' : u (2 * i) ≠ 0 ∨ v (2 * i) ≠ 0) : False := by
      have absurd : 2 * i ≤ i := top _ (enter _ (by rw [Nat.mul_comm, pow_mul]; exact e) h')
      omega
    exact Or.inr ⟨Classical.byContradiction fun h' => small (.inl h'),
      Classical.byContradiction fun h' => small (.inr h')⟩
  have hu := left i ip
  have hv := right i ip
  dsimp only at hu hv
  have vanish : u i = 0 ∧ v i = 0 := by
    apply mode_pair (pow_ne_zero i ha) hne
    · rw [hu]
      rcases doubled with e | ⟨e,_⟩ <;> simp [e]
    · rw [hv]
      rcases doubled with e | ⟨_,e⟩ <;> simp [e]
    intro eu ev
    have bound : i ≤ min j l := le_min (le_of_not_gt (fun h' => eu (pos i h')))
      (le_of_not_gt (fun h' => ev (neg i h')))
    rw [← pow_mul]
    exact order _ (by omega) (by omega)
  exact active.elim (fun e => e vanish.1) (fun e => e vanish.2)

#print axioms pair_bound
#print axioms collision_bound
#print axioms fixed_modes
end ProximityGap.ListPoleSeparation
