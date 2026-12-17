/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/


import ArkLib.Research.ProximityGap.Frontier.PaleyPopular

/-! # Choosing a common translate with few unpopular differences -/

namespace ProximityGap.PaleyPopular

open Finset
open scoped Pointwise

variable {K : Type*} [AddCommGroup K] [DecidableEq K]

def waste (P S : Finset K) : ℕ :=
  ∑ y ∈ S, (S.filter fun z => y-z ∉ P).card

private theorem as_sum {B S : Finset K} (h : S ⊆ B) (P : Finset K) :
    (waste P S : ℝ) = ∑ y ∈ B, ∑ z ∈ B,
      if y ∈ S ∧ z ∈ S ∧ y-z ∉ P then (1 : ℝ) else 0 := by
  rw [waste, Nat.cast_sum]
  symm
  refine (sum_subset h (f := fun y => ∑ z ∈ B,
    if y ∈ S ∧ z ∈ S ∧ y-z ∉ P then (1 : ℝ) else 0)
    (by intro y _ hy; simp [hy])).symm.trans ?_
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext z
  simp only [mem_filter, hy, true_and]
  exact ⟨fun e => e.2, fun e => ⟨h e.1,e⟩⟩

theorem waste_sum (B T : Finset K) (N : K → Finset K)
    (hs : ∀ x ∈ B, N x ⊆ B) (f : K → K) (hf : Function.Injective f)
    (h : ∀ x ∈ B, ∀ y ∈ N x, y - f x ∈ T)
    {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ B, (waste (rich T t) (N x) : ℝ) ≤ (B.card : ℝ)^2 * t := by
  have inner (y z : K) : ∑ x ∈ B,
      (if y ∈ N x ∧ z ∈ N x ∧ y-z ∉ rich T t then (1 : ℝ) else 0) ≤ t := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    by_cases hy : y-z ∈ rich T t
    · simpa [hy] using ht.le
    · by_contra! he
      apply hy
      refine from_shared ht _ f hf he.le ?_
      intro x hx
      obtain ⟨hx,hy',hz,_⟩ := mem_filter.mp hx
      exact ⟨h x hx y hy',h x hx z hz⟩
  have he (x : K) (hx : x ∈ B) := as_sum (hs x hx) (rich T t)
  rw [sum_congr rfl he, sum_comm]
  calc
    _ ≤ ∑ _y ∈ B, ∑ _z ∈ B, t := by
      refine sum_le_sum fun y _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ => inner y z
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem apex (B T : Finset K) (N : K → Finset K)
    (hs : ∀ x ∈ B, N x ⊆ B) (f : K → K) (hf : Function.Injective f)
    (h : ∀ x ∈ B, ∀ y ∈ N x, y-f x ∈ T)
    (hne : B.Nonempty) {ρ : ℝ} (hr : 0 < ρ)
    (hd : ρ * (B.card : ℝ)^2 ≤ ∑ x ∈ B, ((N x).card : ℝ)) :
    ∃ x ∈ B, 3 * (ρ * B.card)^2 / 4 +
      25 * (waste (rich T (ρ^2 * B.card / 100)) (N x) : ℝ) ≤ ((N x).card : ℝ)^2 := by
  have hn := card_pos.mpr hne
  have hw := waste_sum B T N hs f hf h (by positivity : 0 < ρ^2 * B.card / 100)
  by_contra! he
  have hsum : ∑ x ∈ B, 2 * (ρ * B.card) * ((N x).card : ℝ) <
      ∑ x ∈ B, (7 * (ρ * B.card)^2 / 4 +
        25 * (waste (rich T (ρ^2 * B.card / 100)) (N x) : ℝ)) := by
    refine sum_lt_sum_of_nonempty hne fun x hx => ?_
    linarith only [he x hx, sq_nonneg (ρ * B.card - ((N x).card : ℝ))]
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hd' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (ρ * B.card))
  linarith only [hd',hw,hsum]

#print axioms waste_sum
#print axioms apex

end ProximityGap.PaleyPopular
