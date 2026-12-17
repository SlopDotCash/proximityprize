/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaMonicLayer
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The discriminant of a primitive layer without a change of variable

The leading coefficient may have positive valuation. The negative parts
of the root heights pay for precisely the power of that coefficient in
the discriminant. No unit leading coefficient or integral roots are required.
-/
set_option autoImplicit false
namespace ProximityGap.McaPrimitiveLayer
open Polynomial Finset McaMonicLayer McaRootDiscriminant McaWeightedRoots
open private boxes from ArkLib.Research.ProximityGap.Frontier.McaRootDiscriminant

variable {ι K : Type*} [Field K] [DecidableEq K] {v : K → ℚ}

private theorem leading (ord : LocalOrder v) (s : Finset ι) (x : ι → K)
    {L : K} (hL : L ≠ 0) {a b t : ℚ} (ha : 0 < a) (hb : b ≤ a)
    (hw : Weight v ((∏ i ∈ s, (X-C (x i))) * C L) a b t) :
    t - a*v L = ∑ i ∈ s, min (a * height v (x i)) b := by
  let p : K[X] := ∏ i ∈ s, (X-C (x i))
  change Weight v (p*C L) a b t at hw
  apply from_roots ord s x ha hb
  constructor
  · intro i hi
    change p.coeff i ≠ 0 at hi
    have h : (p*C L).coeff i ≠ 0 := by
      rw [coeff_mul_C]
      exact mul_ne_zero hi hL
    have hh := hw.1 i h
    rw [coeff_mul_C, ord.mul _ _ hi hL] at hh
    change t - a*v L ≤ a * v (p.coeff i) + b * i
    linarith only [hh]
  · obtain ⟨i,hi,he⟩ := hw.2
    rw [coeff_mul_C] at hi he
    have hn := left_ne_zero_of_mul hi
    rw [ord.mul _ _ hn hL] at he
    refine ⟨i, hn, ?_⟩
    change t - a*v L = a * v (p.coeff i) + b * i
    linarith only [he]

private theorem offset {h a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) :
    min (a * (h - min h 0)) b + a * min h 0 = min (a*h) b := by
  rcases le_total h 0 with hh | hh
  · rw [min_eq_left hh, sub_self, mul_zero, min_eq_left hb, zero_add,
      min_eq_left ((mul_nonpos_of_nonneg_of_nonpos ha.le hh).trans hb)]
  · rw [min_eq_right hh, sub_zero, mul_zero, add_zero]

private theorem clipped (ord : LocalOrder v) (s : Finset ι) (x : ι → K)
    {L : K} (hL : L ≠ 0) {a b t : ℚ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (h0 : v L + ∑ i ∈ s, min (height v (x i)) 0 = 0)
    (hw : Weight v ((∏ i ∈ s, (X-C (x i))) * C L) a b t) :
    t = ∑ i ∈ s, min (a * (height v (x i) - min (height v (x i)) 0)) b := by
  have h := leading ord s x hL ha hba hw
  have hs : (∑ i ∈ s, (min (a * (height v (x i) - min (height v (x i)) 0)) b +
      a * min (height v (x i)) 0)) = ∑ i ∈ s, min (a * height v (x i)) b :=
    sum_congr rfl (fun i _ => offset ha hb)
  rw [sum_add_distrib, ← mul_sum] at hs
  rw [← hs] at h
  linarith only [h, congrArg (fun z : ℚ => a*z) h0]

private theorem compensate [DecidableEq ι] (s : Finset ι) (h : ι → ℚ) (l : ℚ)
    (hl : l + ∑ i ∈ s, min (h i) 0 = 0) :
    let z := fun i => h i - min (h i) 0
    (∑ i ∈ s, ∑ j ∈ s, min (z i) (z j)) - ∑ i ∈ s, z i ≤
      (∑ i ∈ s, ∑ j ∈ s, min (h i) (h j)) - ∑ i ∈ s, h i + (2*s.card-2)*l := by
  let f := fun i => min (h i) 0
  let z := fun i => h i - f i
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, min (z i) (z j)) + (s.card : ℚ)*f i + (∑ j ∈ s, f j) ≤
        (∑ j ∈ s, min (h i) (h j)) + f i := by
    have diag : (∑ j ∈ s, if i = j then f j else 0) = f i := by
      rw [sum_ite_eq, ite_eq_left hi]
    have const : (s.card : ℚ)*f i = ∑ _j ∈ s, f i := by rw [sum_const, nsmul_eq_mul]
    rw [const, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ ≤ ∑ j ∈ s, (min (h i) (h j) + if i = j then f j else 0) := by
        apply sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl, min_self, min_self]
          dsimp only [z]
          linarith
        · rw [ite_eq_right hij, add_zero]
          apply le_min
          · have hh := min_le_left (z i) (z j)
            dsimp only [z] at hh
            linarith only [hh, show f j ≤ 0 from min_le_right _ _]
          · have hh := min_le_right (z i) (z j)
            dsimp only [z] at hh
            linarith only [hh, show f i ≤ 0 from min_le_right _ _]
      _ = _ := by rw [sum_add_distrib, diag]
  have H := sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    sum_add_distrib] at H
  have eq : (∑ i ∈ s, z i) = (∑ i ∈ s, h i) - ∑ i ∈ s, f i := sum_sub_distrib h f
  change l + (∑ i ∈ s, f i) = 0 at hl
  change (∑ i ∈ s, ∑ j ∈ s, min (z i) (z j)) - ∑ i ∈ s, z i ≤ _
  linarith only [H, eq, hl, congrArg (fun t : ℚ => (s.card : ℚ)*t) hl]

/-- Primitive means that the minimum coefficient valuation is zero.
The signed discriminant order includes the leading coefficient even if
the degree drops at the site. -/
theorem gains [DecidableEq ι] (ord : LocalOrder v) (s : Finset ι) (x : ι → K)
    (hx : Set.InjOn x (↑s : Set ι)) {L : K} (hL : L ≠ 0)
    {p : K[X]} (hp : p = (∏ i ∈ s, (X-C (x i))) * C L) {e u a b : ℚ}
    (h0 : Weight v p 1 0 0)
    (he : Weight v p 1 1 e) (hu : Weight v p 2 1 u)
    (ha : Weight v p 3 1 a) (hb : Weight v p 3 2 b) :
    let d := v (differences s x) + (2*s.card-2)*v L
    e*(e-1) + (u-e)^2 ≤ d ∧
      6*e*(e-1) + (a+b-3*e)^2 + 3*(a-b+e)^2 ≤ 6*d := by
  subst p
  have hl : v L + ∑ i ∈ s, min (height v (x i)) 0 = 0 := by
    have hh := leading ord s x hL (by norm_num) (by norm_num) h0
    simp only [one_mul] at hh
    linarith only [hh]
  let h := fun i => height v (x i) - min (height v (x i)) 0
  have bounds (i : ι) : 0 ≤ h i ∧ h i ≤ 1 := by
    have h1 : height v (x i) ≤ 1 := by
      unfold height
      split
      · exact le_rfl
      · exact min_le_right _ _
    dsimp only [h]
    rw [min_def]
    split <;> constructor <;> linarith
  have sub (c d : K) (hne : c ≠ d) :
      min (height v c) (height v d) ≤ v (c-d) := by
    refine ord.closed ?_ ?_ (sub_ne_zero.mpr hne)
    · intro hc
      exact (min_le_left _ _).trans (by simp [height, hc])
    · intro hd
      exact (min_le_right _ _).trans (by simp [height, hd])
  have pp := pair_budget s x v ord.mul sub hx
  have cc := compensate s (fun i => height v (x i)) (v L) hl
  have p : (∑ i ∈ s, ∑ j ∈ s, min (h i) (h j)) ≤
      (∑ i ∈ s, h i) + (v (differences s x) + (2*s.card-2)*v L) := by
    dsimp only [h]
    dsimp only at cc
    linarith only [pp,cc]
  have en := clipped ord s x hL (by norm_num) (by norm_num) (by norm_num) hl he
  have en' : e = ∑ i ∈ s, h i := by
    rw [en]
    apply sum_congr rfl
    intro i _
    exact (congrArg (fun z : ℚ => min z 1) (one_mul (h i))).trans (min_eq_left (bounds i).2)
  rw [en', clipped ord s x hL (by norm_num) (by norm_num) (by norm_num) hl hu,
    clipped ord s x hL (by norm_num) (by norm_num) (by norm_num) hl ha,
    clipped ord s x hL (by norm_num) (by norm_num) (by norm_num) hl hb]
  have two := boxes s h (fun i => min (2*h i) 1) (fun i => 2*h i - min (2*h i) 1)
      (fun _ => 0) 2 (by
    intro i _
    obtain ⟨h0,h1⟩ := bounds i
    simp only [min_def]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨le_rfl, zero_le_one⟩, by linarith⟩)
  have three := boxes s h (fun i => min (3*h i) 1)
      (fun i => min (3*h i) 2 - min (3*h i) 1)
      (fun i => 3*h i - min (3*h i) 2) 3 (by
    intro i _
    obtain ⟨h0,h1⟩ := bounds i
    simp only [min_def]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩)
  simp only [sum_sub_distrib, sum_const_zero, ← mul_sum] at two three
  dsimp only [h] at two three p
  dsimp only [h]
  constructor
  · linarith only [p, two]
  · linarith only [p, three]

#print axioms gains
end ProximityGap.McaPrimitiveLayer
