/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Curvature of the graded triangular order sum

A separated sequence of slope jumps admits a discrete bound by
removing its least jump. Apply this to the increasing branch and the
two parities of the grade-limited branch. The result controls the full
rank sum at arbitrary real order changes in both directions.
-/

set_option autoImplicit false
open Finset

namespace ProximityGap.GradedCurvature

/-- Pairwise separation, without choosing an ordering. -/
def Spaced (s : Finset ℕ) (f : ℕ → ℝ) (h : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i + h ≤ f j ∨ f j + h ≤ f i

/-- Sum positive parts with a nonnegative lower endpoint. The linear
coefficient and constant can trade places in the final remainder. -/
private theorem packed (s : Finset ℕ) (f : ℕ → ℝ) {h z a c : ℝ}
    (hh : 0 < h) (ha : 1/2 ≤ a) (_hc : 0 ≤ c)
    (hb : ∀ u : ℝ, 0 ≤ u → 2*h*u ≤ u^2+2*h*(a*u+c))
    (hz : 0 ≤ z) (hn : ∀ i ∈ s, 0 ≤ f i) (hs : Spaced s f h) :
    2*h*(∑ i ∈ s, max (z-f i) 0) ≤ z^2+2*h*(a*z+c) := by
  induction s using Finset.strongInductionOn generalizing z f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · rw [he,sum_empty,mul_zero]
      exact (mul_nonneg (by linarith : 0 ≤ 2*h) hz).trans (hb z hz)
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image f he
    have htop : max (z-f i) 0 ≤ z := max_le (sub_le_self _ (hn i hi)) hz
    have hlow (j : ℕ) (hj : j ∈ s.erase i) : h ≤ f j := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      rcases hs j hj' i hi hne with h₁ | h₂
      · linarith [hmin j hj']
      · linarith [hn i hi]
    rw [← add_sum_erase _ _ hi]
    by_cases hlt : z ≤ h
    · have he : ∑ j ∈ s.erase i, max (z-f j) 0 = 0 := by
        exact sum_eq_zero fun j hj => max_eq_right (by linarith [hlow j hj])
      rw [he,add_zero]
      exact (mul_le_mul_of_nonneg_left htop (by linarith : 0 ≤ 2*h)).trans (hb z hz)
    have hsp : Spaced (s.erase i) (fun j => f j-h) h := by
      intro j hj k hk hne
      dsimp only
      rcases hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) hne with hjk | hkj
      · left; linarith
      · right; linarith
    have recu := ih (s.erase i) (erase_ssubset hi) (f := fun j => f j-h)
      (z := z-h) (by linarith) (fun j hj => sub_nonneg.mpr (hlow j hj)) hsp
    simp only [sub_sub_sub_cancel_right] at recu
    nlinarith only [recu, mul_le_mul_of_nonneg_left htop hh.le,
      mul_nonneg (sq_nonneg h) (sub_nonneg.mpr ha)]

noncomputable def bend (m z x : ℝ) : ℝ :=
  max (m+z-x) 0 - max (m-x) 0 - z * (if x < m then 1 else 0)

private theorem spaced_bend (s : Finset ℕ) (f : ℕ → ℝ) {h a c : ℝ} (m z : ℝ)
    (hh : 0 < h) (ha : 1/2 ≤ a) (hc : 0 ≤ c)
    (hb : ∀ u : ℝ, 0 ≤ u → 2*h*u ≤ u^2+2*h*(a*u+c))
    (hs : Spaced s f h) :
    2*h*(∑ i ∈ s, bend m z (f i)) ≤ z^2+2*h*(a*|z|+c) := by
  rw [← sum_filter_add_sum_filter_not s (fun i => f i < m)]
  rcases le_total 0 z with hz | hz
  · have he : ∑ i ∈ s.filter (fun i => f i < m), bend m z (f i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have ht := (mem_filter.mp hi).2
      rw [bend,ite_eq_left ht,max_eq_left (by linarith : 0 ≤ m+z-f i),
        max_eq_left (by linarith : 0 ≤ m-f i)]
      ring
    rw [he,zero_add,abs_of_nonneg hz]
    let t := s.filter fun i => ¬f i < m
    have hsp : Spaced t (fun i => f i-m) h := by
      intro i hi j hj hne
      dsimp only
      rcases hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne with hij | hji
      · left; linarith
      · right; linarith
    have hsum : ∑ i ∈ t, bend m z (f i) = ∑ i ∈ t, max (z-(f i-m)) 0 := by
      apply sum_congr rfl
      intro i hi
      have ht := (mem_filter.mp hi).2
      rw [bend,ite_eq_right ht,max_eq_right (by linarith : m-f i ≤ 0),
        mul_zero,sub_zero,sub_zero,show m+z-f i = z-(f i-m) by ring]
    rw [hsum]
    exact packed _ _ hh ha hc hb hz (fun i hi =>
      sub_nonneg.mpr (le_of_not_gt (mem_filter.mp hi).2)) hsp
  · have he : ∑ i ∈ s.filter (fun i => ¬f i < m), bend m z (f i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have ht := (mem_filter.mp hi).2
      rw [bend,ite_eq_right ht,max_eq_right (by linarith : m+z-f i ≤ 0),
        max_eq_right (by linarith : m-f i ≤ 0)]
      ring
    rw [he,add_zero,abs_of_nonpos hz]
    let t := s.filter fun i => f i < m
    have hsp : Spaced t (fun i => m-f i) h := by
      intro i hi j hj hne
      dsimp only
      rcases hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne with hij | hji
      · right; linarith
      · left; linarith
    have hsum : ∑ i ∈ t, bend m z (f i) = ∑ i ∈ t, max (-z-(m-f i)) 0 := by
      apply sum_congr rfl
      intro i hi
      have ht := (mem_filter.mp hi).2
      rw [bend,ite_eq_left ht,max_eq_left (by linarith : 0 ≤ m-f i)]
      rcases le_total 0 (m+z-f i) with h | h
      · rw [max_eq_left h,max_eq_right (by linarith : -z-(m-f i) ≤ 0)]; ring
      · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -z-(m-f i))]; ring
    rw [hsum,← neg_sq z]
    exact packed _ _ hh ha hc hb (neg_nonneg.mpr hz) (fun i hi =>
      sub_nonneg.mpr (mem_filter.mp hi).2.le) hsp

/-- G is the grade left after subtracting five per positive slot,
and c is the unused fourth-slot cap. -/
def falling (G c b : ℕ) : ℕ :=
  let H := (G-3*b)/2
  b+3*H+min H c

theorem falling_gap {G c b d : ℕ} (hbd : b < d) (hd : 3*d ≤ G)
    (hpar : b%2 = d%2) : falling G c d + 7 ≤ falling G c b := by
  simp only [falling]
  omega

noncomputable def level (G c : ℕ) (δ : ℕ → ℕ) (b : ℕ) : ℝ :=
  ↑(min (b+δ b) (falling G c b))

/-- One tuple of positive exponents. The ordinate exponents can be
an arbitrary finite subset of the allowed range. -/
theorem tuple_bound (s : Finset ℕ) {G c : ℕ} {δ : ℕ → ℕ}
    (hδ : Monotone δ) (hg : ∀ b ∈ s, 3*b ≤ G) (m z a v : ℝ)
    (ha : 1/2 ≤ a) (hv : 0 ≤ v)
    (hb : ∀ u : ℝ, 0 ≤ u → 2*u ≤ u^2+2*(a*u+v)) :
    (∑ b ∈ s, bend m z (level G c δ b)) ≤ 9*z^2/14 + 3*a*|z| + 15*v := by
  let P := fun b => b+δ b ≤ falling G c b
  let f := level G c δ
  have hinc : Spaced (s.filter P) f 1 := by
    have rise (i j : ℕ) (hi : P i) (hj : P j) (hij : i < j) : f i + 1 ≤ f j := by
      unfold P at hi hj
      simp only [f,level,min_eq_left hi,min_eq_left hj]
      exact_mod_cast (show i+δ i + 1 ≤ j+δ j by have := hδ hij.le; omega)
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (rise i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij)
    · exact Or.inr (rise j i (mem_filter.mp hj).2 (mem_filter.mp hi).2 hji)
  let t := s.filter fun b => ¬ P b
  have hfall (u : Finset ℕ) (hu : u ⊆ t)
      (hp : ∀ i ∈ u, ∀ j ∈ u, i%2 = j%2) : Spaced u f 7 := by
    have fall (i j : ℕ) (hi : i ∈ u) (hj : j ∈ u) (hij : i < j) : f j + 7 ≤ f i := by
      obtain ⟨_,hi'⟩ := mem_filter.mp (hu hi)
      obtain ⟨hj₀,hj'⟩ := mem_filter.mp (hu hj)
      unfold P at hi' hj'
      simp only [f,level,min_eq_right (lt_of_not_ge hi').le,min_eq_right (lt_of_not_ge hj').le]
      exact_mod_cast (falling_gap (c := c) hij (hg j hj₀) (hp i hi j hj))
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inr (fall i j hi hj hij)
    · exact Or.inl (fall j i hj hi hji)
  have h₁ := spaced_bend _ _ m z (by norm_num : (0:ℝ) < 1) ha hv
    (by intro u hu; simpa using hb u hu) hinc
  have hs (u : Finset ℕ) (h : Spaced u f 7) :
      2*7*(∑ i ∈ u, bend m z (f i)) ≤ z^2 + 2*7*(a*|z|+7*v) := by
    apply spaced_bend _ _ m z (by norm_num) ha (by positivity) _ h
    intro x hx
    nlinarith only [hb (x/7) (by positivity)]
  let even := fun i : ℕ => i%2 = 0
  have h₂ := hs (t.filter even) (hfall _ (filter_subset _ _) (by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have h₃ := hs (t.filter fun i => ¬ even i) (hfall _ (filter_subset _ _) (by
    intro i hi j hj
    have hi' : i%2 ≠ 0 := (mem_filter.mp hi).2
    have hj' : j%2 ≠ 0 := (mem_filter.mp hj).2
    omega))
  change (∑ b ∈ s, bend m z (f b)) ≤ _
  rw [← sum_filter_add_sum_filter_not s P, ← sum_filter_add_sum_filter_not t even]
  linarith only [h₁,h₂,h₃]

#print axioms tuple_bound

end ProximityGap.GradedCurvature
