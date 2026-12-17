/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaRootDiscriminant
import ArkLib.Research.ProximityGap.Frontier.McaWeightedRoots
import Mathlib.Tactic.NormNum

/-! # Weighted coefficient constraints on the discriminant of a split monic layer -/
set_option autoImplicit false

namespace ProximityGap.McaMonicLayer
open Polynomial Finset McaWeightedRoots McaRootDiscriminant

variable {K ι : Type*} [Field K] [DecidableEq K] {v : K → ℚ}

/-- A coefficient minimum of the polynomial at weights a,b. -/
def Weight (v : K → ℚ) (p : K[X]) (a b t : ℚ) : Prop :=
  (∀ i : ℕ, p.coeff i ≠ 0 → t ≤ a * v (p.coeff i) + b * i) ∧
    ∃ i : ℕ, p.coeff i ≠ 0 ∧ t = a * v (p.coeff i) + b * i

theorem from_roots (ord : LocalOrder v) (s : Finset ι) (x : ι → K)
    {a b t : ℚ} (ha : 0 < a) (hb : b ≤ a)
    (hw : Weight v (∏ i ∈ s, (X-C (x i))) a b t) :
    t = ∑ i ∈ s, min (a * height v (x i)) b := by
  have hd : a * (b/a) = b := by rw [mul_div_cancel₀ _ ha.ne']
  have root_eq (u : K) : min (a * height v u) b = a * root v (b/a) u := by
    unfold height root
    by_cases h : u = 0
    · rw [ite_eq_left h, ite_eq_left h, mul_one, min_eq_right hb, hd]
    · rw [ite_eq_right h, ite_eq_right h, mul_min_of_nonneg _ _ ha.le,
        mul_min_of_nonneg _ _ ha.le, hd, mul_one, min_assoc, min_eq_right hb]
  simp_rw [root_eq]
  rw [← mul_sum]
  let p : K[X] := ∏ i ∈ s, (X-C (x i))
  let d := ∑ i ∈ s, root v (b/a) (x i)
  obtain ⟨j, hj⟩ := weighted ord s x (b/a)
  change Last v (b/a) p d j at hj
  change Weight v p a b t at hw
  have hjn : p.coeff j ≠ 0 := by
    intro hz
    exact hj.hit (fun hn => (hn hz).elim)
  have hje : v (p.coeff j) ≤ d - b/a*j :=
    le_of_not_gt fun h => hj.hit (fun _ => h)
  change t = a*d
  apply le_antisymm
  · have h := mul_le_mul_of_nonneg_left hje ha.le
    rw [mul_sub, ← mul_assoc a (b/a), hd] at h
    linarith only [h, hw.1 j hjn]
  · obtain ⟨i,hi,he⟩ := hw.2
    have h := mul_le_mul_of_nonneg_left (hj.bound i hi) ha.le
    rw [mul_sub, ← mul_assoc a (b/a), hd] at h
    linarith only [h, he]

/-- The two discriminant gains for actual coefficient minima. -/
theorem gains [DecidableEq ι] (ord : LocalOrder v) (s : Finset ι) (x : ι → K)
    (hx : Set.InjOn x (↑s : Set ι)) (hn : ∀ i ∈ s, x i ≠ 0 → 0 ≤ v (x i))
    {p : K[X]} (hp : p = ∏ i ∈ s, (X-C (x i))) {e u a b : ℚ}
    (he : Weight v p 1 1 e) (hu : Weight v p 2 1 u)
    (ha : Weight v p 3 1 a) (hb : Weight v p 3 2 b) :
    let d := v (differences s x)
    e*(e-1) + (u-e)^2 ≤ d ∧
      6*e*(e-1) + (a+b-3*e)^2 + 3*(a-b+e)^2 ≤ 6*d := by
  have sub (c d : K) (hne : c ≠ d) :
      min (height v c) (height v d) ≤ v (c-d) := by
    refine ord.closed ?_ ?_ (sub_ne_zero.mpr hne)
    · intro hc
      exact (min_le_left _ _).trans (by simp [height, hc])
    · intro hd
      exact (min_le_right _ _).trans (by simp [height, hd])
  subst p
  have en := from_roots ord s x (by norm_num) (by norm_num) he
  have en' : e = ∑ i ∈ s, height v (x i) := by
    rw [en]
    apply sum_congr rfl
    intro i _
    rw [one_mul, min_eq_left]
    unfold height
    split
    · exact le_rfl
    · exact min_le_right _ _
  rw [en', from_roots ord s x (by norm_num) (by norm_num) hu,
    from_roots ord s x (by norm_num) (by norm_num) ha,
    from_roots ord s x (by norm_num) (by norm_num) hb]
  exact McaRootDiscriminant.layer s x v ord.mul sub hx hn

omit [DecidableEq K]
/-- The two increments are comparable directly from coefficient minima,
without a splitting field or a discriminant. -/
theorem thirds {p : K[X]} {e a b : ℚ}
    (hn : ∀ i : ℕ, p.coeff i ≠ 0 → 0 ≤ v (p.coeff i))
    (he : Weight v p 1 1 e) (ha : Weight v p 3 1 a) (hb : Weight v p 3 2 b) :
    a - e ≤ 2*(b - 2*e) ∧ b - 2*e ≤ 2*(a - e) := by
  obtain ⟨i,hi,ha'⟩ := ha.2
  obtain ⟨j,hj,hb'⟩ := hb.2
  constructor
  · linarith only [hb', he.1 j hj, ha.1 j hj]
  · linarith only [ha', hn i hi, hb.1 i hi]

theorem exclude_one {p : K[X]} {e a b : ℤ}
    (hn : ∀ i : ℕ, p.coeff i ≠ 0 → 0 ≤ v (p.coeff i))
    (he : Weight v p 1 1 e) (ha : Weight v p 3 1 a) (hb : Weight v p 3 2 b) :
    a+b-3*e ≠ 1 := by
  obtain ⟨h₁,h₂⟩ := thirds hn he ha hb
  have h : a-e ≤ 2*(b-2*e) := by exact_mod_cast h₁
  have h' : b-2*e ≤ 2*(a-e) := by exact_mod_cast h₂
  omega

#print axioms thirds
#print axioms exclude_one

#print axioms from_roots
#print axioms gains
end ProximityGap.McaMonicLayer
