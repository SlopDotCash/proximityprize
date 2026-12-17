/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixArithmetic
import ArkLib.Research.ProximityGap.Frontier.ThirdJointGradeCount
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderAllWidthLists

/-! # Cheap positive-jet sums for the canonical joint contact count

The half-open prefix is grouped by the three positive-jet exponents. Its
zeroth-jet sum is evaluated by three arithmetic progressions. No scalar
exponent loop or finite-support polynomial enumeration remains.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixCount
open Finset ThirdTaylorParent ThirdTaylorParentBand ThirdJointGradeCount
open ThirdJointPrefixArithmetic
noncomputable section

private abbrev Index := Σ _ : ℕ, Σ _ : ℕ, ℕ
private def board (W K : ℕ) : Finset Index :=
  (range (min K (W/3)+1)).sigma fun l =>
    (range (min (K-l) ((W-3*l)/2)+1)).sigma fun j => range (W+1-3*l-2*j)
private def jet (t : ℕ) (p : Index) : Exp :=
  exponent (t-p.2.2-p.2.1-p.1) p.2.2 p.2.1 p.1

/-- Reindex an arbitrary natural-valued function on the actual capped source. -/
theorem sum_band (t W K : ℕ) (f : Exp → ℕ) :
    (∑ e ∈ band t 0 W K, f e) =
    ∑ l ∈ range (min K (W/3)+1), ∑ j ∈ range (min (K-l) ((W-3*l)/2)+1),
      ∑ i ∈ range (W+1-3*l-2*j),
        if i+j+l ≤ t then f (exponent (t-i-j-l) i j l) else 0 := by
  have hb : band t 0 W K =
      ((board W K).filter fun p => p.2.2+p.2.1+p.1 ≤ t).image (jet t) := by
    ext e
    rw [mem_band,mem_image]
    constructor
    · intro he
      refine ⟨⟨e 3,e 2,e 1⟩,?_,?_⟩
      · simp only [board,mem_filter,mem_sigma,mem_range]
        omega
      · ext h
        fin_cases h <;> simp [jet,exponent]; omega
    · rintro ⟨⟨l,j,i⟩,hp,rfl⟩
      simp only [board,mem_filter,mem_sigma,mem_range] at hp
      simp only [jet,exponent]
      simp
      omega
  rw [hb,sum_image]
  · rw [sum_filter]
    simp only [board,sum_sigma,jet]
  · rintro ⟨l,j,i⟩ _ ⟨l',j',i'⟩ _ he
    have hl : l=l' := congrArg (fun e : Exp => e 3) he
    have hj : j=j' := congrArg (fun e : Exp => e 2) he
    have hi : i=i' := congrArg (fun e : Exp => e 1) he
    subst l' j' i'
    rfl

/-- One grade in an executable nested-loop form. -/
def layer (m t W K : ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (fun l =>
    ThirdOrderAllWidthLists.sumTo (fun j =>
      ThirdOrderAllWidthLists.sumTo (fun i =>
        if i+j+l ≤ t then m-(t-i-j-l)-ThirdJointContactGain.gain (t-i-j-l) i j
          (W-i-2*j-3*l) (K-j-l) else 0)
        (W+1-3*l-2*j)) (min (K-l) ((W-3*l)/2)+1)) (min K (W/3)+1)

/-- The canonical count is exactly the executable layer. -/
theorem count_eq_layer (m t W K : ℕ) : count m t W K = layer m t W K := by
  rw [count,sum_band]
  simp only [layer,ThirdOrderAllWidthLists.sumTo_eq]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp only [deficit,exponent]
  simp
  congr 3 <;> omega

/-- A row indexed by the last positive-jet exponent, suitable for separate
kernel-checked blocks. `n` is the number of homogeneous degrees in the prefix. -/
def row (m W K n l : ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (fun j =>
    ThirdOrderAllWidthLists.sumTo (fun i =>
      slice m (n-i-j-l) (allowance i j (W-i-2*j-3*l) (K-j-l)) (K-j-l))
      (W+1-3*l-2*j)) (min (K-l) ((W-3*l)/2)+1)

/-- Half-open constant-cap prefix: all total degrees `t<n`. -/
def rankPrefix (m W K n : ℕ) : ℕ :=
  ThirdOrderAllWidthLists.sumTo (row m W K n) (min K (W/3)+1)

/-- The analytic prefix equals the original canonical count sum, including
empty prefixes and caps smaller than degree or multiplicity. -/
theorem prefix_eq (m W K n : ℕ) :
    rankPrefix m W K n = ∑ t ∈ range n, count m t W K := by
  simp only [count_eq_layer,layer,rankPrefix,row,ThirdOrderAllWidthLists.sumTo_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [gain_eq]
  have hn : n-i-j-l = n-(i+j+l) := by omega
  have hs : ∀ t, t-i-j-l = t-(i+j+l) := by intro t; omega
  rw [hn,slice_eq]
  simp_rw [hs]
  exact (shifted_sum (fun s => m-s-min (3*s)
    (min (s+2*(K-j-l)) (allowance i j (W-i-2*j-3*l) (K-j-l)))) (i+j+l) n).symm

/-- Direct rewrite for the canonical cost consumed by `ThirdJointProfileList`. -/
theorem constant_profile (m V W K : ℕ) :
    profile m V (fun _ => W) (fun _ => K) = rankPrefix m W K (V+1) :=
  (prefix_eq m W K (V+1)).symm

/-- A constant-cap segment is a difference of two analytic prefixes. -/
theorem segment_eq (m W K a b : ℕ) (hab : a ≤ b) :
    (∑ t ∈ Ico a b, count m t W K) = rankPrefix m W K b - rankPrefix m W K a := by
  rw [prefix_eq,prefix_eq]
  have h := sum_range_add_sum_Ico (fun t => count m t W K) hab
  omega

/-- Split an arbitrary schedule after a constant prefix. Terminal layers may
change both caps and need not satisfy any monotonicity assumption here. -/
theorem profile_split (m V h w k : ℕ) (W K : ℕ → ℕ) (hh : h ≤ V+1)
    (hW : ∀ t < h, W t = w) (hK : ∀ t < h, K t = k) :
    profile m V W K = rankPrefix m w k h +
      ∑ t ∈ Ico h (V+1), layer m t (W t) (K t) := by
  unfold profile
  rw [← sum_range_add_sum_Ico _ hh,prefix_eq]
  congr 1
  · apply sum_congr rfl
    intro t ht
    rw [hW t (mem_range.mp ht),hK t (mem_range.mp ht)]
  · apply sum_congr rfl
    intro t _
    exact count_eq_layer _ _ _ _

/-- Substitute a constant-cap segment of an otherwise arbitrary schedule. -/
theorem schedule_segment (m a b w k : ℕ) (W K : ℕ → ℕ) (hab : a ≤ b)
    (hW : ∀ t ∈ Ico a b, W t = w) (hK : ∀ t ∈ Ico a b, K t = k) :
    (∑ t ∈ Ico a b, count m t (W t) (K t)) =
      rankPrefix m w k b - rankPrefix m w k a := by
  rw [← segment_eq m w k a b hab]
  apply sum_congr rfl
  intro t ht
  rw [hW t ht,hK t ht]

#print axioms sum_band
#print axioms count_eq_layer
#print axioms prefix_eq
#print axioms constant_profile
#print axioms segment_eq
#print axioms profile_split
#print axioms schedule_segment
end
end ProximityGap.ThirdJointPrefixCount
