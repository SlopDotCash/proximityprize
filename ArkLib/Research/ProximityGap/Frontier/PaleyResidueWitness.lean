/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyInducedCubic
import ArkLib.Research.ProximityGap.Frontier.PaleyDistinctCubic

/-!
# One set of labels for the mod-eight cubic test

A bound on the induced statistic controls mixed triples without auxiliary labels.
The score uses one residue at each prime class, ignoring repeated labels.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive

section
variable {I : Type*} [DecidableEq I]

private def mark (X : Finset I) (x : I) : ℝ := if x ∈ X then 1 else 0

private theorem mark_sum {X S : Finset I} (h : X ⊆ S) (f : I → ℝ) :
    ∑ i ∈ S, mark X i * f i = ∑ i ∈ X, f i := by
  have he : S.filter (· ∈ X) = X := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter, he]

private theorem restrict_tr {X Y Z S : Finset I} (K : I → I → I → ℝ)
    (hx : X ⊆ S) (hy : Y ⊆ S) (hz : Z ⊆ S) :
    tr S K (mark X) (mark Y) (mark Z) = ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, K i j k := by
  rw [← mark_sum hx (fun i => ∑ j ∈ Y, ∑ k ∈ Z, K i j k)]
  have hy' (i : I) := mark_sum hy (fun j => ∑ k ∈ Z, K i j k)
  have hz' (i j : I) := mark_sum hz (fun k => K i j k)
  simp_rw [← hy', ← hz']
  unfold tr
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

/-- If every subset of S has absolute induced score at most M, the mixed
score on any two subsets is at most 5M. -/
theorem subsets {X Y S : Finset I} (K : I → I → I → ℝ)
    (hz : ∀ i j k, i=j ∨ j=k ∨ i=k → K i j k = 0)
    (hc : ∀ i j k, K i j k = K j k i) (M : ℝ)
    (hm : ∀ D ⊆ S, |∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ D, K i j k| ≤ M)
    (hx : X ⊆ S) (hy : Y ⊆ S) : |∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Y, K i j k| ≤ 5*M := by
  rw [← restrict_tr K hx hy hy]
  have hv (A : Finset I) : ∀ i ∈ S, 0 ≤ mark A i ∧ mark A i ≤ 1 := by
    intro i _
    unfold mark
    split <;> simp
  refine single_set S K hz hc M ?_ _ _ (hv X) (hv Y)
  intro a ha
  let D := S.filter (fun i => a i = 1)
  have hd : D ⊆ S := filter_subset _ _
  have he : ∀ i ∈ S, a i = mark D i := by
    intro i hi
    rcases ha i hi with h | h <;> simp [mark,D,h,hi]
  have e : diag S K a = tr S K (mark D) (mark D) (mark D) := by
    unfold diag tr
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    rw [he i hi, he j hj, he k hk]
  rw [e, restrict_tr K hd hd hd]
  exact hm D hd
end

variable {p : ℕ} [Fact p.Prime]

/-- Centered majority for graph primes and centered cycle count for tournament primes. -/
def residue (i j k : ZMod p) : ℝ :=
  if i=j ∨ j=k ∨ i=k then 0 else
  let r := ((p : ℤ)-3+cubic i j k) % 8
  if p%4=1 then (if r=4 then 1 else -1) else (if r=0 then -3 else 1)

/-- The induced score is invariant under cyclic permutation. -/
theorem residue_rotate (i j k : ZMod p) : residue i j k = residue j k i := by
  have h : cubic i j k = cubic j k i := by
    unfold cubic
    exact sum_congr rfl fun x _ => by ring
  have e : (i=j ∨ j=k ∨ i=k) ↔ (j=k ∨ k=i ∨ j=i) := by
    constructor
    · rintro (a|a|a)
      · exact Or.inr (Or.inr a.symm)
      · exact Or.inl a
      · exact Or.inr (Or.inl a.symm)
    · rintro (a|a|a)
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr a.symm)
      · exact Or.inl a.symm
  simp only [residue,h,e]

/-- For both classes of odd primes, a large mixed sum forces a single set
in the union with at least a fifth as much absolute score. -/
theorem residue_witness (X Y : Finset (ZMod p)) :
    ∃ D ⊆ X ∪ Y, |∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Y, residue i j k| ≤
      5 * |∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ D, residue i j k| := by
  let S := X ∪ Y
  let score (D : Finset (ZMod p)) := |∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ D, residue i j k|
  obtain ⟨D,hD,hmax⟩ := S.powerset.exists_max_image score ⟨S,mem_powerset.mpr Subset.rfl⟩
  refine ⟨D,mem_powerset.mp hD,subsets (S:=S) residue ?_ residue_rotate (score D)
    (fun T ht => hmax T (mem_powerset.mpr ht)) subset_union_left subset_union_right⟩
  intro i j k h
  exact ite_eq_left h

#print axioms residue_witness

end ProximityGap.PaleyInducedCubic
