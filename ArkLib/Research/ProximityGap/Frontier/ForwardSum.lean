/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ForwardPicks

/-! # Selecting the unique possible Taylor and binomial contribution

The selection works with the actual Taylor supports, including absent
coefficients. The multiplicity is evaluated in the field, so divisibility
of a binomial coefficient by the characteristic causes no problem.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.GradedChart
open TraceBands TraceBands.Forward

abbrev Quad := ℕ × ℕ × ℕ × ℕ
def choices (f : Key) : Finset Quad :=
  range (f.i+1) ×ˢ range (f.j+1) ×ˢ range (f.a+1) ×ˢ range (f.r+1)

theorem mem_choices (f : Key) (u j : ℕ) (b : Quad) :
    b ∈ choices f ↔ admissible f (u,j,b) := by
  simp only [choices,mem_product,mem_range,Nat.lt_succ_iff,admissible]

variable {K : Type} [Field K]

theorem isolate (J : Finset ℕ) (U : ℕ → Finset ℕ) (S : Finset Quad)
    (b : Picks) (F : Picks → K)
    (h : ∀ j ∈ J, ∀ u ∈ U j, ∀ v ∈ S, F (u,j,v) ≠ 0 → (u,j,v) = b)
    (hb : F b ≠ 0 → b.2.1 ∈ J ∧ b.1 ∈ U b.2.1 ∧ b.2.2 ∈ S) :
    (∑ j ∈ J, ∑ u ∈ U j, ∑ v ∈ S, F (u,j,v)) = F b := by
  by_cases hz : F b = 0
  · rw [hz]
    refine sum_eq_zero fun j hj => sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    by_contra he
    exact he ((congrArg F (h j hj u hu v hv he)).trans hz)
  obtain ⟨hj,hu,hv⟩ := hb hz
  rw [sum_eq_single_of_mem _ hj]
  · rw [sum_eq_single_of_mem _ hu]
    · rw [sum_eq_single_of_mem _ hv]
      · intro v h' hn
        by_contra he
        exact hn (congrArg (fun x : Picks => x.2.2) (h _ hj _ hu v h' he))
    · intro u h' hn
      refine sum_eq_zero fun v ht => ?_
      by_contra he
      exact hn (congrArg Prod.fst (h _ hj u h' v ht he))
  · intro j h' hn
    refine sum_eq_zero fun u hu' => sum_eq_zero fun v hv' => ?_
    by_contra he
    exact hn (congrArg (fun x : Picks => x.2.1) (h j h' u hu' v hv' he))

def readTerm (f k : Key) (q d : ℕ) (c : ℕ → ℕ → K) (b : Picks) : K :=
  if GradedChart.output f b = (q,d,k.i,k.j,k.a,k.r) then (price f b : K) * c b.1 b.2.1 else 0

theorem select_term (f k : Key) (q d : ℕ)
    (J : Finset ℕ) (U : ℕ → Finset ℕ) (c : ℕ → ℕ → K)
    (hc : ∀ u j, c u j ≠ 0 → j ∈ J ∧ u ∈ U j) :
    (∑ j ∈ J, ∑ u ∈ U j, ∑ v ∈ choices f, readTerm f k q d c (u,j,v)) =
    (ways k f : K) * if len f ≤ d + len k ∧ d + len k + wt k ≤ q + wt f then
      c (q + wt f - (d + len k + wt k)) (d + len k - len f) else 0 := by
  by_cases hg : fits f k ∧ reaches f k q d
  · obtain ⟨ha,ho⟩ := chosen_valid hg.1 hg.2
    rw [isolate J U (choices f) (chosen f k q d) (readTerm f k q d c)]
    · have hv := hg.2
      unfold reaches at hv
      rw [readTerm,ite_eq_left ho,ways_eq f k q d hg.1,ite_eq_left hv]
      rfl
    · intro j hj u hu v hv h
      unfold readTerm at h
      split at h
      · exact (invert ((mem_choices f u j v).mp hv) (by assumption)).1
      · exact (h rfl).elim
    · rw [readTerm,ite_eq_left ho]
      intro h
      obtain ⟨hj,hu⟩ := hc _ _ (right_ne_zero_of_mul h)
      exact ⟨hj,hu,(mem_choices _ _ _ _).mpr ha⟩
  · have hh : (∑ j ∈ J, ∑ u ∈ U j, ∑ v ∈ choices f,
        readTerm f k q d c (u,j,v)) = 0 := by
      refine sum_eq_zero fun j _ => sum_eq_zero fun u _ => sum_eq_zero fun v hv => ?_
      exact ite_eq_right (fun h => hg (invert ((mem_choices f u j v).mp hv) h).2)
    rw [hh]
    split
    · rename_i he
      rw [ways_zero f k (fun h => hg ⟨h,he⟩),Nat.cast_zero,zero_mul]
    · rw [mul_zero]

#print axioms select_term
end ProximityGap.GradedChart
