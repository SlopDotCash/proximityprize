/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionHilbert
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Removing the weight-zero and weight-one slots

The horizontal difference removes slot zero. The diagonal difference
removes slot one. Their mixed increment counts the three remaining slots.
No asymptotic estimate enters these identities.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert

abbrev Exp := Fin 5 →₀ ℕ
def wt (e : Exp) := Finsupp.weight (fun j : Fin 5 => j.val) e
def box (A B d z : ℕ) := indices (fun j : Fin 5 => j.val) A B d z
def face (A B d z : ℕ) (j : Fin 5) := {e ∈ box A B d z | e j = 0}

variable (A B : ℕ)

theorem box_finite (d z : ℕ) : (box A B d z).Finite := by
  apply (Finsupp.finite_of_degree_le A).subset
  intro e he
  change e.degree ≤ A
  rw [Finsupp.degree_eq_weight_one]
  exact (Nat.le_add_left _ d).trans he.1

private theorem step (d z : ℕ) (j : Fin 5) (s : Set Exp)
    (closed : ∀ e, e + Finsupp.single j 1 ∈ s ↔ e ∈ s) :
    (box A B (d+1) (z+j.val) ∩ s).ncard + (face A B d z j ∩ s).ncard =
      (box A B d z ∩ s).ncard := by
  have sub : face A B d z j ∩ s ⊆ box A B d z ∩ s := fun _ h => ⟨h.1.1,h.2⟩
  have h := Set.ncard_sdiff_add_ncard_of_subset sub ((box_finite A B d z).inter_of_left s)
  have eq (e : Exp) : e + Finsupp.single j 1 ∈
      (box A B d z ∩ s) \ (face A B d z j ∩ s) ↔
      e ∈ box A B (d+1) (z+j.val) ∩ s := by
    have hz : (e + Finsupp.single j 1 : Exp) j ≠ 0 := by simp
    rw [Set.mem_sdiff, and_iff_left (show e + Finsupp.single j 1 ∉
        face A B d z j ∩ s from fun he => hz he.1.2)]
    rw [Set.mem_inter_iff, Set.mem_inter_iff, closed]
    apply and_congr_left
    intro _
    simp only [box, indices, Set.mem_ofPred_eq, map_add, Finsupp.weight_single, one_smul]
    omega
  have same : (box A B (d+1) (z+j.val) ∩ s).ncard =
      ((box A B d z ∩ s) \ (face A B d z j ∩ s)).ncard := by
    refine Set.ncard_congr (fun e _ => e + Finsupp.single j 1)
      (fun e he => (eq e).mpr he) (fun _ _ _ _ h => add_right_cancel h) ?_
    intro e he
    have hn : e j ≠ 0 := fun h => he.2 ⟨⟨he.1.1, h⟩, he.1.2⟩
    have le : Finsupp.single j 1 ≤ e := Finsupp.single_le_iff.mpr (by omega)
    have hx := tsub_add_cancel_of_le le
    exact ⟨e - Finsupp.single j 1, (eq _).mp (by rw [hx]; exact he), hx⟩
  rw [same]
  exact h

theorem removeSlot (d z : ℕ) (j : Fin 5) :
    (box A B (d+1) (z+j.val)).ncard + (face A B d z j).ncard = (box A B d z).ncard := by
  simpa only [Set.inter_univ] using step A B d z j Set.univ (fun _ => by simp)

/-- T counts only the three positive slots of weights two, three and four. -/
def triangle := {e ∈ box A B 0 0 | e 0 = 0 ∧ e 1 = 0}

/-- P retains slot zero but excludes slot one and fixes the derivative weight. -/
def boundary (z : ℕ) := {e ∈ box A B 0 z | e 1 = 0 ∧ z + wt e = B}

private theorem mixed (d z : ℕ) {i j : Fin 5} (hor : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    (face A B (d+1) (z+j.val) i).ncard + (triangle A B).ncard ≥
      (face A B d z i).ncard := by
  have hij : i ≠ j := by omega
  have hs := step A B d z j {e | e i = 0} (by
    intro e
    simp [Finsupp.single_eq_of_ne hij])
  have hsub : face A B d z j ∩ {e | e i = 0} ⊆ triangle A B := by
    intro e he
    obtain ⟨⟨⟨ha,hb⟩,hj⟩,hi⟩ := he
    have hbox : e ∈ box A B 0 0 :=
      ⟨by simpa using (Nat.le_add_left _ d).trans ha, by simpa using (Nat.le_add_left _ z).trans hb⟩
    change e i = 0 at hi
    rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hbox,hi,hj⟩
    · exact ⟨hbox,hj,hi⟩
  have hf : (triangle A B).Finite := (box_finite A B 0 0).subset (fun _ h => h.1)
  exact hs.ge.trans (Nat.add_le_add_left (Set.ncard_le_ncard hsub hf) _)

private theorem flat (d z : ℕ) (h : B+d+1 ≤ A) :
    face A B (d+1) z 0 = face A B d z 0 := by
  ext e
  change ((d+1+Finsupp.weight (fun _ => (1:ℕ)) e ≤ A ∧ z + wt e ≤ B) ∧ e 0 = 0) ↔
    ((d+Finsupp.weight (fun _ => (1:ℕ)) e ≤ A ∧ z + wt e ≤ B) ∧ e 0 = 0)
  by_cases h0 : e 0 = 0
  · have ht : Finsupp.weight (fun _ => (1:ℕ)) e ≤ wt e := by
      unfold wt
      rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [smul_eq_mul, mul_one]
      by_cases hi : i = 0
      · simp [hi,h0]
      · exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  · simp [h0]

theorem horizontal (d z : ℕ) (h : B+d+1 ≤ A) :
    (face A B d z 0).ncard ≤ (face A B d (z+1) 0).ncard + (triangle A B).ncard := by
  have hm := mixed A B d z (i := 0) (j := 1) (by decide)
  rw [flat A B d _ h] at hm
  exact hm

theorem diagonal (d z : ℕ) :
    (face A B d z 1).ncard ≤ (face A B (d+1) z 1).ncard + (triangle A B).ncard :=
  mixed A B d z (i := 1) (j := 0) (by decide)

theorem vertical (d z : ℕ) :
    (face A B d z 1).ncard ≤ (face A B d (z+1) 1).ncard + (boundary A B z).ncard := by
  have sub : face A B d (z+1) 1 ⊆ face A B d z 1 := by
    rintro e ⟨⟨ha,hb⟩,he⟩
    exact ⟨⟨ha,by omega⟩,he⟩
  have hs : face A B d z 1 \ face A B d (z+1) 1 ⊆ boundary A B z := by
    rintro e ⟨⟨⟨ha,hb⟩,he⟩,hn⟩
    have no : ¬ z+1+wt e ≤ B := fun h => hn ⟨⟨ha,h⟩,he⟩
    change z+wt e ≤ B at hb
    exact ⟨⟨by simpa using (Nat.le_add_left _ d).trans ha,hb⟩,he,by omega⟩
  have hf : (face A B d z 1).Finite := (box_finite A B d z).subset (fun _ h => h.1)
  have hf' : (boundary A B z).Finite := (box_finite A B 0 z).subset (fun _ h => h.1)
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub hf
  have le := Set.ncard_le_ncard hs hf'
  omega

#print axioms removeSlot
#print axioms horizontal
#print axioms diagonal
#print axioms vertical
end ProximityGap.SectionHilbert
