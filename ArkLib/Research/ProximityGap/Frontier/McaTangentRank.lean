/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max

/-! # Counting tangent rows by the rank of the inexpensive rows

A lower bound on the cost of a full determinant can be combined with a
separate population cap at each smaller rank. We do this in the quotient
by the fixed evaluation rows. The determinant and the geometric estimates
for proper subspaces are separate inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaTangentRank
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The additional rows still available after choosing a partial family. -/
noncomputable def available (S : Finset ι) (ok : Finset ι → Prop) (B : Finset ι) : Finset ι := by
  classical
  exact S.filter fun x => x ∉ B ∧ ok (insert x B)

private theorem mem_available {S B : Finset ι} {ok : Finset ι → Prop} {x : ι} :
    x ∈ available S ok B ↔ x ∈ S ∧ x ∉ B ∧ ok (insert x B) := by
  classical
  simp [available]

/-- If every proper partial family has many possible extensions relative to
the remaining number of rows, greedily build a full family of cost below g.
The residual cost counts only the excess over the last chosen weight. -/
theorem greedy (S : Finset ι) (ok : Finset ι → Prop)
    (empty : ok ∅) (down : ∀ B C, B ⊆ C → ok C → ok B)
    (w : ι → ℕ) (F g E : ℕ) (hg : 0 < g) (total : ∑ x ∈ S, w x ≤ E)
    (many : ∀ B ⊆ S, ok B → B.card < F →
      (F - B.card) * E < g * (available S ok B).card) :
    ∃ B ⊆ S, ok B ∧ B.card = F ∧ ∑ x ∈ B, w x < g := by
  have build : ∀ k ≤ F, ∃ B ⊆ S, ok B ∧ B.card = k ∧ ∃ z : ℕ,
      (∀ x ∈ available S ok B, z ≤ w x) ∧
      (∑ x ∈ B, w x) + (F - k) * z < g ∧
      g * (∑ x ∈ available S ok B, (w x - z)) +
        E * ((∑ x ∈ B, w x) + (F - k) * z) ≤ E * g := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, empty_subset _, empty, card_empty, 0, fun _ _ => Nat.zero_le _, ?_, ?_⟩
      · simpa using hg
      · have sub : available S ok ∅ ⊆ S := fun _ hx => (mem_available.mp hx).1
        have he := (sum_le_sum_of_subset sub (f := w)).trans total
        simpa [Nat.mul_comm g] using Nat.mul_le_mul_left g he
    | succ k ih =>
      intro hk
      obtain ⟨B, sub, good, size, z, low, small, mass⟩ := ih (by omega)
      have surplus := many B sub good (by omega)
      rw [size] at surplus
      have ne : (available S ok B).Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.mul_zero] at surplus
        omega
      obtain ⟨x, hx, cheapest⟩ := exists_min_image _ w ne
      obtain ⟨xs, xb, next⟩ := mem_available.mp hx
      have mono : available S ok (insert x B) ⊆ available S ok B := by
        intro y hy
        obtain ⟨ys, yn, yo⟩ := mem_available.mp hy
        exact mem_available.mpr ⟨ys, fun h => yn (mem_insert_of_mem h),
          down _ _ (insert_subset_insert y (subset_insert _ _)) yo⟩
      have split : (∑ y ∈ available S ok (insert x B), (w y - w x)) +
          (available S ok B).card * (w x - z) ≤
          ∑ y ∈ available S ok B, (w y - z) := by
        refine le_trans (Nat.add_le_add_right
          (sum_le_sum_of_subset mono (f := fun y => w y - w x)) _) ?_
        rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
        apply sum_le_sum
        intro y hy
        have := cheapest y hy
        have := low x hx
        omega
      have identity : (∑ y ∈ insert x B, w y) + (F - (k + 1)) * w x =
          (∑ y ∈ B, w y) + (F - k) * z + (F - k) * (w x - z) := by
        have inc : F - k = F - (k + 1) + 1 := by omega
        rw [sum_insert xb, add_assoc _ ((F - k) * z),
          ← Nat.left_distrib, Nat.add_sub_of_le (low x hx), inc, Nat.add_mul, one_mul]
        omega
      refine ⟨insert x B, insert_subset xs sub, next, by rw [card_insert_of_notMem xb, size],
        w x, fun y hy => cheapest y (mono hy), ?_, ?_⟩
      · rw [identity]
        by_cases h : w x = z
        · simpa [h] using small
        have gain := Nat.mul_lt_mul_of_pos_right surplus (show 0 < w x - z by
          have := low x hx
          omega)
        have hmass := Nat.mul_le_mul_left g split
        have strict : E * ((∑ y ∈ B, w y) + (F - k) * z + (F - k) * (w x - z)) < E * g := by
          nlinarith only [gain, hmass, mass, Nat.zero_le
            (g * ∑ y ∈ available S ok (insert x B), (w y - w x))]
        exact Nat.lt_of_mul_lt_mul_left strict
      · rw [identity]
        have gain := Nat.mul_le_mul_right (w x - z) surplus.le
        have hmass := Nat.mul_le_mul_left g split
        nlinarith only [gain, hmass, mass]
  obtain ⟨B, sub, good, size, z, _, small, _⟩ := build F le_rfl
  exact ⟨B, sub, good, size, by simpa using small⟩

/-- For a partial basis of r rows, all unavailable rows lie in its span.
Use the population bound for that rank together with only F-r shares of
the total cost. This includes the case of a rank-deficient population. -/
theorem price {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Finset ι) (row : ι → V) (w : ι → ℕ) (F g E P : ℕ) (cap : ℕ → ℕ)
    (hg : 0 < g) (total : ∑ x ∈ S, w x ≤ E)
    (det : ∀ B ⊆ S, LinearIndepOn K row (B : Set ι) → B.card = F → g ≤ ∑ x ∈ B, w x)
    (flat : ∀ B ⊆ S, LinearIndepOn K row (B : Set ι) → B.card < F →
      ∀ T ⊆ S, (∀ x ∈ T, row x ∈ Submodule.span K (row '' (B : Set ι))) →
        T.card ≤ cap B.card)
    (bounds : ∀ r < F, g * cap r + (F - r) * E ≤ g * P) :
    S.card ≤ P := by
  classical
  by_contra! too_many
  let ok := fun B : Finset ι => LinearIndepOn K row (B : Set ι)
  have empty : ok ∅ := by simp [ok]
  have down : ∀ B C, B ⊆ C → ok C → ok B := by
    intro B C sub h
    exact LinearIndepOn.mono h (coe_subset.mpr sub)
  have many : ∀ B ⊆ S, ok B → B.card < F →
      (F - B.card) * E < g * (available S ok B).card := by
    intro B sub h hr
    have left : (S \ available S ok B).card ≤ cap B.card := by
      apply flat B sub h hr _ sdiff_subset
      intro x hx
      obtain ⟨xs, hn⟩ := mem_sdiff.mp hx
      by_contra bad
      obtain ⟨ind, xb⟩ := (LinearIndepOn.notMem_span_iff h).mp bad
      apply hn
      refine mem_available.mpr ⟨xs, xb, ?_⟩
      simpa [ok] using ind
    have part := card_sdiff_add_card_eq_card
      (show available S ok B ⊆ S from fun _ hx => (mem_available.mp hx).1)
    have cost := bounds B.card hr
    have strict := Nat.mul_lt_mul_of_pos_left too_many hg
    have covered := Nat.mul_le_mul_left g
      (show S.card ≤ cap B.card + (available S ok B).card by omega)
    rw [Nat.mul_add] at covered
    omega
  obtain ⟨B, sub, ind, size, small⟩ := greedy S ok empty down w F g E hg total many
  exact (det B sub ind size).not_gt small

#print axioms greedy
#print axioms price

end ProximityGap.McaTangentRank
