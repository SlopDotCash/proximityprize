/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Rank of rows supported on binary choices of fibres

A row may omit both fibres of a pair. If both choices occur visibly,
splitting on the actual choice puts each child into a proper subspace,
even for the rows that omit the pair. At a leaf all observed choices
are compatible with a single binary string.
-/

namespace ProximityGap.BinarySupportRank

open Finset Classical

variable {K X I V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- Each pair of blocks reads at most the chosen side of a row. -/
def Consistent (read : I → Bool → V →ₗ[K] W) (row : X → V)
    (x : X) (p : I → Bool) : Prop :=
  ∀ i b, read i b (row x) ≠ 0 → p i = b

/-- If at most L rows are compatible with any one pattern, every
rank-(r+1) family has at most 2^r L rows. -/
theorem bound (read : I → Bool → V →ₗ[K] W) (row : X → V) (label : X → I → Bool)
    (T : Finset X) (P : Submodule K V) (r L : ℕ)
    (fit : ∀ x ∈ T, row x ∈ P) (nz : ∀ x ∈ T, row x ≠ 0)
    (side : ∀ x ∈ T, Consistent read row x (label x))
    (leaves : ∀ p, (T.filter fun x => Consistent read row x p).card ≤ L)
    (dim : Module.finrank K P ≤ r + 1) :
    T.card ≤ 2 ^ r * L := by
  classical
  induction r using Nat.strong_induction_on generalizing T P with
  | ind r ih =>
    by_cases split : ∃ i, ∀ b, ∃ x ∈ T, read i b (row x) ≠ 0
    · obtain ⟨i, both⟩ := split
      let child (b : Bool) := T.filter fun x => label x i = b
      have sub (b) : child b ⊆ T := filter_subset _ _
      have step (b : Bool) : (child b).card ≤ 2 ^ (r - 1) * L ∧ 0 < r := by
        let Q := P ⊓ LinearMap.ker (read i (!b))
        have proper : Q < P := by
          refine lt_of_le_not_ge inf_le_left ?_
          intro le
          obtain ⟨x, hx, v⟩ := both (!b)
          exact v (LinearMap.mem_ker.mp (le (fit x hx)).2)
        have drop := Submodule.finrank_lt_finrank_of_lt proper
        have inside (x) (hx : x ∈ child b) : row x ∈ Q := by
          obtain ⟨ht, hb⟩ := mem_filter.mp hx
          refine ⟨fit x ht, LinearMap.mem_ker.mpr ?_⟩
          by_contra nonzero
          have eq := hb.symm.trans (side x ht i (!b) nonzero)
          cases b <;> contradiction
        have pos : 0 < r := by
          by_contra! z
          have bot : Q = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          obtain ⟨x, ht, v⟩ := both b
          have hx : x ∈ child b := mem_filter.mpr ⟨ht, side x ht i b v⟩
          apply nz x ht
          simpa only [bot, Submodule.mem_bot] using inside x hx
        refine ⟨ih (r - 1) (by omega) (child b) Q inside
          (fun x hx => nz x (sub b hx)) (fun x hx => side x (sub b hx)) ?_ (by omega), pos⟩
        intro p
        exact (card_le_card (filter_subset_filter _ (sub b))).trans (leaves p)
      have total : (child true).card + (child false).card = T.card := by
        simpa [child] using card_filter_add_card_filter_not (s := T) (fun x => label x i = true)
      rw [← total]
      refine (Nat.add_le_add (step true).1 (step false).1).trans_eq ?_
      have pow := pow_succ (2 : ℕ) (r - 1)
      rw [Nat.sub_add_cancel (step true).2, mul_two] at pow
      rw [pow, add_mul]
    · let p (i : I) := decide (∃ x ∈ T, read i true (row x) ≠ 0)
      have uniform (x) (hx : x ∈ T) : Consistent read row x p := by
        intro i b hne
        cases b with
        | true => exact decide_eq_true ⟨x, hx, hne⟩
        | false =>
          apply decide_eq_false
          intro ht
          apply split
          refine ⟨i, ?_⟩
          rintro (_ | _)
          · exact ⟨x, hx, hne⟩
          · exact ht
      have cap := leaves p
      rw [filter_true_of_mem uniform] at cap
      exact cap.trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- Overlaps are allowed and each piece may choose its own representation
and its own projection to the binary blocks. -/
theorem cover {J : Type*} (pieces : Finset J) (T : J → Finset X) (r L : ℕ)
    (read : J → I → Bool → V →ₗ[K] W) (row : J → X → V) (label : X → I → Bool)
    (P : J → Submodule K V)
    (fit : ∀ j ∈ pieces, ∀ x ∈ T j, row j x ∈ P j)
    (nz : ∀ j ∈ pieces, ∀ x ∈ T j, row j x ≠ 0)
    (side : ∀ j ∈ pieces, ∀ x ∈ T j, Consistent (read j) (row j) x (label x))
    (leaves : ∀ j ∈ pieces, ∀ p, ((T j).filter fun x =>
      Consistent (read j) (row j) x p).card ≤ L)
    (dim : ∀ j ∈ pieces, Module.finrank K (P j) ≤ r + 1) :
    (pieces.biUnion T).card ≤ pieces.card * (2 ^ r * L) := by
  classical
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ pieces, 2 ^ r * L := sum_le_sum fun j hj =>
      bound (read j) (row j) label (T j) (P j) r L (fit j hj) (nz j hj)
        (side j hj) (leaves j hj) (dim j hj)
    _ = _ := by simp

/-- For the 124-bit shell, ranks up to 21 with unique compatible
labels require strictly more than 2^96 pieces. -/
theorem shell {pieces : ℕ} (h : 2 ^ 116 + 1024 ≤ pieces * (2 ^ 20 * 1)) :
    2 ^ 96 < pieces := by
  have hsmall : 2 ^ 96 * (2 ^ 20 * 1) < (2 ^ 116 + 1024 : ℕ) := by decide
  exact lt_of_mul_lt_mul_right (hsmall.trans_le h) (Nat.zero_le _)


/-- The weighted sum specifying the binary shell, before reduction modulo 256. -/
def phase (s : Fin 124 → Bool) : ℤ :=
  ∑ i, if s i then (i.val : ℤ) + 1 else 0

/-- A compatible pattern and one missing bit determine the possible phase change. -/
private theorem displacement (s p : Fin 124 → Bool)
    (few : ∀ i j, s i ≠ p i → s j ≠ p j → i = j) :
    s = p ∨ ∃ i, (∀ j, j ≠ i → s j = p j) ∧ s i ≠ p i ∧
      phase s - phase p = (if p i then -((i.val : ℤ) + 1) else (i.val : ℤ) + 1) := by
  classical
  by_cases h : ∀ i, s i = p i
  · exact Or.inl (funext h)
  obtain ⟨i, hi⟩ := not_forall.mp h
  have same (j) (hj : j ≠ i) : s j = p j := by
    by_contra bad
    exact hj (few j i bad hi)
  refine Or.inr ⟨i, same, hi, ?_⟩
  unfold phase
  rw [← sum_sub_distrib, sum_eq_single i]
  · cases hp : p i <;> cases hs : s i <;> simp [hp, hs] at hi ⊢
  · intro j _ hj
    simp [same j hj]
  · simp

/-- No two different labels of one residue can be within distance one of p. -/
theorem unique_label (s t p : Fin 124 → Bool)
    (hs : ∀ i j, s i ≠ p i → s j ≠ p j → i = j)
    (ht : ∀ i j, t i ≠ p i → t j ≠ p j → i = j)
    (eq : phase s % 256 = phase t % 256) : s = t := by
  rcases displacement s p hs with rfl | ⟨i, si, ni, di⟩
  · rcases displacement t s ht with h | ⟨j, _, _, dj⟩
    · exact h.symm
    · split at dj <;> omega
  rcases displacement t p ht with rfl | ⟨j, tj, nj, dj⟩
  · split at di <;> omega
  have same : i = j := by
    apply Fin.ext
    split at di <;> split at dj <;> omega
  subst j
  funext k
  by_cases hk : k = i
  · subst k
    cases hp : p i <;> cases a : s i <;> cases b : t i <;> simp_all
  · exact (si k hk).trans (tj k hk).symm

/-- On the binary shell at residue 33 a rank-(r+1) piece has at most 2^r
rows when at most one selected block can be missing per row. -/
theorem one_omission (read : Fin 124 → Bool → V →ₗ[K] W)
    (row : X → V) (label : X → Fin 124 → Bool) (T : Finset X)
    (P : Submodule K V) (r : ℕ)
    (fit : ∀ x ∈ T, row x ∈ P) (nz : ∀ x ∈ T, row x ≠ 0)
    (side : ∀ x ∈ T, Consistent read row x (label x))
    (residue : ∀ x ∈ T, phase (label x) % 256 = 33)
    (distinct : Set.InjOn label (T : Set X))
    (erase : ∀ x ∈ T, ∀ i j,
      read i (label x i) (row x) = 0 → read j (label x j) (row x) = 0 → i = j)
    (dim : Module.finrank K P ≤ r + 1) : T.card ≤ 2 ^ r := by
  classical
  have cap (p : Fin 124 → Bool) :
      (T.filter fun x => Consistent read row x p).card ≤ 1 := by
    have few (x) (hx : x ∈ T) (hp : Consistent read row x p) (i j)
        (hi : label x i ≠ p i) (hj : label x j ≠ p j) : i = j := by
      apply erase x hx i j
      · by_contra hn
        exact hi (hp i (label x i) hn).symm
      · by_contra hn
        exact hj (hp j (label x j) hn).symm
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt, xp⟩ := mem_filter.mp hx
    obtain ⟨yt, yp⟩ := mem_filter.mp hy
    exact distinct xt yt (unique_label _ _ p (few x xt xp) (few y yt yp)
      ((residue x xt).trans (residue y yt).symm))
  simpa using bound read row label T P r 1 fit nz side cap dim

#print axioms unique_label
#print axioms one_omission

#print axioms bound
#print axioms cover
#print axioms shell

end ProximityGap.BinarySupportRank
