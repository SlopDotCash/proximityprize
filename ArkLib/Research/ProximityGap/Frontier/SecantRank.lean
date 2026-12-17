/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Secant product ranks and the diagonal tensor count at dimensions three and four

The generic point argument supplies concavity in each index and strict growth
on the positive rectangle. We isolate the resulting numerical implications,
then bound the tensor count from the supplied first-variable evaluation maps.
-/

namespace ProximityGap.SecantRank

/-- Consecutive differences on the positive indices through `n` are nonincreasing. -/
def ConcaveThrough (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ n → f i + f (i + 2) ≤ f (i + 1) + f (i + 1)

/-- A step of size at most one caps the remaining total growth. -/
theorem tail_bound {f : ℕ → ℕ} {n i : ℕ} (hc : ConcaveThrough f n)
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) (hs : f (i + 1) ≤ f i + 1) :
    f n + (i + 1) ≤ f (i + 1) + n := by
  have aux : ∀ j, i ≤ j → j + 1 ≤ n →
      f (j + 1) ≤ f j + 1 ∧ f (j + 1) + (i + 1) ≤ f (i + 1) + (j + 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨hs, le_rfl⟩
    | succ k hk ih =>
      intro hkn
      obtain ⟨hstep, hsum⟩ := ih (by omega)
      have h : f k + f (k + 1 + 1) ≤ f (k + 1) + f (k + 1) := hc k (by omega) hkn
      constructor <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (aux j (by omega) le_rfl).2

/-- The three boundary ranks force both small product ranks. -/
theorem corners {r m : ℕ} (D : ℕ → ℕ → ℕ) (hr : 5 ≤ r) (hm : 5 ≤ m)
    (hrow : ∀ i, 1 ≤ i → i ≤ r → ConcaveThrough (D i) m)
    (hcol : ∀ j, 1 ≤ j → j ≤ m → ConcaveThrough (fun i => D i j) r)
    (hgrowRow : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j < m →
      D i j + 1 ≤ D i (j + 1))
    (hgrowCol : ∀ i j, 1 ≤ j → j ≤ m → 1 ≤ i → i < r →
      D i j + 1 ≤ D (i + 1) j)
    (h32 : 6 ≤ D 3 2) (h2m : m + 4 ≤ D 2 m) (hr2 : r + 5 ≤ D r 2) :
    8 ≤ D 3 3 ∧ 10 ≤ D 3 4 := by
  have h3 := hrow 3 (by omega) (by omega)
  have h3m : D 2 m + 1 ≤ D 3 m := hgrowCol 2 m (by omega) le_rfl (by omega) (by omega)
  have h33 : 8 ≤ D 3 3 := by
    by_contra h
    have hu : D 3 m + 3 ≤ D 3 3 + m :=
      tail_bound (i := 2) h3 (by omega) (by omega) (show D 3 3 ≤ D 3 2 + 1 by omega)
    omega
  refine ⟨h33, ?_⟩
  by_contra h
  have hu : D 3 m + 4 ≤ D 3 4 + m :=
    tail_bound (i := 3) h3 (by omega) (by omega) (show D 3 4 ≤ D 3 3 + 1 by omega)
  have hv : D r m + 3 ≤ D 3 m + r :=
    tail_bound (i := 2) (hcol m (by omega) le_rfl) (by omega) (by omega)
      (show D 3 m ≤ D 2 m + 1 by omega)
  have lower : ∀ j, 2 ≤ j → j ≤ m → r + j + 3 ≤ D r j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; omega
    | succ k hk ih =>
      intro hkm
      have hp := ih (by omega)
      have hstep := hgrowRow r k (by omega) le_rfl (by omega) (by omega)
      omega
  have hl := lower m (by omega) le_rfl
  omega

open Module Finset

/-- At (3,4) first-variable evaluation has trivial kernel in positive degree
because the corresponding (2,4) tensor space vanishes. The maps to (3,3)
then bound the sum over any finite prefix by four plus two plus one. -/
theorem contraction {K : Type*} [Field K]
    (W34 W33 : ℕ → Type*) [∀ a, AddCommGroup (W34 a)] [∀ a, Module K (W34 a)]
    [∀ a, AddCommGroup (W33 a)] [∀ a, Module K (W33 a)] [∀ a, Module.Finite K (W33 a)]
    (ev : ∀ a, W34 (a + 1) →ₗ[K] W33 a) (hker : ∀ a, (ev a).ker = ⊥)
    (h0 : finrank K (W34 0) = 4) (h1 : finrank K (W34 1) ≤ 2)
    (h1' : finrank K (W33 1) ≤ 1) (h2' : finrank K (W33 2) = 0)
    (hvanish : ∀ a, 4 ≤ a → finrank K (W34 a) = 0) (n : ℕ) :
    ∑ a ∈ range n, finrank K (W34 a) ≤ 7 := by
  have bound (a : ℕ) : finrank K (W34 (a + 1)) ≤ finrank K (W33 a) :=
    LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp (hker a))
  have h2 : finrank K (W34 2) ≤ finrank K (W33 1) := bound 1
  have h3 : finrank K (W34 3) ≤ finrank K (W33 2) := bound 2
  have first : ∑ a ∈ range 4, finrank K (W34 a) ≤ 7 := by
    simp only [sum_range_succ, sum_range_zero]
    omega
  by_cases hn : n ≤ 4
  · exact le_trans (sum_le_sum_of_subset (range_mono hn)) first
  · rw [← sum_subset (range_mono (show 4 ≤ n by omega)) (by
      intro a _ ha
      exact hvanish a (Nat.le_of_not_gt (fun h => ha (mem_range.mpr h))))]
    exact first

#print axioms tail_bound
#print axioms corners
#print axioms contraction

end ProximityGap.SecantRank
