/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stabilization of consecutive Taylor rows

View the rows as vectors over a differential field, with an additive connection
such as `R ↦ R' + R M`. The first dependent row forces the preceding span to be
stable under the connection. Nonzero recurrence factors then propagate membership
through the specified cutoff. In positive characteristic this cutoff matters.

The recurrence and Leibniz rule are inputs. This argument does not construct the
implicit chart or identify its row kernel with polynomial variations.
-/

namespace ProximityGap.TaylorRowSpan

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The span of rows indexed from zero through `n - 1`, empty at `n = 0`. -/
def rows (K : Type*) [Field K] [Module K V] (R : ℕ → V) (n : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ j < n, R j = v}

variable {R : ℕ → V} {n m d N : ℕ}

private theorem mem_rows {j : ℕ} (hj : j < n) : R j ∈ rows K R n :=
  Submodule.subset_span ⟨j, hj, rfl⟩

private theorem rows_mono (h : n ≤ m) : rows K R n ≤ rows K R m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  exact mem_rows (hj.trans_le h)

/-- The connection preserves a prefix span once the next row belongs to it.
This step does not need invertible recurrence factors. -/
theorem stable (D : V →+ V) (δ : K → K)
    (leibniz : ∀ a v, D (a • v) = δ a • v + a • D v)
    (w : ℕ → K) (step : ∀ j < n, D (R j) = w j • R (j + 1))
    (dep : R n ∈ rows K R n) {v : V} (hv : v ∈ rows K R n) :
    D v ∈ rows K R n := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [step j hj]
    apply Submodule.smul_mem
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with he | hl
    · rw [show j + 1 = n from he]
      exact dep
    · exact mem_rows hl
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x hx ih =>
    rw [leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)

variable [FiniteDimensional K V]

/-- A sequence of rows in dimension at most `d` has a dependence by index `d`. -/
theorem exists_dependence (R : ℕ → V) (hd : finrank K V ≤ d) :
    ∃ n ≤ d, R n ∈ rows K R n := by
  by_contra h
  have grow : ∀ m ≤ d + 1, m ≤ finrank K (rows K R m) := by
    intro m
    induction m with
    | zero => exact fun _ => Nat.zero_le _
    | succ m ih =>
      intro hm
      have lt : rows K R m < rows K R (m + 1) := by
        refine lt_of_le_not_ge (rows_mono (Nat.le_succ m)) fun hle => ?_
        exact h ⟨m, by omega, hle (mem_rows (Nat.lt_succ_self m))⟩
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt lt))
  have bound := (grow (d + 1) le_rfl).trans ((rows K R (d + 1)).finrank_le.trans hd)
  omega

/-- The first `d` rows span all rows through index `N`, inclusive. -/
theorem mem_initial (D : V →+ V) (δ : K → K)
    (leibniz : ∀ a v, D (a • v) = δ a • v + a • D v)
    (w : ℕ → K) (step : ∀ j < N, D (R j) = w j • R (j + 1))
    (hw : ∀ j < N, w j ≠ 0) (hd : finrank K V ≤ d) (j : ℕ) (hj : j ≤ N) :
    R j ∈ rows K R d := by
  obtain ⟨n, hn, dep⟩ := exists_dependence R hd
  apply rows_mono hn
  by_cases h : n ≤ N
  · induction j with
    | zero =>
      rcases (Nat.zero_le n).eq_or_lt with he | hl
      · rw [he]
        exact dep
      · exact mem_rows hl
    | succ j ih =>
      apply ((rows K R n).smul_mem_iff (hw j hj)).mp
      rw [← step j hj]
      exact stable D δ leibniz w (fun i hi => step i (hi.trans_le h)) dep (ih (by omega))
  · exact mem_rows (by omega)

/-- A functional vanishing on the initial rows vanishes through the cutoff. -/
theorem annihilates (D : V →+ V) (δ : K → K)
    (leibniz : ∀ a v, D (a • v) = δ a • v + a • D v)
    (w : ℕ → K) (step : ∀ j < N, D (R j) = w j • R (j + 1))
    (hw : ∀ j < N, w j ≠ 0) (hd : finrank K V ≤ d)
    (L : V →ₗ[K] K) (hL : ∀ i < d, L (R i) = 0) (j : ℕ) (hj : j ≤ N) :
    L (R j) = 0 := by
  have hker : rows K R d ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hL i hi
  exact hker (mem_initial D δ leibniz w step hw hd j hj)

/-- Taylor recurrence at an arbitrary starting index `k`. Four consecutive tests
suffice whenever the row space has dimension at most four. -/
theorem four_taylor_rows (D : V →+ V) (δ : K → K)
    (leibniz : ∀ a v, D (a • v) = δ a • v + a • D v)
    (hd : finrank K V ≤ 4) (R : ℕ → V) (k N : ℕ)
    (step : ∀ j, k ≤ j → j < N → D (R j) = ((j + 1 : ℕ) : K) • R (j + 1))
    (hw : ∀ j, k ≤ j → j < N → ((j + 1 : ℕ) : K) ≠ 0)
    (L : V →ₗ[K] K) (hL : ∀ j, k ≤ j → j < k + 4 → L (R j) = 0)
    (j : ℕ) (hj : k ≤ j) (hjN : j ≤ N) : L (R j) = 0 := by
  have h := annihilates (R := fun i => R (k + i)) (N := N - k)
    D δ leibniz (fun i => ((k + i + 1 : ℕ) : K))
    (fun i hi => step (k + i) (by omega) (by omega))
    (fun i hi => hw (k + i) (by omega) (by omega))
    hd L (fun i hi => hL (k + i) (by omega) (by omega)) (j - k) (by omega)
  simpa only [Nat.add_sub_of_le hj] using h

#print axioms stable
#print axioms exists_dependence
#print axioms mem_initial
#print axioms annihilates
#print axioms four_taylor_rows

end ProximityGap.TaylorRowSpan
