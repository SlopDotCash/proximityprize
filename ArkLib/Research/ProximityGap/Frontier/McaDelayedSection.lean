/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaCoefficientWindow
import ArkLib.Research.ProximityGap.Frontier.McaPartialRestoration

/-! # A single stopped auxiliary for all marked messages

Take a finite collection satisfying the original contact conditions. Pay
first for the initial weight reduction, then only for layers after the
delay. The same quotient and the same number of divisions work at every
message on the equation, even if the multiplicity varies.
-/

set_option autoImplicit false
namespace ProximityGap.McaTriangularLayer

open Polynomial
open McaTaylorRestoration (expand)
noncomputable section
variable {F : Type*} [Field F]

/-- Upper weight limit after i divisions when the first S are free. -/
def limit (m A D μ S i : ℕ) : ℕ :=
  m * A - ((μ - 1) + (i - S)) * (A - D)

private theorem gap_bound (m A D μ S i : ℕ) :
    limit m A D μ S i - limit m A D μ S (i + 1) ≤
      if i < S then 0 else A - D := by
  unfold limit
  split
  · next hi =>
      rw [Nat.sub_eq_zero_of_le hi.le, Nat.sub_eq_zero_of_le hi, Nat.sub_self]
  · next hi =>
      rw [show i + 1 - S = (i - S) + 1 by omega, ← Nat.add_assoc, Nat.succ_mul]
      omega

private theorem wt_one (F : Type*) [Field F] (D : ℕ) :
    wt D (1 : MvPolynomial Dir F[X]) = 0 := by
  have h := wt_mul D (one_ne_zero (α := MvPolynomial Dir F[X])) one_ne_zero
  rw [one_mul] at h
  omega

/-- A quotient outside the ideal, with the cost of the initial restriction
and all later coefficient restrictions included in one size inequality. -/
theorem delayed_section [Fintype F] {ι : Type*} (T : Finset (MvPolynomial Dir F[X]))
    (f : MvPolynomial Dir F[X]) (hf : f ≠ 0)
    (m A D μ S last : ℕ) (N : Finset (Dir →₀ ℕ)) (M : ℕ → Finset (Dir →₀ ℕ))
    (w : ι → Dir → ℕ) (cap : ι → ℕ) (u : ι)
    (bounded : cap u ≤ last) (pos : 0 < topGrade (w u) f)
    (start : ∀ x ∈ T, ∀ y ∈ T, Below D (m * A) (x - y) ∧ (x - y).support ⊆ N)
    (caps : ∀ x ∈ T, ∀ y ∈ T, ∀ v, topGrade (w v) (x - y) ≤ cap v)
    (cover : ∀ i < last, ∀ d,
      (i + 1) * wt D f + grade countJet d * D < limit m A D μ S i →
      (∀ v, (i + 1) * topGrade (w v) f + grade (w v) d ≤ cap v) → d ∈ M i)
    (many : Fintype.card F ^ (N.card * ((μ - 1) * (A - D)) +
      ∑ i ∈ Finset.range last, (M i).card * (if i < S then 0 else A - D)) < T.card) :
    ∃ i ≤ last, ∃ x ∈ T, ∃ y ∈ T, ∃ g, x - y = f ^ i * g ∧ ¬ f ∣ g ∧
      Below D (limit m A D μ S i) (x - y) := by
  let B := limit m A D μ S 0
  let fee := (μ - 1) * (A - D)
  obtain ⟨U, sub, hsize, same⟩ := McaDivisionDescent.large_fibre T
    (window N D B fee)
  have small : ∀ x ∈ U, ∀ y ∈ U, Below D B (x - y) := by
    intro x hx y hy
    obtain ⟨hw, hs⟩ := start x (sub hx) y (sub hy)
    have h : Below D B (1 * (x - y)) := by
      refine narrow (M := N) (gap := fee) ?_ hs ?_
      · rw [one_mul]
        intro hn
        have := hw hn
        simp only [B, limit, Nat.zero_sub, add_zero, fee]
        omega
      · rw [wt_one, Nat.sub_zero]
        exact same x hx y hy
    rwa [one_mul] at h
  have count : Fintype.card F ^ (∑ i ∈ Finset.range last, (M i).card *
      (limit m A D μ S i - limit m A D μ S (i + 1))) < U.card := by
    rw [pow_add] at many
    have h := lt_of_lt_of_le many hsize
    apply lt_of_le_of_lt _ (Nat.lt_of_mul_lt_mul_left h)
    exact Nat.pow_le_pow_right (Fintype.card_pos) (Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (gap_bound m A D μ S i))
  obtain ⟨i, hi, x, hx, y, hy, g, eq, nd, bound⟩ :=
    find_section U f hf D last (limit m A D μ S) M w cap u bounded pos small
      (fun x hx y hy => caps x (sub hx) y (sub hy)) cover count
  exact ⟨i, hi, x, sub hx, y, sub hy, g, eq, nd, bound⟩

/-- The output of delayed_section gives the product bound on *any*
marked message on f. No regularity is required of that message. -/
theorem stopped_at_message (sites : Finset F) (b s : F → F) (z : F) (P : F[X])
    {m D μ S i j : ℕ} (hD : D ≤ sites.card) (hP : P.natDegree ≤ D)
    (hit : ∀ x ∈ sites, P.eval x = b x + s x * z) (l : Dir)
    {f g x y : MvPolynomial Dir F[X]} (hf : f ≠ 0)
    (hv : MvPolynomial.eval (jetPoint z P) f = 0)
    (lt : S < μ) (enough : min i S * min i S ≤ μ * j)
    (eq : x - y = f ^ i * g) (nd : ¬ f ∣ g)
    (bound : Below D (limit m sites.card D μ S i) (x - y))
    (contact : ∀ a ∈ sites, ∀ r ∈ ({x, y} : Set (MvPolynomial Dir F[X])),
      MvPolynomial.C ((X - C a) ^ m) ∣ freeChart (X - C a) (C (b a)) (C (s a)) r) :
    ∃ u : ℕ, μ - min i S ≤ (expand (jetPoint z P) f).rootMultiplicity 0 * u ∧
      X ^ u ∣ expand (jetPoint z P) ((MvPolynomial.pderiv l f) ^ (j + (i - S)) * g) := by
  have hg : g ≠ 0 := fun h => nd (by rw [h]; exact dvd_zero f)
  have hn : x - y ≠ 0 := by rw [eq]; exact mul_ne_zero (pow_ne_zero i hf) hg
  have h := bound hn
  unfold limit at h
  refine McaPartialRestoration.at_message sites b s z P (N := wt D (x - y)) (m := m)
    (μ := μ) (q := i - S) (t := min i S) hD hP hit l hf hv (by omega) enough ?_ ?_ ?_
  · rw [show i - S + min i S = i by omega, ← eq]
    exact (wt_le_iff D _ _).mp le_rfl
  · rw [show μ + (i - S) - 1 = μ - 1 + (i - S) by omega]
    omega
  · intro a ha
    rw [show i - S + min i S = i by omega, ← eq, map_sub]
    exact dvd_sub (contact a ha x (by simp)) (contact a ha y (by simp))

end
end ProximityGap.McaTriangularLayer
