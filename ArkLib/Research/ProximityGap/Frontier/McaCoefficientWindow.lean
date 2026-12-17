/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaDivisionDescent
import ArkLib.Research.ProximityGap.Frontier.McaSupportMax
import ArkLib.Research.ProximityGap.Frontier.McaWeightDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.EquivFin

/-! # Successive coefficient restrictions on divided sections

When all differences are multiples of the next power, compare the quotients
only at the coefficients put at risk by the next weight cutoff. A grade
cap on one direction forces termination, while any number of further caps
can reduce the cost at each step.
-/

set_option autoImplicit false
namespace ProximityGap.McaTriangularLayer

open Polynomial
noncomputable section

variable {F : Type*} [Field F]

/-- Strict weight cutoff, including the zero vector at cutoff zero. -/
def Below (D B : ℕ) (p : MvPolynomial Dir F[X]) : Prop := p ≠ 0 → wt D p < B

private def slot (M : Finset (Dir →₀ ℕ)) (gap : ℕ) :
    (↥M × Fin gap) ≃ Fin (M.card * gap) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Each direction monomial costs at most gap coefficients, even for a
window crossing site degree zero. -/
def window (M : Finset (Dir →₀ ℕ)) (D base gap : ℕ)
    (p : MvPolynomial Dir F[X]) (i : Fin (M.card * gap)) : F :=
  let a := (slot M gap).symm i
  (p.coeff a.1.val).coeff (base - grade countJet a.1.val * D + a.2.val)

theorem narrow {M : Finset (Dir →₀ ℕ)} {D B gap : ℕ}
    {h a b : MvPolynomial Dir F[X]}
    (small : Below D (B + gap) (h * (a - b)))
    (support : (a - b).support ⊆ M)
    (same : window M D (B - wt D h) gap a = window M D (B - wt D h) gap b) :
    Below D B (h * (a - b)) := by
  intro hn
  have hh := left_ne_zero_of_mul hn
  have hab := right_ne_zero_of_mul hn
  have high := small hn
  rw [wt_mul D hh hab] at high ⊢
  have low : ∀ d ∈ (a - b).support, wt D h + ((a - b).coeff d).natDegree +
      grade countJet d * D < B := by
    intro d hd
    have le := (wt_le_iff D _ (a - b)).mp le_rfl d hd
    let k := ((a - b).coeff d).natDegree
    let start := B - wt D h - grade countJet d * D
    by_contra! big
    have hj : k - start < gap := by unfold k start; omega
    have he : start + (k - start) = k := by unfold k start; omega
    have hw := congrFun same (slot M gap (⟨d, support hd⟩, ⟨_, hj⟩))
    simp only [window, Equiv.symm_apply_apply] at hw
    have hnz := leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)
    apply hnz
    change ((a - b).coeff d).coeff k = 0
    rw [← he, MvPolynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero]
    exact hw
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hab
  have ht := low d hd
  have bound : wt D (a - b) ≤ B - 1 - wt D h := by
    apply (wt_le_iff D _ _).mpr
    intro u hu
    have := low u hu
    omega
  omega

theorem topGrade_pow_add (w : Dir → ℕ) {f g : MvPolynomial Dir F[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : ℕ) :
    topGrade w (f ^ i * g) = i * topGrade w f + topGrade w g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, topGrade_mul w hf (mul_ne_zero (pow_ne_zero i hf) hg), ih,
      Nat.succ_mul]
    omega

theorem wt_pow_add (D : ℕ) {f g : MvPolynomial Dir F[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : ℕ) :
    wt D (f ^ i * g) = i * wt D f + wt D g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, wt_mul D hf (mul_ne_zero (pow_ne_zero i hf) hg), ih, Nat.succ_mul]
    omega

/-- M i need only cover the monomials surviving after division by the
next power. Its size accounts for a single layer of the total price. -/
theorem find_section [Fintype F] {ι : Type*} (S : Finset (MvPolynomial Dir F[X]))
    (f : MvPolynomial Dir F[X]) (hf : f ≠ 0)
    (D last : ℕ) (cut : ℕ → ℕ) (M : ℕ → Finset (Dir →₀ ℕ))
    (w : ι → Dir → ℕ) (cap : ι → ℕ) (u : ι)
    (bounded : cap u ≤ last) (pos : 0 < topGrade (w u) f)
    (start : ∀ x ∈ S, ∀ y ∈ S, Below D (cut 0) (x - y))
    (caps : ∀ x ∈ S, ∀ y ∈ S, ∀ v, topGrade (w v) (x - y) ≤ cap v)
    (cover : ∀ i < last, ∀ d, (i + 1) * wt D f + grade countJet d * D < cut i →
      (∀ v, (i + 1) * topGrade (w v) f + grade (w v) d ≤ cap v) → d ∈ M i)
    (many : Fintype.card F ^ (∑ i ∈ Finset.range last,
      (M i).card * (cut i - cut (i + 1))) < S.card) :
    ∃ i ≤ last, ∃ x ∈ S, ∃ y ∈ S, ∃ g, x - y = f ^ i * g ∧ ¬ f ∣ g ∧
      Below D (cut i) (x - y) := by
  refine McaDivisionDescent.descend S f last (fun i => Below D (cut i))
    (fun i => (M i).card * (cut i - cut (i + 1)))
    (fun i => window (M i) D (cut (i + 1) - wt D (f ^ (i + 1))) (cut i - cut (i + 1)))
    start ?_ ?_ many
  · rintro x hx y hy ⟨g, hg⟩
    by_contra ne
    have hn : g ≠ 0 := fun hz => ne (sub_eq_zero.mp (by rw [hg, hz, mul_zero]))
    have h := caps x hx y hy u
    rw [hg, topGrade_pow_add _ hf hn] at h
    have := Nat.le_mul_of_pos_right (last + 1) pos
    omega
  · intro i hi x hx y hy a b he hk same
    rw [he] at hk ⊢
    refine narrow ?_ ?_ same
    · intro hn
      have := hk hn
      omega
    · intro d hd
      have hn := MvPolynomial.support_nonempty.mp ⟨d, hd⟩
      refine cover i hi d ?_ ?_
      · have hs := hk (mul_ne_zero (pow_ne_zero _ hf) hn)
        rw [wt_pow_add _ hf hn] at hs
        have := (wt_le_iff D _ (a - b)).mp le_rfl d hd
        omega
      · intro v
        have hc := caps x hx y hy v
        rw [he, topGrade_pow_add _ hf hn] at hc
        exact (Nat.add_le_add_left
          ((topGrade_le_iff (w v) _ (a - b)).mp le_rfl d hd) _).trans hc

end
end ProximityGap.McaTriangularLayer
