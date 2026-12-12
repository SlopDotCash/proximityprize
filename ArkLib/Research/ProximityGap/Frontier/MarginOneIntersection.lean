/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-! # Two outside labels at margin one

The same determinant counts coincidences on the two private sets.
Independence of the affine factors supplies a point separating them,
after interchanging the two labels if necessary.
-/
namespace ArkLib.ProximityGap.Frontier.MarginOneIntersection

open Polynomial Finset

variable {F : Type} [Field F] [DecidableEq F] {d m : ℕ}

/-- The private agreements of different outsiders overlap in at most
`d+1` sites. The private sites are colored by a common set `A` so that
both witnesses evaluated at a shared site use the same polynomial column. -/
theorem private_overlap (P Q R S U V D : F[X])
    (hp : P.natDegree ≤ d) (hr : R.natDegree ≤ d)
    (hu : U.natDegree ≤ 1) (hv : V.natDegree ≤ 1)
    (h₁ : P - Q = D * U) (h₂ : R - S = D * V)
    (hsep : ∃ x : F, U.eval x = 0 ∧ V.eval x ≠ 0)
    (hdis : ∀ x : F, P.eval x = 0 → Q.eval x ≠ 0)
    (A : Set F) (s t : Finset F)
    (hs : ∀ x ∈ s, (x ∈ A → P.eval x = 0) ∧ (x ∉ A → Q.eval x = 0))
    (ht : ∀ x ∈ t, (x ∈ A → R.eval x = 0) ∧ (x ∉ A → S.eval x = 0)) :
    (s ∩ t).card ≤ d + 1 := by
  let J := P * V - R * U
  have jeq : J = Q * V - S * U := by
    have p : P = D * U + Q := (sub_eq_iff_eq_add.mp h₁)
    have r : R = D * V + S := (sub_eq_iff_eq_add.mp h₂)
    dsimp [J]
    rw [p, r]
    ring
  have hne : J ≠ 0 := by
    intro hj
    obtain ⟨x, hx, hy⟩ := hsep
    have eq₁ := congrArg (Polynomial.eval x) hj
    have eq₂ := congrArg (Polynomial.eval x) (jeq.symm.trans hj)
    simp only [J, eval_sub, eval_mul, hx, mul_zero, sub_zero, eval_zero] at eq₁ eq₂
    exact hdis x ((mul_eq_zero.mp eq₁).resolve_right hy)
      ((mul_eq_zero.mp eq₂).resolve_right hy)
  have hdeg : J.natDegree ≤ d + 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le hp hv)
      (natDegree_mul_le_of_le hr hu))
  by_contra! h
  refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' J (s ∩ t) ?_ (hdeg.trans_lt h))
  intro x hx
  obtain ⟨hxs, hxt⟩ := mem_inter.mp hx
  by_cases hA : x ∈ A
  · simp only [J, eval_sub, eval_mul, (hs x hxs).1 hA, (ht x hxt).1 hA, zero_mul, sub_zero]
  · rw [jeq]
    simp only [eval_sub, eval_mul, (hs x hxs).2 hA, (ht x hxt).2 hA, zero_mul, sub_zero]

omit [Field F] in
/-- A second outsider with `2d` hits requires at least `3d-1` private sites. -/
theorem two_outsiders {s t : Finset F} (hs : s.card = 2 * d)
    (ht : t.card = 2 * d) (hcap : (s ∪ t).card ≤ 2 * (m + 1))
    (hov : (s ∩ t).card ≤ d + 1) : 3 * d ≤ 2 * m + 3 := by
  have := card_union_add_card_inter s t
  omega

omit [Field F] in
/-- At rate one quarter and length `3m+2`, two such outsiders are
impossible already for `m>18`. -/
theorem quarter_exclusion {s t : Finset F} (hm : 18 < m)
    (hk : 4 * (d + 1) = 3 * m + 2)
    (hs : s.card = 2 * d) (ht : t.card = 2 * d) (hcap : (s ∪ t).card ≤ 2 * (m + 1))
    (hov : (s ∩ t).card ≤ d + 1) : False := by
  have := two_outsiders hs ht hcap hov
  omega

#print axioms private_overlap
#print axioms two_outsiders
#print axioms quarter_exclusion

end ArkLib.ProximityGap.Frontier.MarginOneIntersection
