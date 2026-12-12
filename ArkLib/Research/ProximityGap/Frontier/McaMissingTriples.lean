/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.FiniteDomainQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Missing triples at the half-rate predecessor

The incidence argument takes the load estimate as input. The polynomial argument
recovers the cancelling scalar from two affine explanations on disjoint blocks.
See `docs/research/proximity-gap/mca-missing-triples.md` for the application.
-/

namespace ProximityGap.McaMissingTriples

open Finset Polynomial

section Counting

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

/-- Count incidences on a union of sites, charging the affine class exactly. -/
theorem incidence (S A : Finset I) (U : Finset X) (D : I → Finset X)
    {e b r : ℕ} (hA : A ⊆ S)
    (loads : ∀ x ∈ U, b ≤ (S.filter fun i => x ∈ D i).card)
    (inside : ∀ i ∈ A, (U ∩ D i).card = e)
    (outside : ∀ i ∈ S \ A, (U ∩ D i).card ≤ r - 3) :
    b * U.card ≤ A.card * e + (S.card - A.card) * (r - 3) := by
  classical
  calc
    _ = ∑ _x ∈ U, b := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ U, (S.filter fun i => x ∈ D i).card := sum_le_sum loads
    _ = ∑ i ∈ S, (U ∩ D i).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have hi : (U.filter fun x => x ∈ D i) = U ∩ D i := by ext; simp
      rw [← hi, card_filter]
    _ = (∑ i ∈ A, (U ∩ D i).card) + ∑ i ∈ S \ A, (U ∩ D i).card := by
      rw [add_comm, sum_sdiff hA]
    _ ≤ (∑ _i ∈ A, e) + ∑ _i ∈ S \ A, (r - 3) :=
      Nat.add_le_add (sum_le_sum fun i hi => (inside i hi).le) (sum_le_sum outside)
    _ = _ := by simp [card_sdiff_of_subset hA]

omit [DecidableEq I] in
/-- The omitted sets of different challenges in the same class are disjoint. -/
theorem omission_count (A : Finset I) (U : Finset X) (D : I → Finset X)
    {r : ℕ} (sizes : ∀ i ∈ A, (U \ D i).card = r)
    (once : ∀ x ∈ U, ∀ i ∈ A, ∀ j ∈ A, x ∉ D i → x ∉ D j → i = j) :
    A.card * r ≤ U.card := by
  have hd : (A : Set I).PairwiseDisjoint (fun i => U \ D i) := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hxi hxj
    exact hn (once x (mem_sdiff.mp hxi).1 i hi j hj (mem_sdiff.mp hxi).2 (mem_sdiff.mp hxj).2)
  have hs : A.biUnion (fun i => U \ D i) ⊆ U := by
    intro x hx
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp h).1
  have h := card_le_card hs
  rw [card_biUnion hd, sum_congr rfl sizes] at h
  simpa using h

end Counting

section Bounds

variable {e r b d m l : ℕ}

/-- Eliminate the number of labels on the affine line. The additive form
avoids truncated subtraction on the left of inequality (1). -/
theorem eliminate (hr : 3 ≤ r) (he : r ≤ e) (hd : d ≤ m)
    (omissions : d * r ≤ e + r)
    (count : b * (e + r) ≤ d * e + (m - d) * (r - 3)) :
    (e + r) * ((b + 1) * r) + 3 * m * r ≤
      (e + r) * (e + 3) + m * r * r := by
  have h₁ := Nat.mul_le_mul_right r count
  have h₂ := Nat.mul_le_mul_right (e + 3 - r) omissions
  have hm : m - d + d = m := Nat.sub_add_cancel hd
  have h3 : r - 3 + 3 = r := Nat.sub_add_cancel hr
  have h4 : e + 3 - r + r = e + 3 := Nat.sub_add_cancel (by omega)
  nlinarith only [h₁, h₂, congrArg (fun t => t * r * (r - 3)) hm,
    congrArg (fun t => (m * r) * t) h3, congrArg (fun t => d * r * t) h3,
    congrArg (fun t => d * r * t) h4, congrArg (fun t => (e + r) * t) h4]

/-- At saturation the overlap inequality factors exactly. -/
theorem saturated (hr : 3 ≤ r) (he : r ≤ 3 * l) (hd : d ≤ 3 * (l + 1))
    (omissions : d * r ≤ 3 * l + r)
    (count : l * (3 * l + r) ≤ d * (3 * l) + (3 * (l + 1) - d) * (r - 3)) :
    r = 3 ∨ 3 * l ≤ 2 * r := by
  have h := eliminate hr he hd omissions count
  by_contra! hn
  have hpos := Nat.mul_lt_mul_of_pos_left hn.2 (show 0 < l + 1 by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right (show 3 < r by omega)
    (show 0 < (l + 1) * (3 * l) - (l + 1) * (2 * r) by omega)
  have hdiff := Nat.sub_add_cancel hpos.le
  nlinarith only [h, hmul, hdiff, congrArg (fun t => t * r) hdiff]

/-- A pair meeting in at least a third of a support inside a small component
forces three omissions even with one lost incidence per site. -/
theorem small_component (hl : 24 ≤ l) (hr : 3 ≤ r) (he : r ≤ 2 * l)
    (hd : d ≤ m) (hm : m ≤ 2 * (l + 1))
    (omissions : d * r ≤ 3 * l + r)
    (count : (l - 1) * (3 * l + r) ≤ d * (3 * l) + (m - d) * (r - 3)) :
    r = 3 := by
  have h := eliminate hr (show r ≤ 3 * l by omega) hd omissions count
  rw [Nat.sub_add_cancel (show 1 ≤ l by omega)] at h
  by_contra hne
  have hm' := Nat.mul_le_mul_right (r * (r - 3)) hm
  have h₁ : (l + 1) * (r - 3) * (3 * l - r) ≤ r * (3 * l + r) := by
    have h3 := Nat.sub_add_cancel hr
    have h4 := Nat.sub_add_cancel (show r ≤ 3 * l by omega)
    nlinarith only [h, hm', congrArg (fun t => m * r * t) h3,
      congrArg (fun t => (l + 1) * (3 * l + r) * t) h3,
      congrArg (fun t => (l + 1) * (r - 3) * t) h4]
  have h₂ := Nat.mul_le_mul_right (3 * l + r) (show r ≤ 4 * (r - 3) by omega)
  have h₃ := Nat.le_of_mul_le_mul_left (show
      (r - 3) * ((l + 1) * (3 * l - r)) ≤ (r - 3) * (4 * (3 * l + r)) by nlinarith only [h₁, h₂])
      (show 0 < r - 3 by omega)
  have h₄ := Nat.mul_le_mul (show 25 ≤ l + 1 by omega) (show l ≤ 3 * l - r by omega)
  omega

end Bounds

section Cubic

variable {F : Type*} [Field F]

/-- Two affine message families coincide as pairs on S. At a site outside S
where they coincide at just one scalar, a single rational function recovers
that scalar. Only three degrees remain after common roots are removed. -/
theorem recover_cubic (S : Finset F) (A B C D : F[X])
    (deg₀ : (C - A).natDegree ≤ S.card + 3) (deg₁ : (B - D).natDegree ≤ S.card + 3)
    (agree₀ : ∀ x ∈ S, A.eval x = C.eval x) (agree₁ : ∀ x ∈ S, B.eval x = D.eval x) :
    ∃ P Q : F[X], P.natDegree ≤ 3 ∧ Q.natDegree ≤ 3 ∧
      ∀ x t : F, B.eval x ≠ D.eval x →
        A.eval x + t * B.eval x = C.eval x + t * D.eval x →
          Q.eval x ≠ 0 ∧ P.eval x / Q.eval x = t := by
  have h₀ : ZeroOn S (C - A) := fun x hx => by rw [eval_sub, agree₀ x hx, sub_self]
  have h₁ : ZeroOn S (B - D) := fun x hx => by rw [eval_sub, agree₁ x hx, sub_self]
  obtain ⟨P, ⟨hp, dp⟩, _⟩ := h₀.existsUnique_quotient
  obtain ⟨Q, ⟨hq, dq⟩, _⟩ := h₁.existsUnique_quotient
  refine ⟨P, Q, by omega, by omega, ?_⟩
  intro x t hne heq
  have hp' := congrArg (eval x) hp
  have hq' := congrArg (eval x) hq
  simp only [eval_sub, eval_mul] at hp' hq'
  have nz : Q.eval x * (Lagrange.nodal S id).eval x ≠ 0 := hq' ▸ sub_ne_zero.mpr hne
  obtain ⟨nq, nh⟩ := mul_ne_zero_iff.mp nz
  refine ⟨nq, (div_eq_iff nq).mpr (mul_right_cancel₀ nh ?_)⟩
  rw [mul_assoc, ← hp', ← hq']
  linear_combination -heq

end Cubic

#print axioms incidence
#print axioms omission_count
#print axioms saturated
#print axioms small_component
#print axioms recover_cubic

end ProximityGap.McaMissingTriples
