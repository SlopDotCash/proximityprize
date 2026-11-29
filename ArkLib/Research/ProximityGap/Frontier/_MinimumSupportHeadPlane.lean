/-
Copyright (c) 2026 Mikhail Izhutkin. All rights reserved.
Released under both MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Mikhail Izhutkin (mashingaan)
-/
import ArkLib.Research.ProximityGap.Frontier._IncidenceTripleMass
import ArkLib.Research.ProximityGap.Frontier._PairUnionMomentMean
import ArkLib.Research.ProximityGap.Frontier._RichPencilDisjoint
import ArkLib.Research.ProximityGap.Frontier._IncidenceConstantLineCap
import ArkLib.Research.ProximityGap.Frontier._IncidenceDistinctTripleMoment
import CompPoly.ToMathlib.Polynomial.Roots
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Affine heads on a minimum-distance support

Relative to a code pencil agreeing with the received pencil off a minimum
support, every decoded head with errors in that support differs by a scalar
multiple of one residual codeword. Agreement at any coordinate of the support
then cuts a single affine line in the resulting two-parameter family.
-/

open scoped BigOperators Polynomial

set_option autoImplicit false

namespace ProximityGap.MinimumSupportHeadPlane

/-- A nonzero word on a minimum support spans all codewords on that support. -/
theorem residual_on_minimum_support {F X : Type*} [Field F] [DecidableEq X]
    (C : Submodule F (X → F)) (S : Finset X) (D : ℕ) (hS : S.card = D)
    (hdist : ∀ v ∈ C, ∀ B : Finset X, B.card < D → (∀ x ∉ B, v x = 0) → v = 0)
    (v w : X → F) (hv : v ∈ C) (hw : w ∈ C) (hv0 : v ≠ 0)
    (hvS : ∀ x ∉ S, v x = 0) (hwS : ∀ x ∉ S, w x = 0) :
    (∀ x ∈ S, v x ≠ 0) ∧ ∃ a : F, w = a • v := by
  classical
  have vanishes {z : X → F} (hz : z ∈ C) (hzS : ∀ x ∉ S, z x = 0)
      {p : X} (hp : p ∈ S) (hzp : z p = 0) : z = 0 := by
    refine hdist z hz (S.erase p) ?_ ?_
    · rw [Finset.card_erase_of_mem hp, hS]
      have hc := Finset.card_pos.mpr ⟨p, hp⟩
      omega
    · intro x hx
      by_cases hxp : x = p
      · subst x
        exact hzp
      · exact hzS x (fun hxS => hx (Finset.mem_erase.mpr ⟨hxp, hxS⟩))
  have hvnz : ∀ x ∈ S, v x ≠ 0 := fun x hx h => hv0 (vanishes hv hvS hx h)
  have hSnonempty : S.Nonempty := by
    by_contra h
    apply hv0
    funext x
    exact hvS x (fun hx => h ⟨x, hx⟩)
  obtain ⟨p, hp⟩ := hSnonempty
  let a := w p / v p
  refine ⟨hvnz, a, sub_eq_zero.mp (vanishes (C.sub_mem hw (C.smul_mem a hv)) ?_ hp ?_)⟩
  · intro x hx
    simp [Pi.sub_apply, Pi.smul_apply, hvS x hx, hwS x hx]
  · change w p - a * v p = 0
    rw [show a * v p = w p from div_mul_cancel₀ _ (hvnz p hp), sub_self]

/-- All decoded heads supported relative to one code pencil have the same residual direction. -/
theorem affine_heads_on_minimum_support {F X I : Type*} [Field F] [DecidableEq X]
    (C : Submodule F (X → F)) (S : Finset X) (D : ℕ) (hS : S.card = D)
    (hdist : ∀ v ∈ C, ∀ B : Finset X, B.card < D → (∀ x ∉ B, v x = 0) → v = 0)
    (U V v : X → F) (hU : U ∈ C) (hV : V ∈ C) (hv : v ∈ C) (hv0 : v ≠ 0)
    (hvS : ∀ x ∉ S, v x = 0) (γ : I → F) (w : I → X → F) (hw : ∀ i, w i ∈ C)
    (hoff : ∀ i x, x ∉ S → w i x = U x + γ i * V x) :
    (∀ x ∈ S, v x ≠ 0) ∧ ∃ a : I → F, ∀ i, w i = U + γ i • V + a i • v := by
  classical
  have hfull := (residual_on_minimum_support C S D hS hdist v v hv hv hv0 hvS hvS).1
  refine ⟨hfull, ?_⟩
  have hfit (i : I) : ∃ a : F, w i = U + γ i • V + a • v := by
    let r := w i - (U + γ i • V)
    have hr : r ∈ C := C.sub_mem (hw i) (C.add_mem hU (C.smul_mem (γ i) hV))
    have hrS (x : X) (hx : x ∉ S) : r x = 0 := by
      change w i x - (U x + γ i * V x) = 0
      rw [hoff i x hx, sub_self]
    obtain ⟨a, ha⟩ := (residual_on_minimum_support C S D hS hdist v r hv hr hv0 hvS hrS).2
    exact ⟨a, (sub_eq_iff_eq_add.mp ha).trans (add_comm _ _)⟩
  choose a ha using hfit
  exact ⟨a, ha⟩

/-- The agreement condition on one coordinate is affine in the head parameter. -/
theorem agreement_on_residual_line {F : Type*} [Field F]
    (u₀ u₁ U V v γ a : F) (hv : v ≠ 0) :
    U + γ * V + a * v = u₀ + γ * u₁ ↔
      a = (u₀ - U) / v + γ * ((u₁ - V) / v) := by
  rw [← mul_div_assoc, ← add_div, eq_div_iff hv]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- The two cross triples force separation between the original triple supports. -/
theorem support_symmetric_difference_bound {X : Type*} [Fintype X] [DecidableEq X]
    (A B C E : Finset X) (D t : ℕ)
    (hA : A.card ≤ t) (hB : B.card ≤ t) (hC : C.card ≤ t) (hE : E.card ≤ t)
    (hACE : D ≤ ((A ∪ C) ∪ E).card) (hBCE : D ≤ ((B ∪ C) ∪ E).card) :
    2 * D ≤ 4 * t + (((A ∪ B) ∪ C) \ ((A ∪ B) ∪ E)).card +
      (((A ∪ B) ∪ E) \ ((A ∪ B) ∪ C)).card := by
  classical
  let S := (A ∪ B) ∪ C
  let T := (A ∪ B) ∪ E
  have charge (x : X) :
      (if x ∈ (A ∪ C) ∪ E then 1 else 0) + (if x ∈ (B ∪ C) ∪ E then 1 else 0) ≤
        (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) +
        (if x ∈ C then 1 else 0) + (if x ∈ E then 1 else 0) +
        (if x ∈ S \ T then 1 else 0) + (if x ∈ T \ S then 1 else 0) := by
    by_cases ha : x ∈ A
    all_goals by_cases hb : x ∈ B
    all_goals by_cases hc : x ∈ C
    all_goals by_cases he : x ∈ E
    all_goals simp [S, T, Finset.mem_union, Finset.mem_sdiff, ha, hb, hc, he]
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ ↦ charge x)
  have count (P : Finset X) : (∑ x : X, if x ∈ P then 1 else 0) = P.card := by simp
  simp only [Finset.sum_add_distrib, count] at summed
  change 2 * D ≤ 4 * t + (S \ T).card + (T \ S).card
  omega

/-- Near-minimal triple supports sharing an edge have a large one-sided difference. -/
theorem near_minimal_support_separation {X : Type*} [Fintype X] [DecidableEq X]
    (A B C E : Finset X) (D t J : ℕ)
    (hA : A.card ≤ t) (hB : B.card ≤ t) (hC : C.card ≤ t) (hE : E.card ≤ t)
    (hACE : D ≤ ((A ∪ C) ∪ E).card) (hBCE : D ≤ ((B ∪ C) ∪ E).card)
    (hABC : D ≤ ((A ∪ B) ∪ C).card) (hABE : ((A ∪ B) ∪ E).card ≤ D + J) :
    2 * D ≤ 4 * t + J + 2 * (((A ∪ B) ∪ C) \ ((A ∪ B) ∪ E)).card := by
  classical
  let S := (A ∪ B) ∪ C
  let T := (A ∪ B) ∪ E
  have hsep := support_symmetric_difference_bound A B C E D t hA hB hC hE hACE hBCE
  change 2 * D ≤ 4 * t + (S \ T).card + (T \ S).card at hsep
  change D ≤ S.card at hABC
  change T.card ≤ D + J at hABE
  change 2 * D ≤ 4 * t + J + 2 * (S \ T).card
  have split (P Q : Finset X) : (P \ Q).card + (P ∩ Q).card = P.card := by
    have h : P \ (P ∩ Q) = P \ Q := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← h]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have splitS := split S T
  have splitT := split T S
  rw [Finset.inter_comm T S] at splitT
  omega

/-- Tight triples sharing an edge separate by the distance margin. -/
theorem tight_support_separation {X : Type*} [Fintype X] [DecidableEq X]
    (A B C E : Finset X) (D t : ℕ)
    (hA : A.card ≤ t) (hB : B.card ≤ t) (hC : C.card ≤ t) (hE : E.card ≤ t)
    (hACE : D ≤ ((A ∪ C) ∪ E).card) (hBCE : D ≤ ((B ∪ C) ∪ E).card)
    (hABC : ((A ∪ B) ∪ C).card = D) (hABE : ((A ∪ B) ∪ E).card = D) :
    D ≤ 2 * t + (((A ∪ B) ∪ C) \ ((A ∪ B) ∪ E)).card := by
  have h := near_minimal_support_separation A B C E D t 0 hA hB hC hE hACE hBCE
    hABC.ge (by simpa using hABE.le)
  omega

/-- Removing prescribed roots leaves a factor of degree at most the support excess. -/
theorem residual_nodal_quotient_of_degree_band {F X : Type*} [Field F] [DecidableEq X]
    (z : X ↪ F) (G B : Finset X) (v : F[X]) (hv : v ≠ 0) (J : ℕ)
    (hdeg : v.natDegree ≤ (G \ B).card + J)
    (hroot : ∀ x ∈ G \ B, v.eval (z x) = 0) :
    ∃ R : F[X], R ≠ 0 ∧ R.natDegree ≤ J ∧
      v = Lagrange.nodal (G \ B) z * R := by
  classical
  obtain ⟨R, hR⟩ : Lagrange.nodal (G \ B) z ∣ v :=
    Polynomial.prod_X_sub_C_dvd (G \ B) z z.injective.injOn v hroot
  have hR0 : R ≠ 0 := by
    intro h
    apply hv
    simp [hR, h]
  have hRdeg : R.natDegree ≤ J := by
    rw [hR, Polynomial.natDegree_mul Lagrange.nodal_ne_zero hR0,
      Lagrange.natDegree_nodal] at hdeg
    omega
  exact ⟨R, hR0, hRdeg, hR⟩

/-- Factor the residual so the quotient stays regular wherever the residual is nonzero. -/
theorem residual_mul_nodal_complement_regular {F X : Type*} [Field F] [DecidableEq X]
    (z : X ↪ F) (G B : Finset X) (hB : B ⊆ G) (v : F[X]) (hv : v ≠ 0) (J : ℕ)
    (hdeg : v.natDegree ≤ (G \ B).card + J)
    (hroot : ∀ x ∈ G \ B, v.eval (z x) = 0) :
    ∃ R : F[X], R ≠ 0 ∧ R.natDegree ≤ J ∧
      v * Lagrange.nodal B z = R * Lagrange.nodal G z ∧
      (∀ x : X, v.eval (z x) ≠ 0 → R.eval (z x) ≠ 0) := by
  obtain ⟨R, hR0, hRdeg, hR⟩ := residual_nodal_quotient_of_degree_band z G B v hv J hdeg hroot
  have hpartition : Lagrange.nodal (G \ B) z * Lagrange.nodal B z =
      Lagrange.nodal G z := Finset.prod_sdiff hB
  refine ⟨R, hR0, hRdeg, by rw [hR, mul_right_comm, hpartition, mul_comm], ?_⟩
  intro x hvx hx
  apply hvx
  rw [hR, Polynomial.eval_mul, hx, mul_zero]

/-- Removing prescribed roots leaves a factor of degree at most the support excess. -/
theorem residual_mul_nodal_complement_of_degree_band {F X : Type*} [Field F] [DecidableEq X]
    (z : X ↪ F) (G B : Finset X) (hB : B ⊆ G) (v : F[X]) (hv : v ≠ 0) (J : ℕ)
    (hdeg : v.natDegree ≤ (G \ B).card + J)
    (hroot : ∀ x ∈ G \ B, v.eval (z x) = 0) :
    ∃ R : F[X], R ≠ 0 ∧ R.natDegree ≤ J ∧
      v * Lagrange.nodal B z = R * Lagrange.nodal G z := by
  obtain ⟨R, hR0, hRdeg, he, _⟩ :=
    residual_mul_nodal_complement_regular z G B hB v hv J hdeg hroot
  exact ⟨R, hR0, hRdeg, he⟩

open Polynomial in
/-- Clearing denominators in an affine relation of three band locators costs at most `3J`. -/
theorem locator_cross_numerator_degree {F : Type*} [Field F]
    (p q r a b c : F[X]) (u v : F) (k J : ℕ)
    (hp : p.natDegree ≤ k + J) (hq : q.natDegree ≤ k + J) (hr : r.natDegree ≤ k + J)
    (ha : a.natDegree ≤ J) (hb : b.natDegree ≤ J) (hc : c.natDegree ≤ J) :
    (C u * p * b * c + C v * q * a * c - r * a * b).natDegree ≤ k + 3 * J := by
  have leftTerm (f g h : F[X]) (w : F)
      (hf : f.natDegree ≤ k + J) (hg : g.natDegree ≤ J) (hh : h.natDegree ≤ J) :
      (C w * f * g * h).natDegree ≤ k + 3 * J := by
    have h₁ : (C w * f).natDegree ≤ (C w).natDegree + f.natDegree := natDegree_mul_le
    have h₂ : (C w * f * g).natDegree ≤ (C w * f).natDegree + g.natDegree := natDegree_mul_le
    have h₃ : (C w * f * g * h).natDegree ≤ (C w * f * g).natDegree + h.natDegree :=
      natDegree_mul_le
    rw [natDegree_C] at h₁
    omega
  have hright : (r * a * b).natDegree ≤ k + 3 * J := by
    have h₁ : (r * a).natDegree ≤ r.natDegree + a.natDegree := natDegree_mul_le
    have h₂ : (r * a * b).natDegree ≤ (r * a).natDegree + b.natDegree := natDegree_mul_le
    omega
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (leftTerm p b c u hp hb hc) (leftTerm q a c v hq ha hc)))
    hright)

open Polynomial in
/-- Clearing the denominators detects an affine relation in any field that
contains the polynomials, in particular their field of fractions. -/
theorem locator_cross_numerator_eq_zero_iff {F K : Type*} [Field F] [Field K]
    (f : F[X] →+* K) (hf : Function.Injective f)
    (p q r a b c : F[X]) (u v : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    C u * p * b * c + C v * q * a * c - r * a * b = 0 ↔
      f (C u) * (f p / f a) + f (C v) * (f q / f b) = f r / f c := by
  have hmap (w : F[X]) (hw : w ≠ 0) : f w ≠ 0 := by
    intro h
    exact hw (hf (h.trans f.map_zero.symm))
  have hfa := hmap a ha
  have hfb := hmap b hb
  have hfc := hmap c hc
  let N := C u * p * b * c + C v * q * a * c - r * a * b
  have hmul : f N =
      (f (C u) * (f p / f a) + f (C v) * (f q / f b) - f r / f c) *
        (f a * f b * f c) := by
    simp only [N, map_add, map_mul, map_sub]
    field_simp [hfa, hfb, hfc] <;> ring
  change N = 0 ↔ _
  rw [← hf.eq_iff, f.map_zero, hmul, mul_eq_zero]
  simp [hfa, hfb, hfc, sub_eq_zero]

open Polynomial in
/-- Common agreements at regular evaluation points are roots of the cleared numerator. -/
theorem locator_common_agreement_bound {F X : Type*} [Field F] [DecidableEq X]
    (z : X ↪ F) (S : Finset X) (p q r a b c : F[X]) (u v : F) (k J : ℕ)
    (hp : p.natDegree ≤ k + J) (hq : q.natDegree ≤ k + J) (hr : r.natDegree ≤ k + J)
    (ha : a.natDegree ≤ J) (hb : b.natDegree ≤ J) (hc : c.natDegree ≤ J)
    (hne : C u * p * b * c + C v * q * a * c - r * a * b ≠ 0)
    (hag : ∀ x ∈ S, a.eval (z x) ≠ 0 ∧ b.eval (z x) ≠ 0 ∧ c.eval (z x) ≠ 0 ∧
      u * (p.eval (z x) / a.eval (z x)) + v * (q.eval (z x) / b.eval (z x)) =
        r.eval (z x) / c.eval (z x)) : S.card ≤ k + 3 * J := by
  classical
  let N := C u * p * b * c + C v * q * a * c - r * a * b
  have hN : N ≠ 0 := hne
  have hdeg : N.natDegree ≤ k + 3 * J :=
    locator_cross_numerator_degree p q r a b c u v k J hp hq hr ha hb hc
  have hroot (x : X) (hx : x ∈ S) : N.eval (z x) = 0 := by
    obtain ⟨hax, hbx, hcx, he⟩ := hag x hx
    simp only [N, eval_sub, eval_add, eval_mul, eval_C]
    apply sub_eq_zero.mpr
    calc
      u * p.eval (z x) * b.eval (z x) * c.eval (z x) +
          v * q.eval (z x) * a.eval (z x) * c.eval (z x) =
          (u * (p.eval (z x) / a.eval (z x)) + v * (q.eval (z x) / b.eval (z x))) *
            (a.eval (z x) * b.eval (z x) * c.eval (z x)) := by
        field_simp [hax, hbx] <;> ring
      _ = r.eval (z x) * a.eval (z x) * b.eval (z x) := by
        rw [he]
        field_simp [hcx] <;> ring
  obtain ⟨R, hR⟩ : Lagrange.nodal S z ∣ N :=
    prod_X_sub_C_dvd S z z.injective.injOn N hroot
  have hR0 : R ≠ 0 := by
    intro h
    apply hN
    simp [hR, h]
  rw [hR, natDegree_mul Lagrange.nodal_ne_zero hR0, Lagrange.natDegree_nodal] at hdeg
  omega

open Polynomial in
/-- A shared regular zero of two collinear rational locators is a zero of the third numerator. -/
theorem locator_collinear_numerator_root {F : Type*} [Field F]
    (p q r a b c : F[X]) (u v x : F)
    (hzero : C u * p * b * c + C v * q * a * c - r * a * b = 0)
    (hp : p.eval x = 0) (hq : q.eval x = 0)
    (ha : a.eval x ≠ 0) (hb : b.eval x ≠ 0) : r.eval x = 0 := by
  have h := congrArg (fun f : F[X] => f.eval x) hzero
  simpa [hp, hq, ha, hb, mul_eq_zero] using h

open Polynomial in
/-- Noncollinear locator fractions can have at most `k + 3J` simultaneous
regular agreements with an affine received word. -/
theorem locator_fraction_common_agreement_bound {F K X : Type*}
    [Field F] [Field K] [DecidableEq X]
    (f : F[X] →+* K) (hf : Function.Injective f)
    (z : X ↪ F) (S : Finset X) (p q r a b c : F[X]) (u v : F) (k J : ℕ)
    (hp : p.natDegree ≤ k + J) (hq : q.natDegree ≤ k + J) (hr : r.natDegree ≤ k + J)
    (ha : a.natDegree ≤ J) (hb : b.natDegree ≤ J) (hc : c.natDegree ≤ J)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hnoncol : f (C u) * (f p / f a) + f (C v) * (f q / f b) ≠ f r / f c)
    (hag : ∀ x ∈ S, a.eval (z x) ≠ 0 ∧ b.eval (z x) ≠ 0 ∧ c.eval (z x) ≠ 0 ∧
      u * (p.eval (z x) / a.eval (z x)) + v * (q.eval (z x) / b.eval (z x)) =
        r.eval (z x) / c.eval (z x)) : S.card ≤ k + 3 * J := by
  apply locator_common_agreement_bound z S p q r a b c u v k J hp hq hr ha hb hc _ hag
  exact fun h => hnoncol ((locator_cross_numerator_eq_zero_iff f hf
    p q r a b c u v ha0 hb0 hc0).mp h)

open Polynomial in
/-- On an affine line of locator fractions, two regular numerator zeros
at a point force the same numerator zero for each remaining fraction. -/
theorem locator_fraction_collinear_numerator_root {F K : Type*} [Field F] [Field K]
    (f : F[X] →+* K) (hf : Function.Injective f)
    (p q r a b c : F[X]) (u v x : F) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hcol : f (C u) * (f p / f a) + f (C v) * (f q / f b) = f r / f c)
    (hp : p.eval x = 0) (hq : q.eval x = 0)
    (ha : a.eval x ≠ 0) (hb : b.eval x ≠ 0) : r.eval x = 0 := by
  exact locator_collinear_numerator_root p q r a b c u v x
    ((locator_cross_numerator_eq_zero_iff f hf p q r a b c u v ha0 hb0 hc0).mpr hcol)
    hp hq ha hb

open Polynomial in
/-- The common-root condition in the sponsor line cap follows from the
affine relation among the fractions and regularity at numerator zeros. -/
theorem locator_roots_share_on_fraction_line {I X F K : Type*}
    [Field F] [Field K] [DecidableEq X]
    (line : Finset I) (roots : I → Finset X) (z : X → F)
    (f : F[X] →+* K) (hf : Function.Injective f) (num den : I → F[X])
    (hden : ∀ i ∈ line, den i ≠ 0)
    (hroot : ∀ i ∈ line, ∀ x,
      x ∈ roots i ↔ (num i).eval (z x) = 0)
    (hregular : ∀ i ∈ line, ∀ x ∈ roots i, (den i).eval (z x) ≠ 0)
    (hline : ∀ i ∈ line, ∀ j ∈ line, i ≠ j → ∀ k ∈ line, ∃ u v : F,
      f (C u) * (f (num i) / f (den i)) + f (C v) * (f (num j) / f (den j)) =
        f (num k) / f (den k)) :
    ∀ i ∈ line, ∀ j ∈ line, i ≠ j → ∀ x ∈ roots i, x ∈ roots j →
      ∀ k ∈ line, x ∈ roots k := by
  intro i hi j hj hij x hxi hxj k hk
  obtain ⟨u, v, huv⟩ := hline i hi j hj hij k hk
  apply (hroot k hk x).mpr
  exact locator_fraction_collinear_numerator_root f hf
    (num i) (num j) (num k) (den i) (den j) (den k) u v (z x)
    (hden i hi) (hden j hj) (hden k hk) huv
    ((hroot i hi x).mp hxi) ((hroot j hj x).mp hxj)
    (hregular i hi x hxi) (hregular j hj x hxj)

/-- Root separation on one locator line charges disjoint private roots to
its heads. The shared-root hypothesis is supplied by rational collinearity. -/
theorem locator_line_card_mul_le {I X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset I) (roots : I → Finset X) (l : ℕ) (hS : 1 < S.card)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → l ≤ (roots i \ roots j).card)
    (hshare : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ roots i, x ∈ roots j →
      ∀ k ∈ S, x ∈ roots k) : S.card * l ≤ Fintype.card X := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  let common := roots a ∩ roots b
  let privateRoots := fun i => roots i \ common
  have hcommon (j : I) (hj : j ∈ S) : common ⊆ roots j := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
    exact hshare a ha b hb hab x hxa hxb j hj
  have hprivate (i : I) (hi : i ∈ S) : l ≤ (privateRoots i).card := by
    have hother : ∃ j ∈ S, i ≠ j := by
      by_cases hia : i = a
      · exact ⟨b, hb, fun h => hab (hia.symm.trans h)⟩
      · exact ⟨a, ha, hia⟩
    obtain ⟨j, hj, hij⟩ := hother
    refine (hsep i hi j hj hij).trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hxi, hxj⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxi, fun hc => hxj (hcommon j hj hc)⟩
  have hdisj : (S : Set I).PairwiseDisjoint privateRoots := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hxi, hxc⟩ := Finset.mem_sdiff.mp hx
    have hxj := (Finset.mem_sdiff.mp hy).1
    apply hxc
    exact Finset.mem_inter.mpr ⟨hshare i hi j hj hij x hxi hxj a ha,
      hshare i hi j hj hij x hxi hxj b hb⟩
  calc
    S.card * l = ∑ _i ∈ S, l := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (privateRoots i).card := Finset.sum_le_sum hprivate
    _ = (S.biUnion privateRoots).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card X := Finset.card_le_univ _

/-- Fifteen heads is the maximum on a locator line in the sponsor band,
when all cross triples used in support separation reach the code distance. -/
theorem first_sponsor_locator_line_cap {I X : Type*} [Fintype X] [DecidableEq X]
    (line : Finset I) (A B : Finset X) (E : I → Finset X) (J : ℕ)
    (hn : Fintype.card X ≤ 1073741824) (hJ : J ≤ 20233794)
    (hA : A.card ≤ 223512374) (hB : B.card ≤ 223512374)
    (hE : ∀ i ∈ line, (E i).card ≤ 223512374)
    (hband : ∀ i ∈ line,
      536870913 ≤ ((A ∪ B) ∪ E i).card ∧ ((A ∪ B) ∪ E i).card ≤ 536870913 + J)
    (hcross : ∀ i ∈ line, ∀ j ∈ line, i ≠ j →
      536870913 ≤ ((A ∪ E i) ∪ E j).card ∧
      536870913 ≤ ((B ∪ E i) ∪ E j).card)
    (hshare : let roots := fun i => E i \ (A ∪ B)
      ∀ i ∈ line, ∀ j ∈ line, i ≠ j → ∀ x ∈ roots i, x ∈ roots j →
        ∀ k ∈ line, x ∈ roots k) :
    line.card ≤ 15 := by
  classical
  by_contra hcap
  let roots := fun i => E i \ (A ∪ B)
  have hsep : ∀ i ∈ line, ∀ j ∈ line, i ≠ j →
      79729268 ≤ (roots i \ roots j).card := by
    intro i hi j hj hij
    obtain ⟨hAij, hBij⟩ := hcross i hi j hj hij
    have h := near_minimal_support_separation A B (E i) (E j)
      536870913 223512374 J hA hB (hE i hi) (hE j hj)
      hAij hBij (hband i hi).1 (hband j hj).2
    have heq : roots i \ roots j = ((A ∪ B) ∪ E i) \ ((A ∪ B) ∪ E j) := by
      ext x
      simp only [roots, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [heq]
    omega
  have hcount := locator_line_card_mul_le line roots 79729268 (by omega) hsep hshare
  omega

/-- A residual with a full set of prescribed roots has a complementary locator. -/
theorem residual_mul_nodal_complement {F X : Type*} [Field F] [DecidableEq X]
    (z : X ↪ F) (G B : Finset X) (hB : B ⊆ G) (v : F[X]) (hv : v ≠ 0)
    (hdeg : v.natDegree ≤ (G \ B).card)
    (hroot : ∀ x ∈ G \ B, v.eval (z x) = 0) :
    ∃ a : F, a ≠ 0 ∧ v * Lagrange.nodal B z = Polynomial.C a * Lagrange.nodal G z := by
  classical
  obtain ⟨R, hR⟩ : Lagrange.nodal (G \ B) z ∣ v :=
    Polynomial.prod_X_sub_C_dvd (G \ B) z z.injective.injOn v hroot
  have hR0 : R ≠ 0 := by
    intro h
    apply hv
    simp [hR, h]
  have hRdeg : R.natDegree = 0 := by
    rw [hR, Polynomial.natDegree_mul Lagrange.nodal_ne_zero hR0,
      Lagrange.natDegree_nodal] at hdeg
    omega
  have hRC := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
  refine ⟨R.coeff 0, ?_, ?_⟩
  · intro h
    exact hR0 (by simpa [h] using hRC)
  · have hpartition : Lagrange.nodal (G \ B) z * Lagrange.nodal B z =
        Lagrange.nodal G z := Finset.prod_sdiff hB
    have hscaled : v = Lagrange.nodal (G \ B) z * Polynomial.C (R.coeff 0) :=
      hR.trans (congrArg (fun f => Lagrange.nodal (G \ B) z * f) hRC)
    rw [hscaled, mul_right_comm, hpartition, mul_comm]

/-- Evaluation of a reciprocal locator on a coordinate explained by the received line. -/
theorem reciprocal_locator_evaluation {F : Type*} [Field F]
    (v L P a delta s : F) (ha : a ≠ 0) (hd : delta ≠ 0)
    (hfactor : v * L = a * P) (hvalue : v = s * delta) :
    s / a * L = P / delta := by
  apply (eq_div_iff hd).mpr
  calc
    (s / a * L) * delta = (1 / a) * (v * L) := by
      rw [hvalue]
      ring
    _ = P := by
      rw [hfactor]
      field_simp

open Polynomial in
/-- On an agreement of two different affine parameters the residual has a
nonzero coefficient. The support factorization then gives a regular locator
value at a coordinate outside the complementary locator's root set. -/
theorem reciprocal_locator_regular_agreement {F : Type*} [Field F]
    (R L P W : F[X]) (x alpha beta u v : F)
    (hfactor : W * L = R * P) (hL : L.eval x ≠ 0)
    (hcorrect : u + beta * v = 0) (hwrong : u + alpha * v ≠ 0)
    (gamma : F) (hgamma : gamma ≠ beta)
    (hag : W.eval x = u + gamma * v) :
    R.eval x ≠ 0 ∧ v ≠ 0 ∧ (gamma - beta) / R.eval x * L.eval x = P.eval x / v := by
  have hv : v ≠ 0 := by
    intro h
    apply hwrong
    simpa [h] using hcorrect
  have hval : W.eval x = (gamma - beta) * v := by
    rw [hag]
    linear_combination hcorrect
  have hf : W.eval x * L.eval x = R.eval x * P.eval x := by
    simpa only [eval_mul] using congrArg (fun f : F[X] => f.eval x) hfactor
  have hR : R.eval x ≠ 0 := by
    intro h
    have hw : W.eval x ≠ 0 := by
      rw [hval]
      exact mul_ne_zero (sub_ne_zero.mpr hgamma) hv
    exact (mul_ne_zero hw hL) (by simpa [h] using hf)
  exact ⟨hR, hv, reciprocal_locator_evaluation _ _ _ _ _ _ hR hv hf hval⟩

open Polynomial in
/-- On the symmetric difference of two error sets the transformed agreement
is affine in the new scalar label, with regular denominator on either side. -/
theorem reciprocal_locator_symmetric_agreement {F : Type*} [Field F] [DecidableEq F]
    (R L P W : F[X]) (x alpha beta gamma u v : F)
    (hfactor : W * L = R * P) (hL : L.eval x ≠ 0)
    (ha : gamma ≠ alpha) (hb : gamma ≠ beta)
    (hag : W.eval x = u + gamma * v)
    (hside : (u + beta * v = 0 ∧ u + alpha * v ≠ 0) ∨
      (u + alpha * v = 0 ∧ u + beta * v ≠ 0)) :
    R.eval x ≠ 0 ∧ v ≠ 0 ∧
      (gamma - beta) / R.eval x * L.eval x =
        (if u + beta * v = 0 then 1 else (gamma - beta) / (gamma - alpha)) *
          (P.eval x / v) := by
  rcases hside with ⟨hcorrect, hwrong⟩ | ⟨hcorrect, hwrong⟩
  · obtain ⟨hR, hv, he⟩ := reciprocal_locator_regular_agreement R L P W x alpha beta u v
      hfactor hL hcorrect hwrong gamma hb hag
    exact ⟨hR, hv, by simpa [hcorrect] using he⟩
  · obtain ⟨hR, hv, he⟩ := reciprocal_locator_regular_agreement R L P W x beta alpha u v
      hfactor hL hcorrect hwrong gamma ha hag
    refine ⟨hR, hv, ?_⟩
    rw [if_neg hwrong, ← he]
    field_simp [hR, sub_ne_zero.mpr ha] <;> ring

open Polynomial in
/-- One choice of denominator works on the entire symmetric difference and
remains nonzero at every nonzero coordinate of the original residual. -/
theorem reciprocal_locator_from_band_residual {F X : Type*}
    [Field F] [DecidableEq F] [DecidableEq X]
    (z : X ↪ F) (G B : Finset X) (hBG : B ⊆ G) (W : F[X]) (hW : W ≠ 0) (J : ℕ)
    (hdeg : W.natDegree ≤ (G \ B).card + J)
    (hroot : ∀ x ∈ G \ B, W.eval (z x) = 0)
    (alpha beta gamma : F) (ha : gamma ≠ alpha) (hb : gamma ≠ beta) :
    ∃ R : F[X], R ≠ 0 ∧ R.natDegree ≤ J ∧
      (∀ x : X, W.eval (z x) ≠ 0 → R.eval (z x) ≠ 0) ∧
      ∀ (x : X), x ∉ G → ∀ (u v : F), W.eval (z x) = u + gamma * v →
        ((u + beta * v = 0 ∧ u + alpha * v ≠ 0) ∨
          (u + alpha * v = 0 ∧ u + beta * v ≠ 0)) →
        R.eval (z x) ≠ 0 ∧ v ≠ 0 ∧
          (gamma - beta) / R.eval (z x) * (Lagrange.nodal B z).eval (z x) =
            (if u + beta * v = 0 then 1 else (gamma - beta) / (gamma - alpha)) *
              ((Lagrange.nodal G z).eval (z x) / v) := by
  obtain ⟨R, hR, hRdeg, hfactor, hregular⟩ :=
    residual_mul_nodal_complement_regular z G B hBG W hW J hdeg hroot
  refine ⟨R, hR, hRdeg, hregular, ?_⟩
  intro x hx u v hag hside
  have hL : (Lagrange.nodal B z).eval (z x) ≠ 0 := by
    simp only [Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro y hy
    exact sub_ne_zero.mpr (fun h => hx (hBG ((z.injective h).symm ▸ hy)))
  exact reciprocal_locator_symmetric_agreement R (Lagrange.nodal B z) (Lagrange.nodal G z)
    W (z x) alpha beta gamma u v hfactor hL ha hb hag hside

/-- The scaled nodal numerator has exactly the prescribed roots among the
evaluation coordinates. Its degree is the number of those roots. -/
theorem reciprocal_locator_numerator_roots {F X : Type*}
    [Field F] [DecidableEq X] (z : X ↪ F) (B : Finset X) (c : F) (hc : c ≠ 0) :
    (Polynomial.C c * Lagrange.nodal B z).natDegree = B.card ∧
    ∀ x : X, x ∈ B ↔ (Polynomial.C c * Lagrange.nodal B z).eval (z x) = 0 := by
  classical
  constructor
  · rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) Lagrange.nodal_ne_zero,
      Polynomial.natDegree_C, Lagrange.natDegree_nodal, zero_add]
  · intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, hc, false_or,
      Lagrange.nodal, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    constructor
    · intro hx
      exact Finset.prod_eq_zero hx (sub_self (z x))
    · intro h
      by_contra hx
      apply (Finset.prod_ne_zero_iff.mpr ?_) h
      intro y hy
      exact sub_ne_zero.mpr fun heq => hx ((z.injective heq).symm ▸ hy)

/-- The residual construction produces a regular locator on its prescribed
numerator roots, with both degree bounds needed by the triple root count. -/
theorem reciprocal_locator_of_support_band {F X : Type*}
    [Field F] [DecidableEq X]
    (z : X ↪ F) (G B : Finset X) (hBG : B ⊆ G)
    (W : F[X]) (hW : W ≠ 0) (k J : ℕ)
    (hdeg : W.natDegree ≤ (G \ B).card + J) (hB : B.card ≤ k + J)
    (hzero : ∀ x ∈ G \ B, W.eval (z x) = 0)
    (hnonzero : ∀ x ∈ B, W.eval (z x) ≠ 0)
    (c : F) (hc : c ≠ 0) :
    ∃ num den : F[X], den ≠ 0 ∧ num.natDegree ≤ k + J ∧ den.natDegree ≤ J ∧
      W * num = den * (Polynomial.C c * Lagrange.nodal G z) ∧
      (∀ x : X, x ∈ B ↔ num.eval (z x) = 0) ∧
      ∀ x ∈ B, den.eval (z x) ≠ 0 := by
  obtain ⟨den, hden, hdenDeg, hfactor, hregular⟩ :=
    residual_mul_nodal_complement_regular z G B hBG W hW J hdeg hzero
  obtain ⟨hnumDeg, hnumRoots⟩ := reciprocal_locator_numerator_roots z B c hc
  refine ⟨Polynomial.C c * Lagrange.nodal B z, den, hden, hnumDeg.le.trans hB,
    hdenDeg, ?_, hnumRoots, fun x hx => hregular x (hnonzero x hx)⟩
  calc
    W * (Polynomial.C c * Lagrange.nodal B z) =
        Polynomial.C c * (W * Lagrange.nodal B z) := by ac_rfl
    _ = Polynomial.C c * (den * Lagrange.nodal G z) := by rw [hfactor]
    _ = den * (Polynomial.C c * Lagrange.nodal G z) := by ac_rfl

/-- Outside the union of the anchor error sets, the code pencil and the
received pencil agree. Therefore the residual zeros there are precisely
the completion's agreement coordinates. -/
theorem locator_residual_zero_off_anchor_errors {F : Type*} [Field F]
    (U V u v alpha beta gamma w : F) (hab : alpha ≠ beta)
    (ha : U + alpha * V = u + alpha * v)
    (hb : U + beta * V = u + beta * v) :
    w - (U + gamma * V) = 0 ↔ w = u + gamma * v := by
  have hz : (beta - alpha) * (V - v) = 0 := by
    linear_combination hb - ha
  have hV : V = v :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab.symm))
  have hU : U = u := by
    rw [hV] at ha
    exact add_right_cancel ha
  rw [sub_eq_zero, hU, hV]

/-- For exact completion errors, the anchor agreement implies both the
prescribed residual roots and nonvanishing on the outer errors. -/
theorem reciprocal_locator_of_exact_errors {F X : Type*}
    [Field F] [DecidableEq X]
    (z : X ↪ F) (G E : Finset X)
    (U V w : F[X]) (u v : X → F) (alpha beta gamma : F)
    (hab : alpha ≠ beta)
    (ha : ∀ x ∈ G, U.eval (z x) + alpha * V.eval (z x) = u x + alpha * v x)
    (hb : ∀ x ∈ G, U.eval (z x) + beta * V.eval (z x) = u x + beta * v x)
    (he : ∀ x : X, x ∈ E ↔ w.eval (z x) ≠ u x + gamma * v x)
    (k J : ℕ) (c : F) (hc : c ≠ 0) :
    let W := w - (U + Polynomial.C gamma * V)
    let B := G ∩ E
    W ≠ 0 → W.natDegree ≤ (G \ B).card + J → B.card ≤ k + J →
    ∃ num den : F[X], den ≠ 0 ∧ num.natDegree ≤ k + J ∧ den.natDegree ≤ J ∧
      W * num = den * (Polynomial.C c * Lagrange.nodal G z) ∧
      (∀ x : X, x ∈ B ↔ num.eval (z x) = 0) ∧
      ∀ x ∈ B, den.eval (z x) ≠ 0 := by
  dsimp only
  intro hW hdeg hB
  let W := w - (U + Polynomial.C gamma * V)
  let B := G ∩ E
  have hz (x : X) (hx : x ∈ G) : W.eval (z x) = 0 ↔ x ∉ E := by
    simp only [W, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [locator_residual_zero_off_anchor_errors _ _ _ _ _ _ _ _ hab (ha x hx) (hb x hx)]
    simp only [he x, not_not]
  apply reciprocal_locator_of_support_band z G B Finset.inter_subset_left W hW k J hdeg hB
    _ _ c hc
  · intro x hx
    obtain ⟨hxG, hxB⟩ := Finset.mem_sdiff.mp hx
    exact (hz x hxG).mpr (fun hxE => hxB (Finset.mem_inter.mpr ⟨hxG, hxE⟩))
  · intro x hx
    obtain ⟨hxG, hxE⟩ := Finset.mem_inter.mp hx
    exact fun h => (hz x hxG).mp h hxE

/-- The support band supplies both degree bounds for the locator
construction. The residual is nonzero when the completion is off the
interpolating code pencil. -/
theorem locator_residual_degree_of_error_union {F X : Type*}
    [Field F] [Fintype X] [DecidableEq X]
    (P E : Finset X) (U V w : F[X]) (gamma : F) (D J : ℕ)
    (hD : D ≤ Fintype.card X)
    (hU : U.natDegree ≤ Fintype.card X - D)
    (hV : V.natDegree ≤ Fintype.card X - D)
    (hw : w.natDegree ≤ Fintype.card X - D)
    (hoff : w ≠ U + Polynomial.C gamma * V)
    (hband : D ≤ (P ∪ E).card ∧ (P ∪ E).card ≤ D + J) :
    let G := Finset.univ \ P
    let B := G ∩ E
    let W := w - (U + Polynomial.C gamma * V)
    W ≠ 0 ∧ W.natDegree ≤ (G \ B).card + J ∧
      D - P.card ≤ B.card ∧ B.card ≤ D - P.card + J := by
  classical
  let G : Finset X := Finset.univ \ P
  let B := G ∩ E
  let W := w - (U + Polynomial.C gamma * V)
  have hmul : (Polynomial.C gamma * V).natDegree ≤ Fintype.card X - D := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simpa using hV
  have hW : W.natDegree ≤ Fintype.card X - D :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hw ((Polynomial.natDegree_add_le _ _).trans (max_le hU hmul)))
  have hB : (P ∪ E) \ P = B := by
    ext x
    simp only [B, G, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
      Finset.mem_univ, true_and]
    tauto
  have hG : G \ B = Finset.univ \ (P ∪ E) := by
    ext x
    simp only [B, G, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
      Finset.mem_univ, true_and]
    tauto
  have hsumB : B.card + P.card = (P ∪ E).card := by
    rw [← hB]
    exact Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
  have hsumG : (G \ B).card + (P ∪ E).card = Fintype.card X := by
    rw [hG, ← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  obtain ⟨hlo, hhi⟩ := hband
  change W ≠ 0 ∧ W.natDegree ≤ (G \ B).card + J ∧
    D - P.card ≤ B.card ∧ B.card ≤ D - P.card + J
  exact ⟨sub_ne_zero.mpr hoff, by omega, by omega, by omega⟩

/-- Construct the regular locator directly from a noncollinear completion
whose total error union lies in the distance band. -/
theorem reciprocal_locator_of_error_union {F X : Type*}
    [Field F] [Fintype X] [DecidableEq X]
    (z : X ↪ F) (P E : Finset X)
    (U V w : F[X]) (u v : X → F) (alpha beta gamma : F)
    (hab : alpha ≠ beta) (hgb : gamma ≠ beta)
    (ha : ∀ x ∉ P, U.eval (z x) + alpha * V.eval (z x) = u x + alpha * v x)
    (hb : ∀ x ∉ P, U.eval (z x) + beta * V.eval (z x) = u x + beta * v x)
    (he : ∀ x : X, x ∈ E ↔ w.eval (z x) ≠ u x + gamma * v x)
    (D J : ℕ) (hD : D ≤ Fintype.card X)
    (hU : U.natDegree ≤ Fintype.card X - D)
    (hV : V.natDegree ≤ Fintype.card X - D)
    (hw : w.natDegree ≤ Fintype.card X - D)
    (hoff : w ≠ U + Polynomial.C gamma * V)
    (hband : D ≤ (P ∪ E).card ∧ (P ∪ E).card ≤ D + J) :
    let G := Finset.univ \ P
    let B := G ∩ E
    let W := w - (U + Polynomial.C gamma * V)
    D - P.card ≤ B.card ∧
    ∃ num den : F[X], den ≠ 0 ∧ num.natDegree ≤ D - P.card + J ∧ den.natDegree ≤ J ∧
      W * num = den * (Polynomial.C (gamma - beta) * Lagrange.nodal G z) ∧
      (∀ x : X, x ∈ B ↔ num.eval (z x) = 0) ∧
      ∀ x ∈ B, den.eval (z x) ≠ 0 := by
  obtain ⟨hW, hdeg, hlo, hhi⟩ :=
    locator_residual_degree_of_error_union P E U V w gamma D J hD hU hV hw hoff hband
  exact ⟨hlo, reciprocal_locator_of_exact_errors z (Finset.univ \ P) E U V w u v
    alpha beta gamma hab
    (fun x hx => ha x (Finset.mem_sdiff.mp hx).2)
    (fun x hx => hb x (Finset.mem_sdiff.mp hx).2)
    he (D - P.card) J (gamma - beta) (sub_ne_zero.mpr hgb) hW hdeg hhi⟩

/-- Errors of a completion outside the anchor union consume at least
`k` of its budget. Every restriction inside the union therefore retains
at least its length minus `t - k` agreements. -/
theorem locator_agreement_card_on_restriction {X : Type*} [DecidableEq X]
    (P E R : Finset X) (k t : ℕ)
    (hR : R ⊆ P) (hE : E.card ≤ t) (hk : k ≤ (E \ P).card) :
    R.card + k ≤ (R \ E).card + t := by
  classical
  have hpart : (E \ P).card + (E ∩ P).card = E.card := by
    have h : E \ (E ∩ P) = E \ P := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← h]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hRpart : (R \ E).card + (R ∩ E).card = R.card := by
    have h : R \ (R ∩ E) = R \ E := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← h]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  have hle : (R ∩ E).card ≤ (E ∩ P).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxR, hxE⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hxE, hR hxR⟩
  omega

/-- The two anchor error budgets leave a symmetric-difference restriction
of the exact length needed by the local cubic bound. -/
theorem locator_restriction_of_anchor_errors {X : Type*} [DecidableEq X]
    (A B : Finset X) (t : ℕ) (hA : A.card ≤ t) (hB : B.card ≤ t) :
    ∃ R : Finset X, R ⊆ (A \ B) ∪ (B \ A) ∧
      R.card = 2 * ((A ∪ B).card - t) := by
  classical
  let P := A ∪ B
  let S := (A \ B) ∪ (B \ A)
  have hAP : P \ A = B \ A := by
    ext x
    simp only [P, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hBP : P \ B = A \ B := by
    ext x
    simp only [P, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hPA : (B \ A).card + A.card = P.card := by
    rw [← hAP]
    exact Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
  have hPB : (A \ B).card + B.card = P.card := by
    rw [← hBP]
    exact Finset.card_sdiff_add_card_eq_card Finset.subset_union_right
  have hdisj : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hS : S.card = (A \ B).card + (B \ A).card :=
    Finset.card_union_of_disjoint hdisj
  have hlen : 2 * (P.card - t) ≤ S.card := by omega
  exact Finset.exists_subset_card_eq hlen

/-- On an agreement coordinate with exactly one agreeing anchor, the
constructed numerator and denominator evaluate to the new affine pencil. -/
theorem locator_fraction_agreement_on_anchor_difference {F : Type*}
    [Field F] [DecidableEq F]
    (num den P W : F[X]) (x alpha beta gamma u v : F)
    (ha : gamma ≠ alpha) (hb : gamma ≠ beta)
    (hfactor : W * num = den * (Polynomial.C (gamma - beta) * P))
    (hnum : num.eval x ≠ 0) (hag : W.eval x = u + gamma * v)
    (hside : (u + beta * v = 0 ∧ u + alpha * v ≠ 0) ∨
      (u + alpha * v = 0 ∧ u + beta * v ≠ 0)) :
    den.eval x ≠ 0 ∧
      num.eval x / den.eval x =
        (if u + beta * v = 0 then 1 else (gamma - beta) / (gamma - alpha)) *
          (P.eval x / v) := by
  have hf := congrArg (Polynomial.eval x) hfactor
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hf
  have solve (delta : F) (hd : delta ≠ 0) (hv : v ≠ 0)
      (hw : W.eval x = delta * v) :
      den.eval x ≠ 0 ∧
        num.eval x / den.eval x = ((gamma - beta) / delta) * (P.eval x / v) := by
    have hden : den.eval x ≠ 0 := by
      intro hzero
      have hprod : W.eval x * num.eval x ≠ 0 := by
        rw [hw]
        exact mul_ne_zero (mul_ne_zero hd hv) hnum
      exact hprod (by simpa [hzero] using hf)
    refine ⟨hden, ?_⟩
    rw [hw] at hf
    field_simp [hden, hd, hv]
    linear_combination hf
  rcases hside with ⟨hcorrect, hwrong⟩ | ⟨hcorrect, hwrong⟩
  · have hv : v ≠ 0 := by
      intro h
      exact hwrong (by simpa [h] using hcorrect)
    obtain ⟨hd, he⟩ := solve (gamma - beta) (sub_ne_zero.mpr hb) hv (by
      rw [hag]
      linear_combination hcorrect)
    exact ⟨hd, by simpa [hcorrect, sub_ne_zero.mpr hb] using he⟩
  · have hv : v ≠ 0 := by
      intro h
      exact hwrong (by simpa [h] using hcorrect)
    exact (by
      simpa only [if_neg hwrong] using
        solve (gamma - alpha) (sub_ne_zero.mpr ha) hv (by
          rw [hag]
          linear_combination hcorrect))

/-- Exact errors give the two possible anchor cases on the symmetric
difference. Both cases use a received pencil independent of the completion. -/
theorem locator_fraction_agreement_of_exact_errors {F X : Type*}
    [Field F] [DecidableEq F] [Fintype X] [DecidableEq X]
    (z : X ↪ F) (A B E : Finset X) (num den U V w : F[X])
    (u v : X → F) (alpha beta gamma : F) (hga : gamma ≠ alpha) (hgb : gamma ≠ beta)
    (ha : ∀ x : X, x ∈ A ↔ U.eval (z x) + alpha * V.eval (z x) ≠ u x + alpha * v x)
    (hb : ∀ x : X, x ∈ B ↔ U.eval (z x) + beta * V.eval (z x) ≠ u x + beta * v x)
    (he : ∀ x : X, x ∈ E ↔ w.eval (z x) ≠ u x + gamma * v x)
    (hroot : ∀ x : X, x ∈ E \ (A ∪ B) ↔ num.eval (z x) = 0)
    (hfactor : (w - (U + Polynomial.C gamma * V)) * num =
      den * (Polynomial.C (gamma - beta) * Lagrange.nodal (Finset.univ \ (A ∪ B)) z))
    (x : X) (hx : x ∈ (A \ B) ∪ (B \ A)) (hxE : x ∉ E) :
    let y := (Lagrange.nodal (Finset.univ \ (A ∪ B)) z).eval (z x) / (v x - V.eval (z x))
    den.eval (z x) ≠ 0 ∧
      num.eval (z x) / den.eval (z x) =
        (if x ∈ A then y else 0) + (gamma - beta) / (gamma - alpha) * (if x ∈ A then 0 else y) := by
  classical
  let u' := u x - U.eval (z x)
  let v' := v x - V.eval (z x)
  have herror (c : F) :
      u' + c * v' = 0 ↔ U.eval (z x) + c * V.eval (z x) = u x + c * v x := by
    constructor
    · intro h
      dsimp only [u', v'] at h
      linear_combination -h
    · intro h
      dsimp only [u', v']
      linear_combination -h
  have hW : (w - (U + Polynomial.C gamma * V)).eval (z x) = u' + gamma * v' := by
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [not_not.mp (fun h => hxE ((he x).mpr h))]
    dsimp only [u', v']
    ring
  have hnum : num.eval (z x) ≠ 0 :=
    fun hn => hxE (Finset.mem_sdiff.mp ((hroot x).mpr hn)).1
  have transfer := locator_fraction_agreement_on_anchor_difference num den
    (Lagrange.nodal (Finset.univ \ (A ∪ B)) z)
    (w - (U + Polynomial.C gamma * V)) (z x) alpha beta gamma u' v'
    hga hgb hfactor hnum hW
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hx
    have hzero := (herror beta).mpr (not_not.mp (fun h => hxB ((hb x).mpr h)))
    have hne := fun h => (ha x).mp hxA ((herror alpha).mp h)
    simpa [hzero, hxA, v'] using transfer (Or.inl ⟨hzero, hne⟩)
  · obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
    have hzero := (herror alpha).mpr (not_not.mp (fun h => hxA ((ha x).mpr h)))
    have hne := fun h => (hb x).mp hxB ((herror beta).mp h)
    have htransfer := transfer (Or.inr ⟨hzero, hne⟩)
    simp only [if_neg hne] at htransfer
    simpa [hxA, v'] using htransfer

/-- Three agreements with the same affine pencil give an interpolation
identity in the transformed scalar labels. -/
theorem locator_interpolation_at_common_agreement {F : Type*} [Field F]
    (a b c u v p q r : F) (hab : b ≠ a)
    (hp : p = u + a * v) (hq : q = u + b * v) (hr : r = u + c * v) :
    let weight := (c - a) / (b - a)
    (1 - weight) * p + weight * q = r := by
  dsimp only
  rw [hp, hq, hr]
  field_simp [sub_ne_zero.mpr hab] <;> ring

/-- Any two members of a graph of an affine map determine the interpolation
identity for every other member, with coefficients in the label field. -/
theorem locator_interpolation_on_graph {F K : Type*} [Field F] [Field K]
    (embed : F →+* K) (slope intercept p q r : K) (a b c : F) (hab : b ≠ a)
    (hp : p = intercept + embed a * slope) (hq : q = intercept + embed b * slope)
    (hr : r = intercept + embed c * slope) :
    let weight := (c - a) / (b - a)
    embed (1 - weight) * p + embed weight * q = r := by
  let weight := (c - a) / (b - a)
  have hsum : embed (1 - weight) + embed weight = 1 := by
    rw [← map_add, sub_add_cancel, map_one]
  have hlabel : embed (1 - weight) * embed a + embed weight * embed b = embed c := by
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    exact locator_interpolation_at_common_agreement a b c 0 1 a b c hab
      (by simp) (by simp) (by simp)
  change embed (1 - weight) * p + embed weight * q = r
  rw [hp, hq, hr]
  linear_combination intercept * hsum + slope * hlabel

/-- The graph line through two distinct labels contains a third head
exactly when the corresponding fraction values satisfy interpolation. -/
theorem locator_on_pair_graph_iff {F K : Type*} [Field F] [Field K]
    (embed : F →+* K) (a b c : F) (p q r : K) (hab : b ≠ a) :
    let slope := (q - p) / embed (b - a)
    let intercept := p - embed a * slope
    let weight := (c - a) / (b - a)
    r = intercept + embed c * slope ↔
      embed (1 - weight) * p + embed weight * q = r := by
  let slope := (q - p) / embed (b - a)
  let intercept := p - embed a * slope
  have hden : embed (b - a) ≠ 0 := fun h =>
    (sub_ne_zero.mpr hab) (embed.injective (h.trans (map_zero embed).symm))
  have hs : slope * embed (b - a) = q - p := div_mul_cancel₀ _ hden
  have hp : p = intercept + embed a * slope := by
    dsimp only [intercept]
    ring
  have hq : q = intercept + embed b * slope := by
    rw [map_sub] at hs
    dsimp only [intercept]
    linear_combination -hs
  change r = intercept + embed c * slope ↔ _
  refine ⟨locator_interpolation_on_graph embed slope intercept p q r a b c hab hp hq, ?_⟩
  intro h
  have hline := locator_interpolation_on_graph embed slope intercept p q
    (intercept + embed c * slope) a b c hab hp hq rfl
  exact h.symm.trans hline

/-- A regular common agreement set for three fraction heads has at most
`k + 3J` coordinates whenever interpolation fails as a fraction identity. -/
theorem locator_triple_bound_of_affine_agreement {F K X : Type*}
    [Field F] [Field K] [DecidableEq X]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X ↪ F)
    (S : Finset X) (num den : Fin 3 → F[X]) (labels : Fin 3 → F)
    (recv slope : X → F) (k J : ℕ)
    (hp : ∀ i, (num i).natDegree ≤ k + J)
    (hd : ∀ i, (den i).natDegree ≤ J)
    (hd0 : ∀ i, den i ≠ 0) (hlabel : labels 1 ≠ labels 0)
    (hag : ∀ x ∈ S, ∀ i, (den i).eval (z x) ≠ 0 ∧
      (num i).eval (z x) / (den i).eval (z x) = recv x + labels i * slope x)
    (hnoncol : let weight := (labels 2 - labels 0) / (labels 1 - labels 0)
      f (Polynomial.C (1 - weight)) * (f (num 0) / f (den 0)) +
        f (Polynomial.C weight) * (f (num 1) / f (den 1)) ≠ f (num 2) / f (den 2)) :
    S.card ≤ k + 3 * J := by
  let weight := (labels 2 - labels 0) / (labels 1 - labels 0)
  refine locator_fraction_common_agreement_bound f hf z S
    (num 0) (num 1) (num 2) (den 0) (den 1) (den 2) (1 - weight) weight k J
    (hp 0) (hp 1) (hp 2) (hd 0) (hd 1) (hd 2) (hd0 0) (hd0 1) (hd0 2) hnoncol ?_
  intro x hx
  obtain ⟨hdx0, hx0⟩ := hag x hx 0
  obtain ⟨hdx1, hx1⟩ := hag x hx 1
  obtain ⟨hdx2, hx2⟩ := hag x hx 2
  exact ⟨hdx0, hdx1, hdx2, locator_interpolation_at_common_agreement
    (labels 0) (labels 1) (labels 2) (recv x) (slope x) _ _ _ hlabel hx0 hx1 hx2⟩

/-- Apply the polynomial root bound to the actual intersection used in
the cubic count, regardless of the type indexing the locator heads. -/
theorem locator_family_regular_triple_bound {I X F K : Type}
    [DecidableEq X] [Field F] [Field K]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X ↪ F)
    (agree : I → Finset X) (num den : I → F[X]) (labels : I ↪ F)
    (recv slope : X → F) (k J : ℕ)
    (hp : ∀ i, (num i).natDegree ≤ k + J)
    (hd : ∀ i, (den i).natDegree ≤ J) (hd0 : ∀ i, den i ≠ 0)
    (hag : ∀ i x, x ∈ agree i → (den i).eval (z x) ≠ 0 ∧
      (num i).eval (z x) / (den i).eval (z x) = recv x + labels i * slope x)
    (i j r : I) (hij : i ≠ j)
    (hnoncol : let weight := (labels r - labels i) / (labels j - labels i)
      f (Polynomial.C (1 - weight)) * (f (num i) / f (den i)) +
        f (Polynomial.C weight) * (f (num j) / f (den j)) ≠ f (num r) / f (den r)) :
    (agree i ∩ agree j ∩ agree r).card ≤ k + 3 * J := by
  let heads : Fin 3 → I := ![i, j, r]
  refine locator_triple_bound_of_affine_agreement f hf z (agree i ∩ agree j ∩ agree r)
    (num ∘ heads) (den ∘ heads) (labels ∘ heads) recv slope k J
    (fun a => hp (heads a)) (fun a => hd (heads a)) (fun a => hd0 (heads a))
    ?_ ?_ ?_
  · have h : labels j ≠ labels i := fun he => hij (labels.injective he).symm
    simpa [heads] using h
  · intro x hx a
    obtain ⟨hijx, hr⟩ := Finset.mem_inter.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hijx
    fin_cases a
    · simpa [heads] using hag i x hi
    · simpa [heads] using hag j x hj
    · simpa [heads] using hag r x hr
  · simpa [heads] using hnoncol

/-- The new scalar labels distinguish all completions of a fixed pair. -/
theorem reciprocal_locator_parameter_inj {F : Type*} [Field F]
    {a b x y : F} (hab : a ≠ b) (hx : x ≠ a) (hy : y ≠ a)
    (h : (x - b) / (x - a) = (y - b) / (y - a)) : x = y := by
  have he := (div_eq_div_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)).mp h
  have hz : (x - y) * (b - a) = 0 := by
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hab.symm))

/-- Exact integer margins for the reciprocal-locator incidence argument.
The first inequality caps the surviving tight completions below 6830. The
second guarantees more than 30 percent long triples after counting high-union
pairs and removing up to 7001 exceptional completions at each pair. -/
theorem first_sponsor_reciprocal_locator_margins :
    let n : ℤ := 1073741824
    let D : ℤ := 536870913
    let t : ℤ := 221512374
    let e : ℤ := 377420252
    let q : ℤ := 852229450
    let b := n + 1
    let s := e - t
    let l := D - 2 * t
    let U := (n - D) * b * (b - 1) * (b - 2) + 2 * D * b + 3 * n * b^2
    let denom := 3 * q * b * (b - 1)
    let meanNum := n * denom - (2 * U + n * q^3) + 3 * q * b * (n - t)
    24 * t * (4 * s^2) < 6830 * ((s + l)^3 - 4 * s^2 * (D - e)) ∧
    3 * (2 * t - e) * denom * (b - 2) < 10 * (meanNum - e * denom) * (b - 2 - 7001) := by
  norm_num

/-- Exact integer margins for the near-minimal-support band of 3100000 coordinates. -/
theorem first_sponsor_near_minimal_locator_margins :
    let n : ℤ := 1073741824
    let D : ℤ := 536870913
    let t : ℤ := 221762374
    let J : ℤ := 3100000
    let e : ℤ := 388694542
    let q : ℤ := 851979450
    let b := n + 1
    let s := e - t
    let l := D - 2 * t
    let g := b * (n - t)
    let triples := b * (b - 1) * (b - 2) / 6
    let U := (n - D) * b * (b - 1) * (b - 2) + 2 * D * b + 3 * n * b^2
    let denom := 3 * q * b * (b - 1)
    let meanNum := n * denom - (2 * U + n * q^3) + 3 * q * b * (n - t)
    n < 12 * (l - J / 2) ∧
    24 * t * (4 * s^2) < 7500 * ((s + l)^3 - 4 * s^2 * (D - e + 3 * J)) ∧
    1574 * (2 * t - e) * denom * (b - 2) < 10000 * (meanNum - e * denom) * (b - 2 - 7503) ∧
    6 * n^2 * ((n - D) * triples + D * (b / 3) - (157 * triples / 1000) * (J + 1)) <
      g * (g - n) * (g - 2 * n) := by
  norm_num

/-- For a distinct ordered pair, the full locator line contains every
exceptional last index, including repetitions of the first two indices.
Charging diagonal pairs separately gives a quadratic triple budget. -/
theorem locator_exception_budget_of_pair_lines {I : Type} [Fintype I]
    (bad : I × I × I → Prop) [DecidablePred bad]
    (lines : I → I → Finset I) (cap : ℕ)
    (hcap : ∀ i j, i ≠ j → (lines i j).card ≤ cap)
    (hcover : ∀ i j k, i ≠ j → bad (i, j, k) → k ∈ lines i j) :
    (Finset.univ.filter bad).card ≤ (cap + 1) * (Fintype.card I)^2 := by
  classical
  let m := Fintype.card I
  let fiber := fun i j => Finset.univ.filter (fun k => bad (i, j, k))
  have hcount : (Finset.univ.filter bad).card = ∑ i : I, ∑ j : I, (fiber i j).card := by
    simp only [fiber, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hpoint (i j : I) : (fiber i j).card ≤ cap + if j = i then m else 0 := by
    by_cases h : j = i
    · simpa only [if_pos h] using
        (Finset.card_le_univ (fiber i j)).trans (Nat.le_add_left m cap)
    · have hf : fiber i j ⊆ lines i j := by
        intro k hk
        exact hcover i j k (Ne.symm h) (Finset.mem_filter.mp hk).2
      simpa only [if_neg h, Nat.add_zero] using
        (Finset.card_le_card hf).trans (hcap i j (Ne.symm h))
  rw [hcount]
  calc
    _ ≤ ∑ i : I, ∑ j : I, (cap + if j = i then m else 0) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = (cap + 1) * (Fintype.card I)^2 := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, m]
      ring

/-- All graph lines of a bounded-band locator family satisfy the sponsor
cap, so diagonal and interpolating triples have a quadratic budget. -/
theorem first_sponsor_fraction_exception_budget {I X F K : Type}
    [Fintype I] [Fintype X] [DecidableEq X] [Field F] [Field K]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X → F)
    (A B : Finset X) (E : I → Finset X) (num den : I → F[X]) (labels : I ↪ F)
    (J : ℕ) (hn : Fintype.card X ≤ 1073741824) (hJ : J ≤ 20233794)
    (hA : A.card ≤ 223512374) (hB : B.card ≤ 223512374)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hband : ∀ i, 536870913 ≤ ((A ∪ B) ∪ E i).card ∧
      ((A ∪ B) ∪ E i).card ≤ 536870913 + J)
    (hcross : ∀ i j, i ≠ j → 536870913 ≤ ((A ∪ E i) ∪ E j).card ∧
      536870913 ≤ ((B ∪ E i) ∪ E j).card)
    (hden : ∀ i, den i ≠ 0)
    (hroot : ∀ i x, x ∈ E i \ (A ∪ B) ↔ (num i).eval (z x) = 0)
    (hreg : ∀ i, ∀ x ∈ E i \ (A ∪ B), (den i).eval (z x) ≠ 0) :
    let embed := f.comp (Polynomial.C : F →+* F[X])
    let value := fun i => f (num i) / f (den i)
    let bad := fun p : I × I × I =>
      let weight := (labels p.2.2 - labels p.1) / (labels p.2.1 - labels p.1)
      p.1 = p.2.1 ∨
        embed (1 - weight) * value p.1 + embed weight * value p.2.1 = value p.2.2
    (@Finset.filter _ bad (Classical.decPred bad) Finset.univ).card ≤ 16 * (Fintype.card I)^2 := by
  classical
  let embed := f.comp (Polynomial.C : F →+* F[X])
  let value := fun i => f (num i) / f (den i)
  let graph (i j : I) (x : F) : K :=
    value i - embed (labels i) * ((value j - value i) / embed (labels j - labels i)) +
      embed x * ((value j - value i) / embed (labels j - labels i))
  let lines := fun i j => Finset.univ.filter (fun k => value k = graph i j (labels k))
  let bad := fun p : I × I × I =>
    let weight := (labels p.2.2 - labels p.1) / (labels p.2.1 - labels p.1)
    p.1 = p.2.1 ∨
      embed (1 - weight) * value p.1 + embed weight * value p.2.1 = value p.2.2
  change (@Finset.filter _ bad (Classical.decPred bad) Finset.univ).card ≤ _
  refine @locator_exception_budget_of_pair_lines I _ bad (Classical.decPred bad) lines 15 ?_ ?_
  · intro i j _
    apply first_sponsor_locator_line_cap (lines i j) A B E J hn hJ hA hB
      (fun a _ => hE a) (fun a _ => hband a) (fun a _ b _ => hcross a b)
    refine locator_roots_share_on_fraction_line (lines i j) (fun a => E a \ (A ∪ B))
      z f hf num den (fun a _ => hden a) (fun a _ => hroot a) (fun a _ => hreg a) ?_
    intro a ha b hb hab c hc
    let weight := (labels c - labels a) / (labels b - labels a)
    exact ⟨1 - weight, weight, locator_interpolation_on_graph embed _ _
      (value a) (value b) (value c) (labels a) (labels b) (labels c)
      (fun h => hab (labels.injective h).symm)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2⟩
  · intro i j k hij hbad
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (locator_on_pair_graph_iff embed (labels i) (labels j) (labels k)
      (value i) (value j) (value k) (fun h => hij (labels.injective h).symm)).mpr
      (hbad.resolve_left hij)

/-- A lower bound on the agreement count of each head gives a cubic lower
bound on the total triple agreement mass on the chosen coordinate type. -/
theorem locator_cubic_lower_of_head_agreement {I X : Type} [Fintype I]
    [Fintype X] [Nonempty X] [DecidableEq X] (A : I → Finset X) (g : ℕ)
    (hag : ∀ i, g ≤ (A i).card) :
    (Fintype.card I * g)^3 ≤ (Fintype.card X)^2 *
      ∑ i, ∑ j, ∑ k, (A i ∩ A j ∩ A k).card := by
  classical
  let d : X → ℕ := fun x => (Finset.univ.filter (fun i => x ∈ A i)).card
  have hsum : (∑ x, d x) = ∑ i, (A i).card := by
    calc
      (∑ x, d x) = ∑ x : X, ∑ i : I, if x ∈ A i then 1 else 0 := by
        simp only [d, Finset.card_filter]
      _ = ∑ i : I, ∑ x : X, if x ∈ A i then 1 else 0 := Finset.sum_comm
      _ = ∑ i, (A i).card := by simp
  have hmass : Fintype.card I * g ≤ ∑ x, d x := by
    rw [hsum]
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hag i))
  rw [ProximityGap.IncidenceTripleMass.sum_card_triple_inter_eq_sum_degree_cube A]
  exact (Nat.pow_le_pow_left hmass 3).trans
    (ProximityGap.IncidenceTripleMass.nat_cube_sum_le_card_sq_mul_sum_cube d)

/-- Count the contribution of exceptional triples separately from the regular
root bound. The exceptional set can include both repeats and collinear triples. -/
theorem locator_cubic_upper_of_exception_budget {P : Type*} (S : Finset P)
    (bad : P → Prop) [DecidablePred bad] (mass : P → ℕ) (K L m C : ℕ)
    (hsize : S.card ≤ m^3) (hbad : (S.filter bad).card ≤ C * m^2)
    (hregular : ∀ i ∈ S, ¬ bad i → mass i ≤ K)
    (hexception : ∀ i ∈ S, bad i → mass i ≤ L) :
    (∑ i ∈ S, mass i) ≤ K * m^3 + C * L * m^2 := by
  have hpoint (i : P) (hi : i ∈ S) : mass i ≤ K + if bad i then L else 0 := by
    by_cases h : bad i
    · simpa [h] using (hexception i hi h).trans (Nat.le_add_left L K)
    · simpa [h] using hregular i hi h
  have hfilter : (∑ i ∈ S, if bad i then L else 0) = (S.filter bad).card * L := by
    rw [← Finset.sum_filter]
    simp
  calc
    (∑ i ∈ S, mass i) ≤ ∑ i ∈ S, (K + if bad i then L else 0) := Finset.sum_le_sum hpoint
    _ = K * S.card + (S.filter bad).card * L := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hfilter]
      exact congrArg (fun n : ℕ => n + (S.filter bad).card * L) (Nat.mul_comm S.card K)
    _ ≤ K * m^3 + C * L * m^2 := by
      rw [Nat.mul_right_comm C L (m^2)]
      exact Nat.add_le_add (Nat.mul_le_mul_left K hsize) (Nat.mul_le_mul_right L hbad)

/-- The cubic incidence inequalities cap the number of completions once the
common-agreement margin is positive. All terms remain in scaled form. -/
theorem locator_completion_bound_of_cubic (m L u K C total : ℚ) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hlower : (m * (L - u))^3 ≤ L^2 * total)
    (hupper : total ≤ K * m^3 + C * L * m^2) :
    m * ((L - u)^3 - L^2 * K) ≤ C * L^3 := by
  rcases eq_or_lt_of_le hm with hzero | hpos
  · rw [← hzero, zero_mul]
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hupper (sq_nonneg L)
  have hmul : m^2 * (m * ((L - u)^3 - L^2 * K)) ≤ m^2 * (C * L^3) := by
    nlinarith only [hlower, hscaled]
  by_contra! h
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left h (pow_pos hpos 2))

/-- Local completion estimate for a finite agreement family. The regular
triple bound and the exceptional-triple budget are the geometric inputs. -/
theorem locator_completion_bound_of_agreement {I X : Type} [Fintype I]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (A : I → Finset X) (bad : I × I × I → Prop) [DecidablePred bad] (g K C : ℕ)
    (hag : ∀ i, g ≤ (A i).card)
    (hbad : (Finset.univ.filter bad).card ≤ C * (Fintype.card I)^2)
    (hregular : ∀ p, ¬ bad p → (A p.1 ∩ A p.2.1 ∩ A p.2.2).card ≤ K) :
    (Fintype.card I : ℚ) * ((g : ℚ)^3 - (Fintype.card X : ℚ)^2 * K) ≤
      (C : ℚ) * (Fintype.card X : ℚ)^3 := by
  classical
  let mass := fun p : I × I × I => (A p.1 ∩ A p.2.1 ∩ A p.2.2).card
  let total := ∑ p : I × I × I, mass p
  have htotal : total = ∑ i, ∑ j, ∑ k, (A i ∩ A j ∩ A k).card := by
    simp only [total, Fintype.sum_prod_type, mass]
  have hupper : total ≤ K * (Fintype.card I)^3 + C * Fintype.card X * (Fintype.card I)^2 := by
    exact locator_cubic_upper_of_exception_budget Finset.univ bad mass K
      (Fintype.card X) (Fintype.card I) C (by simp [pow_succ, mul_assoc]) hbad
      (fun p _ => hregular p) (fun p _ _ => Finset.card_le_univ _)
  have hlower : (Fintype.card I * g)^3 ≤ (Fintype.card X)^2 * total := by
    rw [htotal]
    exact locator_cubic_lower_of_head_agreement A g hag
  have hupperQ : (total : ℚ) ≤ (K : ℚ) * (Fintype.card I : ℚ)^3 +
      (C : ℚ) * (Fintype.card X : ℚ) * (Fintype.card I : ℚ)^2 := by
    exact_mod_cast hupper
  have hlowerQ : ((Fintype.card I : ℚ) * (g : ℚ))^3 ≤
      (Fintype.card X : ℚ)^2 * (total : ℚ) := by
    exact_mod_cast hlower
  have hg : (Fintype.card X : ℚ) - ((Fintype.card X : ℚ) - (g : ℚ)) = g := by ring
  have hlower' : ((Fintype.card I : ℚ) *
      ((Fintype.card X : ℚ) - ((Fintype.card X : ℚ) - (g : ℚ))))^3 ≤
      (Fintype.card X : ℚ)^2 * (total : ℚ) := by
    rw [hg]
    exact hlowerQ
  simpa only [hg] using locator_completion_bound_of_cubic (Fintype.card I)
    (Fintype.card X) ((Fintype.card X : ℚ) - g) K C total
    (by positivity) (by positivity) (by positivity) hlower' hupperQ

/-- The local margin and exception budgets in the weighted first-sponsor
argument leave fewer than 80000 surviving completions. -/
theorem first_sponsor_locator_completion_cap (m L g K : ℚ)
    (hm : 0 ≤ m) (hL : 0 < L) (hLength : L ≤ 447024748)
    (hmargin : 100000 * L^2 ≤ g^3 - L^2 * K)
    (hcount : m * (g^3 - L^2 * K) ≤ 17 * L^3) : m < 80000 := by
  have hscaled := (mul_le_mul_of_nonneg_left hmargin hm).trans hcount
  have hmul : L^2 * (100000 * m) ≤ L^2 * (17 * L) := by
    nlinarith only [hscaled]
  have hcap : 100000 * m ≤ 17 * L := by
    by_contra! h
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left h (pow_pos hL 2))
  linarith

/-- The affine minorant used to sum the local margins over all pairs. -/
theorem locator_margin_tangent (s a l : ℚ) (hs : 0 < s) (ha : 0 < a) (hl : 0 ≤ l) :
    (a + l)^3 / (4 * a^2) + a +
        (5 / 4 - 3 * l^2 / (4 * a^2) - l^3 / (2 * a^3)) * (s - a) ≤
      (s + l)^3 / (4 * s^2) + s := by
  have identity : (s + l)^3 / (4 * s^2) + s -
      ((a + l)^3 / (4 * a^2) + a +
        (5 / 4 - 3 * l^2 / (4 * a^2) - l^3 / (2 * a^3)) * (s - a)) =
      (s - a)^2 * (3 * l^2 / (4 * s * a^2) + l^3 * (2 * s + a) / (4 * s^2 * a^3)) := by
    field_simp [ne_of_gt hs, ne_of_gt ha] <;> ring
  apply sub_nonneg.mp
  rw [identity]
  positivity

/-- A width chosen from the affine minorant supplies the scaled cubic margin
used by the first-sponsor completion cap. Here `s` is the pair union minus
its error budget and `d` is the distance minus that budget. -/
theorem locator_scaled_margin_of_tangent (s a l d J : ℚ)
    (hs : 0 < s) (ha : 0 < a) (hl : 0 ≤ l)
    (hwidth : d + 3 * J + 100000 ≤ (a + l)^3 / (4 * a^2) + a +
      (5 / 4 - 3 * l^2 / (4 * a^2) - l^3 / (2 * a^3)) * (s - a)) :
    100000 * (2 * s)^2 ≤ (s + l)^3 - (2 * s)^2 * (d - s + 3 * J) := by
  have hminor := hwidth.trans (locator_margin_tangent s a l hs ha hl)
  have hratio : d - s + 3 * J + 100000 ≤ (s + l)^3 / (4 * s^2) := by
    linarith only [hminor]
  have hden : 0 < 4 * s^2 := by positivity
  have hscaled := (le_div_iff₀ hden).mp hratio
  nlinarith only [hscaled]

/-- The local sponsor cap follows from agreement counts and the width chosen
by the tangent. The hypotheses identify the natural incidence parameters
with the rational parameters used in the margin inequality. -/
theorem first_sponsor_locator_family_cap {I X : Type} [Fintype I]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (A : I → Finset X) (bad : I × I × I → Prop) [DecidablePred bad] (g K : ℕ)
    (hag : ∀ i, g ≤ (A i).card)
    (hbad : (Finset.univ.filter bad).card ≤ 17 * (Fintype.card I)^2)
    (hregular : ∀ p, ¬ bad p → (A p.1 ∩ A p.2.1 ∩ A p.2.2).card ≤ K)
    (hLength : Fintype.card X ≤ 447024748) (s a l d J : ℚ)
    (hs : 0 < s) (ha : 0 < a) (hl : 0 ≤ l)
    (hL : (Fintype.card X : ℚ) = 2 * s) (hg : (g : ℚ) = s + l)
    (hK : (K : ℚ) = d - s + 3 * J)
    (hwidth : d + 3 * J + 100000 ≤ (a + l)^3 / (4 * a^2) + a +
      (5 / 4 - 3 * l^2 / (4 * a^2) - l^3 / (2 * a^3)) * (s - a)) :
    Fintype.card I < 80000 := by
  have hmargin : 100000 * (Fintype.card X : ℚ)^2 ≤
      (g : ℚ)^3 - (Fintype.card X : ℚ)^2 * (K : ℚ) := by
    rw [hL, hg, hK]
    exact locator_scaled_margin_of_tangent s a l d J hs ha hl hwidth
  have hcount := locator_completion_bound_of_agreement A bad g K 17 hag hbad hregular
  have hLengthQ : (Fintype.card X : ℚ) ≤ 447024748 := by exact_mod_cast hLength
  have hpos : (0 : ℚ) < Fintype.card X := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hcap := first_sponsor_locator_completion_cap (Fintype.card I) (Fintype.card X)
    g K (by positivity) hpos hLengthQ hmargin hcount
  exact_mod_cast hcap

/-- The local sponsor cap for a family of locator fractions, using the
same interpolation identity for the exception count and the root bound. -/
theorem first_sponsor_fraction_family_cap {I X Y F K : Type}
    [Fintype I] [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] [Field F] [Field K]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X → F) (restrict : Y ↪ F)
    (A B : Finset X) (E : I → Finset X) (num den : I → F[X]) (labels : I ↪ F)
    (agree : I → Finset Y) (recv slope : Y → F) (k J g : ℕ)
    (hn : Fintype.card X ≤ 1073741824) (hJ : J ≤ 20233794)
    (hA : A.card ≤ 223512374) (hB : B.card ≤ 223512374)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hband : ∀ i, 536870913 ≤ ((A ∪ B) ∪ E i).card ∧
      ((A ∪ B) ∪ E i).card ≤ 536870913 + J)
    (hcross : ∀ i j, i ≠ j → 536870913 ≤ ((A ∪ E i) ∪ E j).card ∧
      536870913 ≤ ((B ∪ E i) ∪ E j).card)
    (hp : ∀ i, (num i).natDegree ≤ k + J)
    (hd : ∀ i, (den i).natDegree ≤ J) (hden : ∀ i, den i ≠ 0)
    (hroot : ∀ i x, x ∈ E i \ (A ∪ B) ↔ (num i).eval (z x) = 0)
    (hreg : ∀ i, ∀ x ∈ E i \ (A ∪ B), (den i).eval (z x) ≠ 0)
    (hag : ∀ i x, x ∈ agree i → (den i).eval (restrict x) ≠ 0 ∧
      (num i).eval (restrict x) / (den i).eval (restrict x) = recv x + labels i * slope x)
    (hgcard : ∀ i, g ≤ (agree i).card)
    (hLength : Fintype.card Y ≤ 447024748) (s a l d : ℚ)
    (hs : 0 < s) (ha : 0 < a) (hl : 0 ≤ l)
    (hL : (Fintype.card Y : ℚ) = 2 * s) (hg : (g : ℚ) = s + l)
    (hK : ((k + 3 * J : ℕ) : ℚ) = d - s + 3 * (J : ℚ))
    (hwidth : d + 3 * (J : ℚ) + 100000 ≤ (a + l)^3 / (4 * a^2) + a +
      (5 / 4 - 3 * l^2 / (4 * a^2) - l^3 / (2 * a^3)) * (s - a)) :
    Fintype.card I < 80000 := by
  classical
  let bad := fun p : I × I × I =>
    let weight := (labels p.2.2 - labels p.1) / (labels p.2.1 - labels p.1)
    p.1 = p.2.1 ∨
      f (Polynomial.C (1 - weight)) * (f (num p.1) / f (den p.1)) +
        f (Polynomial.C weight) * (f (num p.2.1) / f (den p.2.1)) =
          f (num p.2.2) / f (den p.2.2)
  have hb : (@Finset.filter _ bad (Classical.decPred bad) Finset.univ).card ≤
      16 * (Fintype.card I)^2 :=
    first_sponsor_fraction_exception_budget f hf z A B E num den labels J hn hJ
      hA hB hE hband hcross hden hroot hreg
  refine @first_sponsor_locator_family_cap I Y _ _ _ _ agree bad (Classical.decPred bad)
    g (k + 3 * J) hgcard (hb.trans (Nat.mul_le_mul_right _ (by decide))) ?_
    hLength s a l d J hs ha hl hL hg hK hwidth
  intro p hpbad
  exact locator_family_regular_triple_bound f hf restrict agree num den labels recv slope
    k J hp hd hden hag p.1 p.2.1 p.2.2
    (fun h => hpbad (Or.inl h)) (fun h => hpbad (Or.inr h))

/-- Summing a pair-dependent affine lower bound on the surplus only needs
a lower bound on the mean pair union. -/
theorem locator_sum_surplus_of_pair_union_mean {I : Type*} (pairs : Finset I)
    (e surplus : I → ℚ) (a value slope count mean : ℚ)
    (hslope : 0 ≤ slope) (hcount : 0 ≤ count)
    (hmean : (pairs.card : ℚ) * mean ≤ ∑ i ∈ pairs, e i)
    (hlocal : ∀ i ∈ pairs, count * (value + slope * (e i - a)) ≤ surplus i) :
    (pairs.card : ℚ) * count * (value + slope * (mean - a)) ≤
      ∑ i ∈ pairs, surplus i := by
  have hweighted := mul_le_mul_of_nonneg_left hmean (mul_nonneg hcount hslope)
  calc
    _ ≤ count * ((pairs.card : ℚ) * value +
          slope * ((∑ i ∈ pairs, e i) - (pairs.card : ℚ) * a)) := by
      nlinarith only [hweighted]
    _ = ∑ i ∈ pairs, count * (value + slope * (e i - a)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hlocal

/-- Exact arithmetic for the pair-weighted locator surplus at the improved radius. -/
theorem first_sponsor_weighted_locator_margins :
    let n : ℤ := 1073741824
    let D : ℤ := 536870913
    let t : ℤ := 223512374
    let a : ℤ := 397000000
    let q : ℤ := 850229450
    let b := n + 1
    let l := D - 2 * t
    let s := a - t
    let g := b * (n - t)
    let ordered := b * (b - 1) * (b - 2)
    let U := (n - D) * ordered + 2 * D * b + 3 * n * b^2
    let denom := 3 * q * b * (b - 1)
    let meanNum := n * denom - 2 * U - n * q^3 + 3 * q * g
    let Y := 4 * s^3
    let slope := 5 * s^3 - 3 * l^2 * s - 2 * l^3
    let W := fun e : ℤ => s * (s + l)^3 - (D - a) * Y + slope * (e - a)
    0 < slope ∧ W t < 100000 * Y ∧
    W (2 * t) - 100000 * Y < 3 * 20233795 * Y ∧ n < 16 * l - 8 * 20233794 ∧
    17 * 2 * t < 80000 * 100000 ∧ 397323129 * denom < meanNum ∧
    4000000 * (b - 2) * 3 * Y < (b - 2 - 80003) * (W 397323129 - 100003 * Y) ∧
    n^2 * ((n - D) * ordered + 2 * D * b) - g * (g - n) * (g - 2 * n) <
      3800000 * n^2 * ordered := by
  norm_num

/-- At the sponsor parameters the affine pair estimate pays for four million
coordinates per possible completion, after the 80003 exceptions per pair. -/
theorem first_sponsor_pair_surplus_total {I : Type*} (pairs : Finset I)
    (e surplus : I → ℚ) :
    let b : ℚ := 1073741825
    let t : ℚ := 223512374
    let D : ℚ := 536870913
    let a : ℚ := 397000000
    let s := a - t
    let l := D - 2 * t
    let slope := (5 / 4 - 3 * l^2 / (4 * s^2) - l^3 / (2 * s^3)) / 3
    let value := ((s + l)^3 / (4 * s^2) - (D - a) - 100003) / 3
    ((pairs.card : ℚ) * 397323129 ≤ ∑ i ∈ pairs, e i) →
    (∀ i ∈ pairs, (b - 2 - 80003) * (value + slope * (e i - a)) ≤ surplus i) →
    (pairs.card : ℚ) * (4000000 * (b - 2)) ≤ ∑ i ∈ pairs, surplus i := by
  let b : ℚ := 1073741825
  let t : ℚ := 223512374
  let D : ℚ := 536870913
  let a : ℚ := 397000000
  let s := a - t
  let l := D - 2 * t
  let slope := (5 / 4 - 3 * l^2 / (4 * s^2) - l^3 / (2 * s^3)) / 3
  let value := ((s + l)^3 / (4 * s^2) - (D - a) - 100003) / 3
  dsimp only
  intro hmean hlocal
  have hslope : 0 ≤ slope := by norm_num [slope, s, l, a, D, t]
  have hcount : 0 ≤ b - 2 - 80003 := by norm_num [b]
  have hsum := locator_sum_surplus_of_pair_union_mean pairs e surplus a value slope
    (b - 2 - 80003) 397323129 hslope hcount hmean hlocal
  have hnumeric : 4000000 * (b - 2) ≤
      (b - 2 - 80003) * (value + slope * (397323129 - a)) := by
    norm_num [b, value, slope, s, l, a, D, t]
  exact (mul_le_mul_of_nonneg_left hnumeric (by positivity : (0 : ℚ) ≤ pairs.card)).trans
    (by simpa only [mul_assoc] using hsum)

/-- A mean surplus of four million coordinates contradicts the exact ordered
triple ledger at the proposed first-sponsor radius. -/
theorem first_sponsor_weighted_surplus_contradiction (agreements surplus : ℤ) :
    let n : ℤ := 1073741824
    let D : ℤ := 536870913
    let t : ℤ := 223512374
    let b := n + 1
    let ordered := b * (b - 1) * (b - 2)
    let g := b * (n - t)
    (g * (g - n) * (g - 2 * n) ≤ n^2 * agreements) →
    (agreements + surplus ≤ (n - D) * ordered + 2 * D * b) →
    (4000000 * ordered ≤ surplus) → False := by
  dsimp only
  intro hLower hUpper hSurplus
  norm_num at hLower hUpper hSurplus
  omega

/-- Round the affine width down to an integer without losing the margin in
the cubic bound. The upper width bound is strict before rounding. -/
theorem locator_band_floor (W : ℚ) (cap : ℤ)
    (hW : 100000 ≤ W) (hcap : W < 100000 + 3 * ((cap : ℚ) + 1)) :
    let J := ⌊(W - 100000) / 3⌋
    0 ≤ J ∧ J ≤ cap ∧
      100000 + 3 * (J : ℚ) ≤ W ∧
      (W - 100003) / 3 ≤ (J : ℚ) + 1 := by
  let J := ⌊(W - 100000) / 3⌋
  have hle : (J : ℚ) ≤ (W - 100000) / 3 := Int.floor_le _
  have hlt : (W - 100000) / 3 < (J : ℚ) + 1 := Int.lt_floor_add_one _
  have hj : (-1 : ℚ) < (J : ℚ) := by linarith only [hW, hlt]
  have hjInt : (-1 : ℤ) < J := by exact_mod_cast hj
  have hc : (J : ℚ) < (cap : ℚ) + 1 := by linarith only [hcap, hle]
  have hcInt : J < cap + 1 := by exact_mod_cast hc
  exact ⟨by omega, by omega, by linarith only [hle], by linarith only [hlt]⟩

/-- The affine width at the sponsor parameters, before the cubic margin
and integer rounding are charged. -/
def first_sponsor_locator_width (e : ℚ) : ℚ :=
  let a : ℚ := 397000000
  let t : ℚ := 223512374
  let D : ℚ := 536870913
  let s := a - t
  let l := D - 2 * t
  (s + l)^3 / (4 * s^2) - (D - a) +
    (5 / 4 - 3 * l^2 / (4 * s^2) - l^3 / (2 * s^3)) * (e - a)

/-- A positive contribution to the weighted pair bound permits an integral
band of valid width, and forces a nonempty symmetric-difference restriction. -/
theorem first_sponsor_locator_band_of_pair_union (e : ℚ)
    (he : e ≤ 447024748)
    (hpositive : 0 < (first_sponsor_locator_width e - 100003) / 3) :
    223512374 < e ∧
      ∃ J : ℕ, J ≤ 20233794 ∧
        100000 + 3 * (J : ℚ) ≤ first_sponsor_locator_width e ∧
        (first_sponsor_locator_width e - 100003) / 3 ≤ (J : ℚ) + 1 := by
  have hmono : Monotone first_sponsor_locator_width := by
    intro x y hxy
    have hdiff : x - (397000000 : ℚ) ≤ y - 397000000 := sub_le_sub_right hxy _
    have hcoef : 0 ≤
        (5 / 4 - 3 * (89846165 : ℚ)^2 / (4 * 173487626^2) -
          89846165^3 / (2 * 173487626^3)) := by norm_num
    have hm := mul_le_mul_of_nonneg_left hdiff hcoef
    have hw : first_sponsor_locator_width x ≤ first_sponsor_locator_width y := by
      norm_num [first_sponsor_locator_width] at hm ⊢
      linarith only [hm]
    exact hw
  have hlo : 100000 ≤ first_sponsor_locator_width e := by linarith only [hpositive]
  have het : 223512374 < e := by
    by_contra h
    have hbound := hmono (le_of_not_gt h)
    have hend : first_sponsor_locator_width 223512374 < 100000 := by
      norm_num [first_sponsor_locator_width]
    exact (not_lt_of_ge hlo) (hbound.trans_lt hend)
  have hend : first_sponsor_locator_width 447024748 < 100000 + 3 * ((20233794 : ℚ) + 1) := by
    norm_num [first_sponsor_locator_width]
  obtain ⟨hJ0, hJcap, hwidth, hround⟩ :=
    locator_band_floor (first_sponsor_locator_width e) 20233794 hlo ((hmono he).trans_lt hend)
  let J : ℤ := ⌊(first_sponsor_locator_width e - 100000) / 3⌋
  have hcast : (J.toNat : ℤ) = J := Int.toNat_of_nonneg hJ0
  have hcastQ : (J.toNat : ℚ) = (J : ℚ) := by exact_mod_cast hcast
  have hcap : J.toNat ≤ 20233794 := by omega
  exact ⟨het, J.toNat, hcap, by rwa [hcastQ], by rwa [hcastQ]⟩

/-- Supply the cubic parameters from the cardinality of the anchor union.
The chosen restriction has length `2s` and each head contributes at least
`s+l` agreements. -/
theorem first_sponsor_locator_cubic_parameters (e J : ℕ)
    (ht : 223512374 < e) (he : e ≤ 447024748)
    (hwidth : 100000 + 3 * (J : ℚ) ≤ first_sponsor_locator_width e) :
    let s := (e : ℚ) - 223512374
    let a : ℚ := 173487626
    let l : ℚ := 89846165
    let d : ℚ := 313358539
    let L := 2 * (e - 223512374)
    let g := e - 133666209
    let k := 536870913 - e
    0 < s ∧ 0 < L ∧ L ≤ 447024748 ∧ (L : ℚ) = 2 * s ∧
      (g : ℚ) = s + l ∧ ((k + 3 * J : ℕ) : ℚ) = d - s + 3 * (J : ℚ) ∧
      d + 3 * (J : ℚ) + 100000 ≤ (a + l)^3 / (4 * a^2) + a +
        (5 / 4 - 3 * l^2 / (4 * a^2) - l^3 / (2 * a^3)) * (s - a) := by
  dsimp only
  have htQ : (223512374 : ℚ) < e := by exact_mod_cast ht
  have heD : e ≤ 536870913 := by omega
  have hg : 133666209 ≤ e := by omega
  refine ⟨sub_pos.mpr htQ, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · push_cast [Nat.cast_sub ht.le]
    ring
  · rw [Nat.cast_sub hg]
    ring
  · push_cast [Nat.cast_sub heD]
    ring
  · norm_num [first_sponsor_locator_width] at hwidth ⊢
    linarith only [hwidth]

/-- A nonzero code residual whose roots include every common agreement
forces the error union to reach the Reed–Solomon distance. -/
theorem locator_error_union_distance_of_residual {F X : Type*}
    [Field F] [Fintype X] [DecidableEq X]
    (z : X ↪ F) (errors : Finset X) (W : F[X]) (D : ℕ)
    (hD : D ≤ Fintype.card X) (hW : W ≠ 0)
    (hdeg : W.natDegree ≤ Fintype.card X - D)
    (hroot : ∀ x ∉ errors, W.eval (z x) = 0) :
    D ≤ errors.card := by
  classical
  let G := Finset.univ \ errors
  obtain ⟨Q, hQ⟩ : Lagrange.nodal G z ∣ W :=
    Polynomial.prod_X_sub_C_dvd G z z.injective.injOn W
      (fun x hx => hroot x (Finset.mem_sdiff.mp hx).2)
  have hQ0 : Q ≠ 0 := by
    intro hz
    apply hW
    simp [hQ, hz]
  have hsum : G.card + errors.card = Fintype.card X := by
    rw [← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [hQ, Polynomial.natDegree_mul Lagrange.nodal_ne_zero hQ0,
    Lagrange.natDegree_nodal] at hdeg
  omega

/-- Interpolating the two anchor polynomials at distinct scalar labels
keeps the intercept and slope within the original code degree bound. -/
theorem locator_code_pencil_of_anchors {F : Type*} [Field F]
    (p q : F[X]) (alpha beta : F) (m : ℕ)
    (hab : alpha ≠ beta) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    ∃ U V : F[X], U.natDegree ≤ m ∧ V.natDegree ≤ m ∧
      U + Polynomial.C alpha * V = p ∧ U + Polynomial.C beta * V = q := by
  let V := Polynomial.C ((beta - alpha)⁻¹) * (q - p)
  let U := p - Polynomial.C alpha * V
  have hV : V.natDegree ≤ m := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hq hp)
  have hterm : (Polynomial.C alpha * V).natDegree ≤ m := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rwa [Polynomial.natDegree_C, zero_add]
  have hU := (Polynomial.natDegree_sub_le p (Polynomial.C alpha * V)).trans (max_le hp hterm)
  have hdiff : (Polynomial.C beta - Polynomial.C alpha) * V = q - p := by
    calc
      _ = (Polynomial.C (beta - alpha) * Polynomial.C ((beta - alpha)⁻¹)) * (q - p) := by
        rw [map_sub, mul_assoc]
      _ = q - p := by
        rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm), map_one, one_mul]
  refine ⟨U, V, hU, hV, ?_, ?_⟩
  · exact sub_add_cancel _ _
  · change p - Polynomial.C alpha * V + Polynomial.C beta * V = q
    linear_combination hdiff

/-- A polynomial completion off the code pencil through the anchors has
an error union of at least the code distance. -/
theorem locator_triple_distance_of_exact_errors {F X : Type*}
    [Field F] [Fintype X] [DecidableEq X]
    (z : X ↪ F) (A B E : Finset X) (U V w : F[X]) (u v : X → F)
    (alpha beta gamma : F) (hab : alpha ≠ beta)
    (D : ℕ) (hD : D ≤ Fintype.card X)
    (hU : U.natDegree ≤ Fintype.card X - D)
    (hV : V.natDegree ≤ Fintype.card X - D)
    (hw : w.natDegree ≤ Fintype.card X - D)
    (hoff : w ≠ U + Polynomial.C gamma * V)
    (ha : ∀ x ∉ A, U.eval (z x) + alpha * V.eval (z x) = u x + alpha * v x)
    (hb : ∀ x ∉ B, U.eval (z x) + beta * V.eval (z x) = u x + beta * v x)
    (he : ∀ x ∉ E, w.eval (z x) = u x + gamma * v x) :
    D ≤ ((A ∪ B) ∪ E).card := by
  let W := w - (U + Polynomial.C gamma * V)
  have hmul : (Polynomial.C gamma * V).natDegree ≤ Fintype.card X - D := by
    refine Polynomial.natDegree_mul_le.trans ?_
    simpa using hV
  have hdeg : W.natDegree ≤ Fintype.card X - D :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hw ((Polynomial.natDegree_add_le _ _).trans (max_le hU hmul)))
  refine locator_error_union_distance_of_residual z ((A ∪ B) ∪ E) W D hD
    (sub_ne_zero.mpr hoff) hdeg ?_
  intro x hx
  have hxA : x ∉ A := fun h => hx (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  have hxB : x ∉ B := fun h => hx (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hxE : x ∉ E := fun h => hx (Finset.mem_union.mpr (Or.inr h))
  simp only [W, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact (locator_residual_zero_off_anchor_errors _ _ _ _ _ _ _ _ hab
    (ha x hxA) (hb x hxB)).mpr (he x hxE)

/-- Bound the surviving band completions of one anchor pair, starting from
the actual polynomial heads and their exact error sets. -/
theorem first_sponsor_exact_band_completion_cap {I X F K : Type}
    [Fintype I] [Fintype X] [DecidableEq X] [Field F] [Field K] [DecidableEq F]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X ↪ F)
    (A B : Finset X) (E : I → Finset X) (U V : F[X]) (w : I → F[X])
    (u v : X → F) (alpha beta : F) (gamma : I ↪ F) (J : ℕ)
    (hab : alpha ≠ beta) (hga : ∀ i, gamma i ≠ alpha) (hgb : ∀ i, gamma i ≠ beta)
    (hn : Fintype.card X = 1073741824) (hJ : J ≤ 20233794)
    (hU : U.natDegree ≤ 536870911) (hV : V.natDegree ≤ 536870911)
    (hw : ∀ i, (w i).natDegree ≤ 536870911)
    (hoff : ∀ i, w i ≠ U + Polynomial.C (gamma i) * V)
    (ha : ∀ x, x ∈ A ↔ U.eval (z x) + alpha * V.eval (z x) ≠ u x + alpha * v x)
    (hb : ∀ x, x ∈ B ↔ U.eval (z x) + beta * V.eval (z x) ≠ u x + beta * v x)
    (hexact : ∀ i x, x ∈ E i ↔ (w i).eval (z x) ≠ u x + gamma i * v x)
    (hA : A.card ≤ 223512374) (hB : B.card ≤ 223512374)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hband : ∀ i, 536870913 ≤ ((A ∪ B) ∪ E i).card ∧
      ((A ∪ B) ∪ E i).card ≤ 536870913 + J)
    (hcross : ∀ i j, i ≠ j → 536870913 ≤ ((A ∪ E i) ∪ E j).card ∧
      536870913 ≤ ((B ∪ E i) ∪ E j).card)
    (ht : 223512374 < (A ∪ B).card)
    (hwidth : 100000 + 3 * (J : ℚ) ≤ first_sponsor_locator_width (A ∪ B).card) :
    Fintype.card I < 80000 := by
  classical
  let P := A ∪ B
  let e := P.card
  let k := 536870913 - e
  let g := e - 133666209
  have he : e ≤ 447024748 := by
    have hu := Finset.card_union_le A B
    change e ≤ A.card + B.card at hu
    omega
  have hD : 536870913 ≤ Fintype.card X := by omega
  have haP (x : X) (hx : x ∉ P) :
      U.eval (z x) + alpha * V.eval (z x) = u x + alpha * v x := by
    by_contra h
    exact hx (Finset.mem_union.mpr (Or.inl ((ha x).mpr h)))
  have hbP (x : X) (hx : x ∉ P) :
      U.eval (z x) + beta * V.eval (z x) = u x + beta * v x := by
    by_contra h
    exact hx (Finset.mem_union.mpr (Or.inr ((hb x).mpr h)))
  have outer (i : I) : (Finset.univ \ P) ∩ E i = E i \ P := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hconstruct (i : I) := reciprocal_locator_of_error_union z P (E i)
    U V (w i) u v alpha beta (gamma i) hab (hgb i) haP hbP (hexact i) 536870913 J hD
    (by simpa [hn] using hU) (by simpa [hn] using hV) (by simpa [hn] using hw i)
    (hoff i) (hband i)
  simp only [outer] at hconstruct
  choose num den hden hnumDeg hdenDeg hfactor hroot hregular using fun i => (hconstruct i).2
  obtain ⟨R, hR, hRcard⟩ := locator_restriction_of_anchor_errors A B 223512374 hA hB
  obtain ⟨hs, hLpos, hLcap, hL, hg, hK, hmargin⟩ :=
    first_sponsor_locator_cubic_parameters e J ht he hwidth
  have hcardR : Fintype.card (↥R) = 2 * (e - 223512374) := by simpa using hRcard
  have hRpos : 0 < Fintype.card (↥R) := hcardR.symm ▸ hLpos
  letI : Nonempty (↥R) := Fintype.card_pos_iff.mp hRpos
  let restrict : (↥R) ↪ F := ⟨fun x => z x.val, fun _ _ h => Subtype.ext (z.injective h)⟩
  let labels : I ↪ F :=
    ⟨fun i => (gamma i - beta) / (gamma i - alpha), fun i j h =>
      gamma.injective (reciprocal_locator_parameter_inj hab (hga i) (hga j) h)⟩
  let agree (i : I) := (Finset.univ : Finset (↥R)).filter (fun x => x.val ∉ E i)
  let y (x : ↥R) :=
    (Lagrange.nodal (Finset.univ \ P) z).eval (z x.val) / (v x.val - V.eval (z x.val))
  let recv (x : ↥R) := if x.val ∈ A then y x else 0
  let slope (x : ↥R) := if x.val ∈ A then 0 else y x
  have hag i x (hx : x ∈ agree i) :
      (den i).eval (restrict x) ≠ 0 ∧
      (num i).eval (restrict x) / (den i).eval (restrict x) = recv x + labels i * slope x :=
    locator_fraction_agreement_of_exact_errors z A B (E i) (num i) (den i) U V (w i)
      u v alpha beta (gamma i) (hga i) (hgb i) ha hb (hexact i)
      (hroot i) (hfactor i) x.val (hR x.property) (Finset.mem_filter.mp hx).2
  have hpair : R ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp (hR hx) with hx | hx
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hx).1)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hx).1)
  have hgcard (i : I) : g ≤ (agree i).card := by
    have hcnt : (agree i).card = (R \ E i).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ heq
        exact Subtype.ext heq
      · intro x hx
        obtain ⟨hxR, hxE⟩ := Finset.mem_sdiff.mp hx
        exact ⟨⟨x, hxR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxE⟩, rfl⟩
    have hbudget := locator_agreement_card_on_restriction P (E i) R k 223512374
      hpair (hE i) (hconstruct i).1
    change R.card = 2 * (e - 223512374) at hRcard
    change R.card + (536870913 - e) ≤ (R \ E i).card + 223512374 at hbudget
    change e - 133666209 ≤ (agree i).card
    have hte : 223512374 < e := ht
    omega
  have hRcap : Fintype.card (↥R) ≤ 447024748 := hcardR.symm ▸ hLcap
  have hRL : (Fintype.card (↥R) : ℚ) = 2 * ((e : ℚ) - 223512374) := by
    rw [hcardR]
    exact hL
  exact first_sponsor_fraction_family_cap f hf z restrict A B E num den labels
    agree recv slope k J g hn.le hJ hA hB hE hband hcross hnumDeg hdenDeg hden
    hroot hregular hag hgcard hRcap
    ((e : ℚ) - 223512374) 173487626 89846165 313358539
    hs (by norm_num) (by norm_num) hRL hg hK hmargin

/-- A bound on exceptional completions yields a weighted surplus bound
even for pairs where the affine lower bound is negative. -/
theorem locator_completion_surplus_ge {I : Type*} [DecidableEq I]
    (completions exceptional : Finset I) (surplus : I → ℤ)
    (budget : ℕ) (affine : ℚ) (J : ℤ)
    (hcount : budget ≤ completions.card)
    (hbudget : exceptional.card ≤ budget)
    (hnonneg : ∀ i ∈ completions, 0 ≤ surplus i)
    (hgood : 0 < affine → ∀ i ∈ completions \ exceptional, J + 1 ≤ surplus i)
    (hround : 0 < affine → affine ≤ (J : ℚ) + 1) :
    ((completions.card : ℚ) - budget) * affine ≤
      ∑ i ∈ completions, (surplus i : ℚ) := by
  classical
  by_cases haffine : 0 < affine
  · have hcard : (completions \ exceptional).card +
        (completions ∩ exceptional).card = completions.card := by
      have h : completions \ (completions ∩ exceptional) = completions \ exceptional := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [← h]
      exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    have hinter : (completions ∩ exceptional).card ≤ exceptional.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hsize : (completions.card : ℚ) - budget ≤
        ((completions \ exceptional).card : ℚ) := by
      have hnat : completions.card ≤ (completions \ exceptional).card + budget := by
        omega
      have hcast : (completions.card : ℚ) ≤
          ((completions \ exceptional).card : ℚ) + budget := by exact_mod_cast hnat
      linarith only [hcast]
    calc
      _ ≤ ((completions \ exceptional).card : ℚ) * affine :=
        mul_le_mul_of_nonneg_right hsize haffine.le
      _ = ∑ _i ∈ completions \ exceptional, affine := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ completions \ exceptional, (surplus i : ℚ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hcast : (J : ℚ) + 1 ≤ (surplus i : ℚ) := by
          exact_mod_cast hgood haffine i hi
        exact (hround haffine).trans hcast
      _ ≤ ∑ i ∈ completions, (surplus i : ℚ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        intro i hi _
        exact_mod_cast hnonneg i hi
  · have hcast : (budget : ℚ) ≤ completions.card := by exact_mod_cast hcount
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcast) (le_of_not_gt haffine)).trans
      (Finset.sum_nonneg fun i hi => by exact_mod_cast hnonneg i hi)

/-- Account separately for the at most three deleted or collinear
completions and the small-surplus completions surviving those deletions. -/
theorem first_sponsor_pair_surplus_of_band {I : Type*} [DecidableEq I]
    (completions deleted : Finset I) (surplus : I → ℤ) (affine : ℚ) (J : ℤ)
    (hcard : completions.card = 1073741825 - 2)
    (hdeleted : deleted.card ≤ 3)
    (hnonneg : ∀ i ∈ completions, 0 ≤ surplus i)
    (hband : 0 < affine →
      ((completions \ deleted).filter (fun i => surplus i ≤ J)).card < 80000)
    (hround : 0 < affine → affine ≤ (J : ℚ) + 1) :
    (1073741825 - 2 - 80003 : ℚ) * affine ≤
      ∑ i ∈ completions, (surplus i : ℚ) := by
  by_cases ha : 0 < affine
  · let band := (completions \ deleted).filter (fun i => surplus i ≤ J)
    have hc : (deleted ∪ band).card ≤ 80003 := by
      have hu := Finset.card_union_le deleted band
      have hb : band.card < 80000 := hband ha
      omega
    have hgood : ∀ i ∈ completions \ (deleted ∪ band), J + 1 ≤ surplus i := by
      intro i hi
      obtain ⟨hi, hout⟩ := Finset.mem_sdiff.mp hi
      by_contra h
      have hnd : i ∉ deleted := fun hd => hout (Finset.mem_union.mpr (Or.inl hd))
      have hb : i ∈ band :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, hnd⟩, by omega⟩
      exact hout (Finset.mem_union.mpr (Or.inr hb))
    have hbudget : 80003 ≤ completions.card := by omega
    have hs := locator_completion_surplus_ge completions (deleted ∪ band) surplus
      80003 affine J hbudget hc hnonneg (fun _ => hgood) hround
    simpa only [hcard, Nat.cast_sub (by decide : 2 ≤ (1073741825 : ℕ)), Nat.cast_ofNat] using hs
  · have hz : (1073741825 - 2 - 80003 : ℚ) * affine ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt ha)
    exact hz.trans (Finset.sum_nonneg fun i hi => by exact_mod_cast hnonneg i hi)

/-- For one anchor pair, the polynomial completion cap pays for the
affine surplus lower bound after at most three deletions. -/
theorem first_sponsor_exact_pair_surplus {I X F K : Type}
    [DecidableEq I] [Fintype X] [DecidableEq X] [Field F] [Field K] [DecidableEq F]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X ↪ F)
    (A B : Finset X) (E : I → Finset X) (U V : F[X]) (w : I → F[X])
    (u v : X → F) (alpha beta : F) (gamma : I ↪ F)
    (completions deleted : Finset I)
    (hcard : completions.card = 1073741825 - 2) (hdeleted : deleted.card ≤ 3)
    (hab : alpha ≠ beta) (hn : Fintype.card X = 1073741824)
    (hU : U.natDegree ≤ 536870911) (hV : V.natDegree ≤ 536870911)
    (hw : ∀ i ∈ completions \ deleted, (w i).natDegree ≤ 536870911)
    (hga : ∀ i ∈ completions \ deleted, gamma i ≠ alpha)
    (hgb : ∀ i ∈ completions \ deleted, gamma i ≠ beta)
    (hoff : ∀ i ∈ completions \ deleted, w i ≠ U + Polynomial.C (gamma i) * V)
    (ha : ∀ x, x ∈ A ↔ U.eval (z x) + alpha * V.eval (z x) ≠ u x + alpha * v x)
    (hb : ∀ x, x ∈ B ↔ U.eval (z x) + beta * V.eval (z x) ≠ u x + beta * v x)
    (hexact : ∀ i ∈ completions \ deleted, ∀ x,
      x ∈ E i ↔ (w i).eval (z x) ≠ u x + gamma i * v x)
    (hA : A.card ≤ 223512374) (hB : B.card ≤ 223512374)
    (hE : ∀ i ∈ completions \ deleted, (E i).card ≤ 223512374)
    (hdist : ∀ i ∈ completions \ deleted, 536870913 ≤ ((A ∪ B) ∪ E i).card)
    (hcross : ∀ i ∈ completions \ deleted, ∀ j ∈ completions \ deleted, i ≠ j →
      536870913 ≤ ((A ∪ E i) ∪ E j).card ∧ 536870913 ≤ ((B ∪ E i) ∪ E j).card) :
    let affine := (first_sponsor_locator_width (A ∪ B).card - 100003) / 3
    (1073741825 - 2 - 80003 : ℚ) * affine ≤
      ∑ i ∈ completions, ((((A ∪ B) ∪ E i).card - 536870913 : ℕ) : ℚ) := by
  classical
  let affine := (first_sponsor_locator_width (A ∪ B).card - 100003) / 3
  let surplus : I → ℤ := fun i => (((A ∪ B) ∪ E i).card - 536870913 : ℕ)
  change (1073741825 - 2 - 80003 : ℚ) * affine ≤
    ∑ i ∈ completions, ((((A ∪ B) ∪ E i).card - 536870913 : ℕ) : ℚ)
  have hnneg (i : I) (_ : i ∈ completions) : 0 ≤ surplus i := by
    dsimp only [surplus]
    positivity
  by_cases hpos : 0 < affine
  · have he : (A ∪ B).card ≤ 447024748 := by
      have hu := Finset.card_union_le A B
      omega
    obtain ⟨htQ, J, hJ, hwidth, hround⟩ := first_sponsor_locator_band_of_pair_union
      (A ∪ B).card (by exact_mod_cast he) hpos
    have ht : 223512374 < (A ∪ B).card := by exact_mod_cast htQ
    let kept := (completions \ deleted).filter (fun i => surplus i ≤ (J : ℤ))
    have hkept (i : ↥kept) : i.val ∈ completions \ deleted :=
      (Finset.mem_filter.mp i.property).1
    have hband (i : ↥kept) : 536870913 ≤ ((A ∪ B) ∪ E i.val).card ∧
        ((A ∪ B) ∪ E i.val).card ≤ 536870913 + J := by
      have hlo := hdist i.val (hkept i)
      have hhi := (Finset.mem_filter.mp i.property).2
      change ((((A ∪ B) ∪ E i.val).card - 536870913 : ℕ) : ℤ) ≤ J at hhi
      exact ⟨hlo, by omega⟩
    let labels : (↥kept) ↪ F := ⟨fun i => gamma i.val,
      fun _ _ h => Subtype.ext (gamma.injective h)⟩
    have hcap := first_sponsor_exact_band_completion_cap f hf z A B (fun i : ↥kept => E i.val)
      U V (fun i => w i.val) u v alpha beta labels J hab
      (fun i => hga i.val (hkept i)) (fun i => hgb i.val (hkept i)) hn hJ hU hV
      (fun i => hw i.val (hkept i)) (fun i => hoff i.val (hkept i)) ha hb
      (fun i => hexact i.val (hkept i)) hA hB (fun i => hE i.val (hkept i)) hband
      (fun i j hij => hcross i.val (hkept i) j.val (hkept j) (fun h => hij (Subtype.ext h)))
      ht hwidth
    have hsmall : kept.card < 80000 := by simpa using hcap
    simpa only [surplus, Int.cast_natCast] using first_sponsor_pair_surplus_of_band completions deleted surplus
      affine (J : ℤ) hcard hdeleted hnneg (fun _ => hsmall)
      (fun _ => by exact_mod_cast hround)
  · have hz : (1073741825 - 2 - 80003 : ℚ) * affine ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hpos)
    exact hz.trans (Finset.sum_nonneg fun _ _ => by positivity)

/-- Ordered triples group by their first two indices, each distinct pair
being completed by precisely the heads outside that pair. -/
theorem locator_sum_over_pair_completions {I M : Type*}
    [Fintype I] [DecidableEq I] [AddCommMonoid M]
    (pairs : Finset (I × I)) (mass : (I × I) × I → M) :
    (∑ p ∈ (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2), mass p) =
      ∑ q ∈ pairs, ∑ k ∈ (Finset.univ.erase q.1).erase q.2, mass (q, k) := by
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  tauto

/-- The number of ordered distinct triples is the number of ordered
distinct anchor pairs times the size of each completion set. -/
theorem locator_card_of_pair_completions {I : Type*} [Fintype I] [DecidableEq I]
    (pairs : Finset (I × I)) (hdistinct : ∀ q ∈ pairs, q.1 ≠ q.2) :
    ((pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)).card =
      pairs.card * (Fintype.card I - 2) := by
  calc
    _ = ∑ q ∈ pairs, ∑ _k ∈ (Finset.univ.erase q.1).erase q.2, (1 : ℕ) := by
      simpa using locator_sum_over_pair_completions pairs (fun _ => (1 : ℕ))
    _ = ∑ _q ∈ pairs, (Fintype.card I - 2) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq2 : q.2 ∈ (Finset.univ : Finset I).erase q.1 :=
        Finset.mem_erase.mpr ⟨(hdistinct q hq).symm, Finset.mem_univ _⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hq2,
        Finset.card_erase_of_mem (Finset.mem_univ q.1), Finset.card_univ, Nat.sub_sub, Nat.cast_id] <;> rfl
    _ = _ := by simp [nsmul_eq_mul]

/-- Counting the distinct ordered anchor pairs by their first head. -/
theorem locator_ordered_pair_card {I : Type*} [Fintype I] [DecidableEq I] :
    ((Finset.univ : Finset (I × I)).filter (fun q => q.1 ≠ q.2)).card =
      Fintype.card I * (Fintype.card I - 1) := by
  have hrow (i : I) :
      ((Finset.univ : Finset I).filter (fun j => i ≠ j)).card = Fintype.card I - 1 := by
    have h : (Finset.univ : Finset I).filter (fun j => i ≠ j) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact not_congr eq_comm
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  calc
    _ = ∑ i : I, ((Finset.univ : Finset I).filter (fun j => i ≠ j)).card := by
      simp only [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := by simp [hrow, nsmul_eq_mul]

/-- Restricting distinct triples to heads in a finite set gives the falling
factorial of the size of that set. -/
theorem locator_distinct_triples_on_finset {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) :
    let pairs := (Finset.univ : Finset (I × I)).filter (fun q => q.1 ≠ q.2)
    let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
    (triples.filter (fun p => p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ p.2 ∈ S)).card =
      S.card * (S.card - 1) * (S.card - 2) := by
  classical
  let J := {i // i ∈ S}
  let e : J ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let f : (J × J) × J ↪ (I × I) × I := (e.prodMap e).prodMap e
  let pairs := (Finset.univ : Finset (J × J)).filter (fun q => q.1 ≠ q.2)
  let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
  have hmap : triples.map f =
      (((((Finset.univ : Finset (I × I)).filter (fun q => q.1 ≠ q.2)) ×ˢ
        Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)).filter
          (fun p => p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ p.2 ∈ S)) := by
    ext p
    rcases p with ⟨⟨a, b⟩, c⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, and_true]
    constructor
    · rintro ⟨⟨⟨i, j⟩, k⟩, hp, he⟩
      change ((i.val, j.val), k.val) = ((a, b), c) at he
      have he' : i.val = a ∧ j.val = b ∧ k.val = c := by
        simpa only [Prod.mk.injEq, and_assoc] using he
      obtain ⟨rfl, rfl, rfl⟩ := he'
      have h : i ≠ j ∧ k ≠ i ∧ k ≠ j := by
        simpa [triples, pairs] using hp
      exact ⟨⟨fun hij => h.1 (Subtype.ext hij), fun hki => h.2.1 (Subtype.ext hki),
        fun hkj => h.2.2 (Subtype.ext hkj)⟩, i.property, j.property, k.property⟩
    · rintro ⟨⟨hab, hca, hcb⟩, ha, hb, hc⟩
      refine ⟨((⟨a, ha⟩, ⟨b, hb⟩), ⟨c, hc⟩), ?_, rfl⟩
      simp only [triples, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true]
      exact ⟨fun h => hab (congrArg Subtype.val h), fun h => hca (congrArg Subtype.val h),
        fun h => hcb (congrArg Subtype.val h)⟩
  dsimp only
  rw [← hmap, Finset.card_map]
  have hc := locator_card_of_pair_completions pairs
    (fun q hq => (Finset.mem_filter.mp hq).2)
  change triples.card = _ at hc
  rw [hc, show pairs.card = _ from locator_ordered_pair_card (I := J)]
  simp [J]

/-- If the first head determines the other two up to permutation, the
number of ordered exceptional triples is at most twice the head count. -/
theorem locator_triple_card_le_twice_of_unique_other_heads {I : Type*}
    [Fintype I] [DecidableEq I] (S : Finset ((I × I) × I))
    (hdistinct : ∀ p ∈ S, p.1.2 ≠ p.2)
    (hunique : ∀ p ∈ S, ∀ q ∈ S, p.1.1 = q.1.1 →
      ({p.1.2, p.2} : Finset I) = {q.1.2, q.2}) :
    S.card ≤ 2 * Fintype.card I := by
  classical
  let idx := Fintype.equivFin I
  let key : (I × I) × I → I × Bool :=
    fun p => (p.1.1, decide (idx p.1.2 < idx p.2))
  have hk : Set.InjOn key S := by
    rintro ⟨⟨a, b⟩, c⟩ hp ⟨⟨d, e⟩, f⟩ hq heq
    have ha : a = d := congrArg Prod.fst heq
    have hbc : b ≠ c := hdistinct _ hp
    have hpair : ({b, c} : Finset I) = {e, f} := hunique _ hp _ hq ha
    have hb : b = e ∨ b = f := by
      have hm : b ∈ ({e, f} : Finset I) := by
        rw [← hpair]
        simp
      simpa using hm
    have hc : c = e ∨ c = f := by
      have hm : c ∈ ({e, f} : Finset I) := by
        rw [← hpair]
        simp
      simpa using hm
    rcases hb with hb | hb
    · rcases hc with hc | hc
      · exact (hbc (hb.trans hc.symm)).elim
      · exact Prod.ext (Prod.ext ha hb) hc
    · rcases hc with hc | hc
      · have hbit : decide (idx b < idx c) = decide (idx c < idx b) := by
          have h := congrArg Prod.snd heq
          change decide (idx b < idx c) = decide (idx e < idx f) at h
          simpa only [← hb, ← hc] using h
        have hidx : idx b ≠ idx c := fun h => hbc (idx.injective h)
        rcases lt_or_gt_of_ne hidx with hlt | hgt
        · simp [hlt, not_lt_of_ge hlt.le] at hbit
        · simp [hgt, not_lt_of_ge hgt.le] at hbit
      · exact (hbc (hb.trans hc.symm)).elim
  calc
    S.card = (S.image key).card := (Finset.card_image_of_injOn hk).symm
    _ ≤ (Finset.univ : Finset (I × Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 2 * Fintype.card I := by simp [Fintype.card_prod, Nat.mul_comm]

/-- For one anchor pair, remove the exceptional completion and one endpoint
from each of the two possible exceptional pairs through a single anchor. -/
theorem locator_delete_three_exceptional_completions {I : Type*} [DecidableEq I]
    (S : Finset I) (P : I → Prop) (R₁ R₂ : I → I → Prop)
    (hP : ∀ i ∈ S, ∀ j ∈ S, P i → P j → i = j)
    (hR₁ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      R₁ i j → R₁ k l → ({i, j} : Finset I) = {k, l})
    (hR₂ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      R₂ i j → R₂ k l → ({i, j} : Finset I) = {k, l}) :
    ∃ D : Finset I, D.card ≤ 3 ∧
      (∀ i ∈ S \ D, ¬ P i) ∧
      (∀ i ∈ S \ D, ∀ j ∈ S \ D, ¬ R₁ i j ∧ ¬ R₂ i j) := by
  classical
  have hp : ∃ D : Finset I, D.card ≤ 1 ∧ ∀ i ∈ S, P i → i ∈ D := by
    by_cases h : ∃ i ∈ S, P i
    · obtain ⟨i, hi, hpi⟩ := h
      exact ⟨{i}, by simp, fun j hj hpj => Finset.mem_singleton.mpr (hP j hj i hi hpj hpi)⟩
    · exact ⟨∅, by simp, fun i hi hpi => (h ⟨i, hi, hpi⟩).elim⟩
  have hr (R : I → I → Prop)
      (hu : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
        R i j → R k l → ({i, j} : Finset I) = {k, l}) :
      ∃ D : Finset I, D.card ≤ 1 ∧ ∀ i ∈ S, ∀ j ∈ S, R i j → i ∈ D ∨ j ∈ D := by
    by_cases h : ∃ i ∈ S, ∃ j ∈ S, R i j
    · obtain ⟨i, hi, j, hj, hij⟩ := h
      refine ⟨{i}, by simp, fun k hk l hl hkl => ?_⟩
      have hm : i ∈ ({k, l} : Finset I) := by
        rw [← hu i hi j hj k hk l hl hij hkl]
        simp
      simpa [eq_comm] using hm
    · exact ⟨∅, by simp, fun i hi j hj hij => (h ⟨i, hi, j, hj, hij⟩).elim⟩
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, hB, hBhit⟩ := hr R₁ hR₁
  obtain ⟨C, hC, hChit⟩ := hr R₂ hR₂
  refine ⟨(A ∪ B) ∪ C, ?_, ?_, ?_⟩
  · have hAB := Finset.card_union_le A B
    have hABC := Finset.card_union_le (A ∪ B) C
    omega
  · intro i hi hpi
    have h := Finset.mem_sdiff.mp hi
    exact h.2 (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (hp i h.1 hpi)))))
  · intro i hi j hj
    have hi' := Finset.mem_sdiff.mp hi
    have hj' := Finset.mem_sdiff.mp hj
    constructor
    · intro hij
      rcases hBhit i hi'.1 j hj'.1 hij with hit | hit
      · exact hi'.2 (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hit))))
      · exact hj'.2 (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hit))))
    · intro hij
      rcases hChit i hi'.1 j hj'.1 hij with hit | hit
      · exact hi'.2 (Finset.mem_union.mpr (.inr hit))
      · exact hj'.2 (Finset.mem_union.mpr (.inr hit))

open ProximityGap.IncidenceAffineLines in
/-- At a fixed anchor pair, disjointness of three-head lines lets us
retain completions whose anchor and cross triples are all noncollinear. -/
theorem locator_delete_three_collinear_completions {F I X : Type}
    [Field F] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (C : Submodule F (X → F)) (u v : X → F) (γ : I → F)
    (w : I → X → F) (E : I → Finset X)
    (hinj : Function.Injective γ) (hw : ∀ i, w i ∈ C)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hagree : ∀ i x, x ∉ E i → w i x = u x + γ i * v x)
    (hcap : ∀ U V, (@Finset.filter I (OnLine γ w U V)
      (Classical.decPred _) Finset.univ).card ≤ 3)
    (hdistance : ∀ z ∈ C, ∀ B : Finset X, B.card < 536870913 →
      (∀ x ∉ B, z x = 0) → z = 0)
    (a b : I) (hab : a ≠ b) :
    let S := (Finset.univ.erase a).erase b
    ∃ D : Finset I, D.card ≤ 3 ∧
      (∀ i ∈ S \ D, ¬ CollinearTriple γ w a b i) ∧
      (∀ i ∈ S \ D, ∀ j ∈ S \ D, i ≠ j →
        ¬ CollinearTriple γ w a i j ∧ ¬ CollinearTriple γ w b i j) := by
  classical
  let S := (Finset.univ.erase a).erase b
  have hout (i : I) (hi : i ∈ S) : i ≠ a ∧ i ≠ b :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩
  have hu (c i j k l : I) (hci : c ≠ i) (hcj : c ≠ j) (hij : i ≠ j)
      (hck : c ≠ k) (hcl : c ≠ l) (hkl : k ≠ l)
      (h₁ : CollinearTriple γ w c i j) (h₂ : CollinearTriple γ w c k l) :
      ({i, j} : Finset I) = {k, l} :=
    ProximityGap.RichPencilDisjoint.other_heads_eq_of_collinear_triples
      C u v γ w Finset.univ E 536870913 223512374 c i j k l hinj (by decide)
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (Finset.mem_univ _) (Finset.mem_univ _) hci hcj hij hck hcl hkl h₁ h₂
      (fun i _ => hw i) (fun i _ => hagree i) (fun i _ => hE i) hcap hdistance
  have hP : ∀ i ∈ S, ∀ j ∈ S, CollinearTriple γ w a b i →
      CollinearTriple γ w a b j → i = j := by
    intro i hi j hj h₁ h₂
    have he := hu a b i b j hab (hout i hi).1.symm (hout i hi).2.symm
      hab (hout j hj).1.symm (hout j hj).2.symm h₁ h₂
    have hm : i ∈ ({b, j} : Finset I) := by
      rw [← he]
      simp
    simpa [(hout i hi).2] using hm
  have hR (c : I) (hc : ∀ i ∈ S, i ≠ c) :
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
        (i ≠ j ∧ CollinearTriple γ w c i j) →
        (k ≠ l ∧ CollinearTriple γ w c k l) →
        ({i, j} : Finset I) = {k, l} := by
    intro i hi j hj k hk l hl h₁ h₂
    exact hu c i j k l (hc i hi).symm (hc j hj).symm h₁.1
      (hc k hk).symm (hc l hl).symm h₂.1 h₁.2 h₂.2
  obtain ⟨D, hD, hkeep, hcross⟩ := locator_delete_three_exceptional_completions S
    (CollinearTriple γ w a b) (fun i j => i ≠ j ∧ CollinearTriple γ w a i j)
    (fun i j => i ≠ j ∧ CollinearTriple γ w b i j) hP
    (hR a (fun i hi => (hout i hi).1)) (hR b (fun i hi => (hout i hi).2))
  refine ⟨D, hD, hkeep, fun i hi j hj hne => ⟨?_, ?_⟩⟩
  · exact fun h => (hcross i hi j hj).1 ⟨hne, h⟩
  · exact fun h => (hcross i hi j hj).2 ⟨hne, h⟩

open ProximityGap.IncidenceAffineLines in
set_option maxHeartbeats 1000000 in
/-- The local surplus bound follows from polynomial evaluations with
exact errors once the three-head line cap is available. -/
theorem first_sponsor_pair_surplus_of_polynomial_heads {I X F K : Type}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Field F] [Field K] [DecidableEq F]
    (f : F[X] →+* K) (hf : Function.Injective f) (z : X ↪ F)
    (C : Submodule F (X → F)) (u v : X → F) (γ : I ↪ F)
    (w : I → F[X]) (E : I → Finset X)
    (hb : Fintype.card I = 1073741825) (hn : Fintype.card X = 1073741824)
    (hw : ∀ i, (w i).natDegree ≤ 536870911)
    (hwC : ∀ i, (fun x => (w i).eval (z x)) ∈ C)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hexact : ∀ i x, x ∈ E i ↔ (w i).eval (z x) ≠ u x + γ i * v x)
    (hcap : ∀ U V, (@Finset.filter I
      (OnLine γ (fun i x => (w i).eval (z x)) U V)
      (Classical.decPred _) Finset.univ).card ≤ 3)
    (hdistance : ∀ y ∈ C, ∀ B : Finset X, B.card < 536870913 →
      (∀ x ∉ B, y x = 0) → y = 0)
    (a b : I) (hab : a ≠ b) :
    (1073741825 - 2 - 80003 : ℚ) *
      ((first_sponsor_locator_width (E a ∪ E b).card - 100003) / 3) ≤
      ∑ i ∈ (Finset.univ.erase a).erase b,
        (((((E a ∪ E b) ∪ E i).card - 536870913 : ℕ)) : ℚ) := by
  classical
  let W : I → X → F := fun i x => (w i).eval (z x)
  have hag (i : I) (x : X) (hx : x ∉ E i) : W i x = u x + γ i * v x := by
    by_contra h
    exact hx ((hexact i x).mpr h)
  let T := fun i => (E i)ᶜ
  have hT (i : I) (x : X) (hx : x ∈ T i) : W i x = u x + γ i • v x :=
    hag i x (Finset.mem_compl.mp hx)
  have hdist {i j k : I} (hij : i ≠ j) (hbad : ¬ CollinearTriple γ W i j k) :
      536870913 ≤ ((E i ∪ E j) ∪ E k).card := by
    have h := error_union_gt_of_noncollinear γ W γ.injective C 536870912
      (fun y hy ⟨B, hB, hyB⟩ => hdistance y hy B (by omega) hyB)
      T u v hij (hwC i) (hwC j) (hwC k) (hT i) (hT j) (hT k) hbad
    simpa only [T, compl_compl] using h
  obtain ⟨D, hD, hkeep, hcross⟩ := locator_delete_three_collinear_completions
    C u v γ W E γ.injective hwC hE hag hcap hdistance a b hab
  let S := (Finset.univ.erase a).erase b
  have hba : b ∈ (Finset.univ : Finset I).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hS : S.card = 1073741825 - 2 := by
    simp only [S, Finset.card_erase_of_mem hba, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hb]
  have hout (i : I) (hi : i ∈ S \ D) : i ≠ a ∧ i ≠ b := by
    have h := Finset.mem_erase.mp (Finset.mem_sdiff.mp hi).1
    exact ⟨(Finset.mem_erase.mp h.2).1, h.1⟩
  have hlabel : γ a ≠ γ b := fun h => hab (γ.injective h)
  obtain ⟨U, V, hU, hV, hUa, hUb⟩ := locator_code_pencil_of_anchors
    (w a) (w b) (γ a) (γ b) 536870911 hlabel (hw a) (hw b)
  have onPencil (i : I) (h : U + Polynomial.C (γ i) * V = w i) :
      OnLine γ W (fun x => U.eval (z x)) (fun x => V.eval (z x)) i := by
    funext x
    have h' := congrArg (fun p : F[X] => p.eval (z x)) h
    simpa [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] using h'.symm
  have errorsOf (i : I) (h : U + Polynomial.C (γ i) * V = w i) (x : X) :
      x ∈ E i ↔ U.eval (z x) + γ i * V.eval (z x) ≠ u x + γ i * v x := by
    rw [hexact]
    have h' := congrArg (fun p : F[X] => p.eval (z x)) h
    rw [← h']
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  refine first_sponsor_exact_pair_surplus f hf z (E a) (E b) E U V w u v
    (γ a) (γ b) γ S D hS hD hlabel hn hU hV (fun i _ => hw i)
    (fun i hi h => (hout i hi).1 (γ.injective h))
    (fun i hi h => (hout i hi).2 (γ.injective h)) ?_
    (errorsOf a hUa) (errorsOf b hUb) (fun i _ => hexact i) (hE a) (hE b)
    (fun i _ => hE i) (fun i hi => hdist hab (hkeep i hi)) ?_
  · intro i hi heq
    exact hkeep i hi ⟨_, _, onPencil a hUa, onPencil b hUb, onPencil i heq.symm⟩
  · intro i hi j hj hij
    have h := hcross i hi j hj hij
    exact ⟨hdist (hout i hi).1.symm h.1, hdist (hout i hi).2.symm h.2⟩

/-- Common agreements are the complement of the union of the three exact
error sets, so the cardinal partition is independent of collinearity. -/
theorem locator_triple_agreement_partition {X : Type*} [Fintype X] [DecidableEq X]
    (A B C : Finset X) :
    ((A ∪ B) ∪ C).card +
      (((Finset.univ \ A) ∩ (Finset.univ \ B)) ∩ (Finset.univ \ C)).card =
        Fintype.card X := by
  classical
  have h : ((Finset.univ \ A) ∩ (Finset.univ \ B)) ∩ (Finset.univ \ C) =
      Finset.univ \ ((A ∪ B) ∪ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  rw [h, Nat.add_comm, ← Finset.card_univ]
  exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)

/-- The first agreement moment is bounded below by the pointwise error
budget, using the exact complement as the agreement set of each head. -/
theorem locator_first_moment_of_error_budget {I X : Type*}
    [Fintype I] [Fintype X] [DecidableEq X] (E : I → Finset X) (t : ℕ)
    (hE : ∀ i, (E i).card ≤ t) :
    (Fintype.card I : ℤ) * ((Fintype.card X : ℤ) - t) ≤
      ∑ x, ProximityGap.PairUnionMoment.degree (fun i => Finset.univ \ E i) x := by
  classical
  rw [← ProximityGap.PairUnionMoment.sum_card_eq_sum_degree]
  have hpoint (i : I) :
      (Fintype.card X : ℤ) - t ≤ (((Finset.univ : Finset X) \ E i).card : ℤ) := by
    have hsum : ((Finset.univ : Finset X) \ E i).card + (E i).card = Fintype.card X := by
      rw [← Finset.card_univ]
      exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have hi := hE i
    omega
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using (Finset.sum_le_sum
    (s := (Finset.univ : Finset I)) (fun i _ => hpoint i))

private theorem locator_degree_eq_count {I X : Type*} [Fintype I] [DecidableEq X]
    (T : I → Finset X) (x : X) :
    ((Finset.univ.filter (fun i : I => x ∈ T i)).card : ℤ) =
      ProximityGap.PairUnionMoment.degree T x := by
  simp only [ProximityGap.PairUnionMoment.degree, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x ∈ T i
  · simp [hi]
  · simp [hi]

/-- The cubic agreement moment is exactly the total intersection mass of
all ordered triples, including those with repeated heads. -/
theorem locator_third_moment_eq_triple_mass {I X : Type}
    [Fintype I] [Fintype X] [DecidableEq X] (T : I → Finset X) :
    (∑ x, (ProximityGap.PairUnionMoment.degree T x)^3) =
      ∑ i, ∑ j, ∑ k, ((T i ∩ T j ∩ T k).card : ℤ) := by
  classical
  have h := ProximityGap.IncidenceTripleMass.sum_card_triple_inter_eq_sum_degree_cube T
  simpa only [Nat.cast_sum, Nat.cast_pow, locator_degree_eq_count] using
    congrArg (fun n : ℕ => (n : ℤ)) h.symm

/-- Double count coordinate incidences of ordered triples of distinct heads. -/
theorem locator_distinct_moment_eq_triple_mass {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] (T : I → Finset X) :
    let pairs := (Finset.univ : Finset (I × I)).filter (fun q => q.1 ≠ q.2)
    let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
    let d := ProximityGap.PairUnionMoment.degree T
    (∑ x, d x * (d x - 1) * (d x - 2)) =
      ∑ p ∈ triples, (((T p.1.1 ∩ T p.1.2) ∩ T p.2).card : ℤ) := by
  classical
  let pairs := (Finset.univ : Finset (I × I)).filter (fun q => q.1 ≠ q.2)
  let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
  let A := fun x : X => Finset.univ.filter (fun i : I => x ∈ T i)
  let agrees := fun (x : X) (p : (I × I) × I) => x ∈ (T p.1.1 ∩ T p.1.2) ∩ T p.2
  let d := ProximityGap.PairUnionMoment.degree T
  change (∑ x, d x * (d x - 1) * (d x - 2)) = ∑ p ∈ triples, _
  have hcount (x : X) : ((triples.filter (agrees x)).card : ℤ) =
      d x * (d x - 1) * (d x - 2) := by
    have hfilter : triples.filter (agrees x) =
        triples.filter (fun p => p.1.1 ∈ A x ∧ p.1.2 ∈ A x ∧ p.2 ∈ A x) := by
      ext p
      simp only [agrees, A, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      tauto
    rw [hfilter]
    have h := locator_distinct_triples_on_finset (A x)
    change (triples.filter _).card = _ at h
    have hd : ((A x).card : ℤ) = d x := locator_degree_eq_count T x
    rw [h, ← hd]
    by_cases hx : 2 ≤ (A x).card
    · push_cast [Nat.cast_sub hx, Nat.cast_sub (show 1 ≤ (A x).card by omega)]
      rfl
    · have hm : (A x).card = 0 ∨ (A x).card = 1 := by omega
      rcases hm with hm | hm
      · simp [hm]
      · simp [hm]
  calc
    _ = ∑ x, ((triples.filter (agrees x)).card : ℤ) :=
      Finset.sum_congr rfl (fun x _ => (hcount x).symm)
    _ = ∑ x, ∑ p ∈ triples, if agrees x p then (1 : ℤ) else 0 := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ p ∈ triples, ∑ x, if agrees x p then (1 : ℤ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      have hp : Finset.univ.filter (agrees · p) = (T p.1.1 ∩ T p.1.2) ∩ T p.2 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, agrees]
      rw [hp]
      simp

/-- The falling factorial counts ordered triples of distinct heads at a
coordinate. Repeated heads contribute at most three times the square of the
number of heads per coordinate. -/
theorem locator_third_moment_le_distinct_add_repeat_budget {I X : Type*}
    [Fintype I] [Fintype X] [DecidableEq X] (T : I → Finset X) :
    let d := ProximityGap.PairUnionMoment.degree T
    (∑ x, (d x)^3) ≤ (∑ x, d x * (d x - 1) * (d x - 2)) +
      3 * (Fintype.card X : ℤ) * (Fintype.card I : ℤ)^2 := by
  classical
  let d := ProximityGap.PairUnionMoment.degree T
  let b : ℤ := Fintype.card I
  change (∑ x, (d x)^3) ≤ _ + 3 * (Fintype.card X : ℤ) * b^2
  have hpoint (x : X) : (d x)^3 ≤ d x * (d x - 1) * (d x - 2) + 3 * b^2 := by
    have hle : d x ≤ b := by
      change ProximityGap.PairUnionMoment.degree T x ≤ (Fintype.card I : ℤ)
      rw [ProximityGap.PairUnionMoment.degree]
      calc
        _ ≤ ∑ _i : I, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : x ∈ T i
          · simp [hi]
          · simp [hi]
        _ = _ := by simp
    have hnonneg : 0 ≤ d x := ProximityGap.PairUnionMoment.degree_nonneg T x
    have hsq : (d x)^2 ≤ b^2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ b + d x by linarith)
      nlinarith only [hprod]
    calc
      (d x)^3 = d x * (d x - 1) * (d x - 2) + 3 * (d x)^2 - 2 * d x := by ring
      _ ≤ d x * (d x - 1) * (d x - 2) + 3 * b^2 := by linarith only [hnonneg, hsq]
  calc
    (∑ x, (d x)^3) ≤ ∑ x, (d x * (d x - 1) * (d x - 2) + 3 * b^2) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = _ := by simp [d, Finset.sum_add_distrib, mul_assoc, mul_left_comm]

/-- Convert the agreement moments into the exact mean-union hypothesis of
the sponsor ledger on the finite set of distinct ordered pairs. -/
theorem first_sponsor_mean_union_of_agreement_moments {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (T : I → Finset X) (hb : Fintype.card I = 1073741825)
    (hn : Fintype.card X = 1073741824)
    (h3 : ∑ x, (ProximityGap.PairUnionMoment.degree T x)^3 ≤
      (1073741824 - 536870913 : ℤ) * (1073741825 * 1073741824 * 1073741823) +
        2 * 536870913 * 1073741825 + 3 * 1073741824 * 1073741825^2)
    (h1 : (1073741825 : ℤ) * (1073741824 - 223512374) ≤
      ∑ x, ProximityGap.PairUnionMoment.degree T x) :
    let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
    (pairs.card : ℚ) * 397323129 ≤ ∑ p ∈ pairs,
      (((Finset.univ : Finset X) \ (T p.1 ∩ T p.2)).card : ℚ) := by
  let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  let mass : I × I → ℤ := fun p => ((Finset.univ : Finset X) \ (T p.1 ∩ T p.2)).card
  have hsum : (∑ p ∈ pairs, mass p) =
      ∑ i, ∑ j ∈ (Finset.univ : Finset I).erase i, mass (i, j) := by
    rw [show pairs = ((Finset.univ : Finset I) ×ˢ Finset.univ).filter
      (fun p => p.1 ≠ p.2) by simp [pairs]]
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact not_congr eq_comm
  have hmean := ProximityGap.PairUnionMoment.mean_pair_union_ge T
    850229450 _ _ (by norm_num) h3 h1
  change _ ≤ 3 * (850229450 : ℤ) *
    (∑ i, ∑ j ∈ (Finset.univ : Finset I).erase i, mass (i, j)) at hmean
  rw [← hsum] at hmean
  have hc : pairs.card = 1073741825 * 1073741824 := by
    have hc' := locator_ordered_pair_card (I := I)
    norm_num [pairs, hb] at hc' ⊢
    exact hc'
  have h : (pairs.card : ℤ) * 397323129 ≤ ∑ p ∈ pairs, mass p := by
    norm_num [hb, hn] at hmean
    norm_num [hc]
    omega
  have hQ : ((pairs.card : ℚ) * 397323129) ≤
      ∑ p ∈ pairs, (mass p : ℚ) := by exact_mod_cast h
  simpa only [mass, Int.cast_natCast] using hQ

set_option maxHeartbeats 800000 in
/-- The distinct-triple agreement budget and the per-head error budget
supply the two moment hypotheses for the sponsor pair-union bound. -/
theorem first_sponsor_mean_union_of_distinct_agreement {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (E : I → Finset X) (hb : Fintype.card I = 1073741825)
    (hn : Fintype.card X = 1073741824) (hE : ∀ i, (E i).card ≤ 223512374)
    (hdistinct :
      let d := ProximityGap.PairUnionMoment.degree (fun i => Finset.univ \ E i)
      (∑ x, d x * (d x - 1) * (d x - 2)) ≤
        (1073741824 - 536870913 : ℤ) * (1073741825 * 1073741824 * 1073741823) +
          2 * 536870913 * 1073741825) :
    let T := fun i => Finset.univ \ E i
    let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
    (pairs.card : ℚ) * 397323129 ≤ ∑ p ∈ pairs,
      (((Finset.univ : Finset X) \ (T p.1 ∩ T p.2)).card : ℚ) := by
  refine first_sponsor_mean_union_of_agreement_moments (fun i => Finset.univ \ E i)
    hb hn ?_ ?_
  · have h := locator_third_moment_le_distinct_add_repeat_budget (fun i => Finset.univ \ E i)
    dsimp only at h hdistinct
    rw [hb, hn] at h
    exact h.trans (add_le_add hdistinct le_rfl)
  · have h := locator_first_moment_of_error_budget E 223512374 hE
    rw [hb, hn] at h
    exact h

/-- The common-agreement and surplus contributions of a triple sum to at
most `n-D`, except when its error union is smaller than the distance. -/
theorem locator_agreement_surplus_ledger {T : Type*} (triples : Finset T)
    (errors agreements : T → ℕ) (n D : ℕ) (hD : D ≤ n)
    (hpartition : ∀ p ∈ triples, errors p + agreements p = n)
    (bad : T → Prop) [DecidablePred bad] (bound : ℕ)
    (hbad : (triples.filter bad).card ≤ bound)
    (hdist : ∀ p ∈ triples, ¬ bad p → D ≤ errors p) :
    (∑ p ∈ triples, (agreements p : ℤ)) +
      (∑ p ∈ triples, ((errors p - D : ℕ) : ℤ)) ≤
        ((n : ℤ) - D) * triples.card + (D : ℤ) * bound := by
  have hpoint (p : T) (hp : p ∈ triples) :
      (agreements p : ℤ) + ((errors p - D : ℕ) : ℤ) ≤
        (n : ℤ) - D + if bad p then (D : ℤ) else 0 := by
    have hpart := hpartition p hp
    by_cases h : bad p
    · simp only [if_pos h]
      omega
    · have hreg := hdist p hp h
      simp only [if_neg h]
      omega
  have hfilter : (∑ p ∈ triples, if bad p then (D : ℤ) else 0) =
      (D : ℤ) * (triples.filter bad).card := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, mul_comm]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ p ∈ triples, ((n : ℤ) - D + if bad p then (D : ℤ) else 0) :=
      Finset.sum_le_sum hpoint
    _ = ((n : ℤ) - D) * triples.card + (D : ℤ) * (triples.filter bad).card := by
      rw [Finset.sum_add_distrib, hfilter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ((n : ℤ) - D) * triples.card + (D : ℤ) * bound := by
      have hb : ((triples.filter bad).card : ℤ) ≤ (bound : ℤ) := by exact_mod_cast hbad
      have hD0 : (0 : ℤ) ≤ (D : ℤ) := by exact_mod_cast (Nat.zero_le D)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hD0)

set_option maxHeartbeats 800000 in
/-- The per-head radius, the exceptional triple count, and the distance
bound for all other triples give the sponsor mean pair-union threshold. -/
theorem first_sponsor_mean_union_of_error_unions {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (E : I → Finset X) (hb : Fintype.card I = 1073741825)
    (hn : Fintype.card X = 1073741824) (hE : ∀ i, (E i).card ≤ 223512374)
    (bad : (I × I) × I → Prop) [DecidablePred bad] :
    let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
    let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
    (triples.filter bad).card ≤ 2 * 1073741825 →
    (∀ p ∈ triples, ¬ bad p → 536870913 ≤ ((E p.1.1 ∪ E p.1.2) ∪ E p.2).card) →
    (pairs.card : ℚ) * 397323129 ≤ ∑ p ∈ pairs, (((E p.1 ∪ E p.2).card : ℕ) : ℚ) := by
  classical
  let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
  let T := fun i => (Finset.univ : Finset X) \ E i
  let errors := fun p : (I × I) × I => ((E p.1.1 ∪ E p.1.2) ∪ E p.2).card
  let agreements := fun p : (I × I) × I => ((T p.1.1 ∩ T p.1.2) ∩ T p.2).card
  dsimp only
  intro hbad hdist
  have hcard : triples.card = 1073741825 * 1073741824 * 1073741823 := by
    have hcount := locator_card_of_pair_completions pairs
      (fun p hp => (Finset.mem_filter.mp hp).2)
    change triples.card = _ at hcount
    rw [hcount, show pairs.card = _ from locator_ordered_pair_card (I := I), hb]
  have h := locator_agreement_surplus_ledger triples errors agreements
    1073741824 536870913 (by decide)
    (fun p _ => (locator_triple_agreement_partition (E p.1.1) (E p.1.2) (E p.2)).trans hn)
    bad (2 * 1073741825) hbad hdist
  rw [hcard] at h
  have hnonneg : 0 ≤ ∑ p ∈ triples, ((errors p - 536870913 : ℕ) : ℤ) :=
    Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have hmass := (le_add_of_nonneg_right hnonneg).trans h
  have hmean := first_sponsor_mean_union_of_distinct_agreement E hb hn hE (by
    dsimp only
    rw [locator_distinct_moment_eq_triple_mass T]
    exact hmass)
  have hpair (i j : I) : (Finset.univ : Finset X) \ (T i ∩ T j) = E i ∪ E j := by
    ext x
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_inter, Finset.mem_union, true_and]
    tauto
  simpa only [T, hpair] using hmean

open ProximityGap.IncidenceAffineLines in
set_option maxHeartbeats 800000 in
/-- The three-head line cap and code distance give the mean pair-union
threshold for the sponsor parameters. -/
theorem first_sponsor_mean_union_of_three_head_cap {F I X : Type}
    [Field F] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (C : Submodule F (X → F)) (u v : X → F) (γ : I → F)
    (w : I → X → F) (E : I → Finset X)
    (hb : Fintype.card I = 1073741825) (hn : Fintype.card X = 1073741824)
    (hinj : Function.Injective γ) (hw : ∀ i, w i ∈ C)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hagree : ∀ i x, x ∉ E i → w i x = u x + γ i * v x)
    (hcap : ∀ U V, (@Finset.filter I (OnLine γ w U V)
      (Classical.decPred _) Finset.univ).card ≤ 3)
    (hdistance : ∀ z ∈ C, ∀ B : Finset X, B.card < 536870913 →
      (∀ x ∉ B, z x = 0) → z = 0) :
    let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
    (pairs.card : ℚ) * 397323129 ≤ ∑ p ∈ pairs, ((E p.1 ∪ E p.2).card : ℚ) := by
  classical
  let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
  let bad := fun p : (I × I) × I => CollinearTriple γ w p.1.1 p.1.2 p.2
  have hdistinct {p : (I × I) × I} (hp : p ∈ triples) :
      p.1.1 ≠ p.1.2 ∧ p.1.1 ≠ p.2 ∧ p.1.2 ≠ p.2 := by
    have h := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp h.1).1).2,
      h.2.1.symm, h.2.2.symm⟩
  refine first_sponsor_mean_union_of_error_unions E hb hn hE bad ?_ ?_
  · change (triples.filter bad).card ≤ _
    rw [← hb]
    refine locator_triple_card_le_twice_of_unique_other_heads _ ?_ ?_
    · intro p hp
      exact (hdistinct (Finset.mem_filter.mp hp).1).2.2
    · rintro ⟨⟨a, b⟩, c⟩ hp ⟨⟨d, e⟩, f⟩ hq had
      change a = d at had
      subst d
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      obtain ⟨hab, hac, hbc⟩ := hdistinct hp'.1
      obtain ⟨hae, haf, hef⟩ := hdistinct hq'.1
      exact ProximityGap.RichPencilDisjoint.other_heads_eq_of_collinear_triples
        C u v γ w Finset.univ E 536870913 223512374 a b c e f hinj (by decide)
        (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
        (Finset.mem_univ _) (Finset.mem_univ _) hab hac hbc hae haf hef
        hp'.2 hq'.2 (fun i _ => hw i) (fun i _ => hagree i)
        (fun i _ => hE i) hcap hdistance
  · intro p hp hbad
    let T := fun i => (E i)ᶜ
    have hT (i : I) (x : X) (hx : x ∈ T i) : w i x = u x + γ i • v x :=
      hagree i x (Finset.mem_compl.mp hx)
    have hdist := error_union_gt_of_noncollinear γ w hinj C 536870912
      (fun z hz ⟨B, hB, hzB⟩ => hdistance z hz B (by omega) hzB)
      T u v (hdistinct hp).1 (hw _) (hw _) (hw _)
      (hT _) (hT _) (hT _) hbad
    simp only [T, compl_compl] at hdist
    exact hdist

set_option maxHeartbeats 800000 in
/-- For a canonical bad witness, the no-joint-explanation condition supplies
the three-head line cap needed for the mean pair-union threshold. -/
theorem first_sponsor_mean_union_of_bad_witness {F I X : Type}
    [Field F] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (C : Submodule F (X → F)) (u v : X → F) (γ : I → F)
    (w : I → X → F) (E : I → Finset X)
    (hb : Fintype.card I = 1073741825) (hn : Fintype.card X = 1073741824)
    (hinj : Function.Injective γ) (hw : ∀ i, w i ∈ C)
    (hE : ∀ i, (E i).card ≤ 223512374)
    (hagree : ∀ i x, x ∉ E i → w i x = u x + γ i * v x)
    (hno : ∀ i, ¬ ∃ f ∈ C, ∃ g ∈ C,
      ∀ x ∉ E i, f x = u x ∧ g x = v x)
    (hdistance : ∀ z ∈ C, ∀ B : Finset X, B.card < 536870913 →
      (∀ x ∉ B, z x = 0) → z = 0) :
    let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
    (pairs.card : ℚ) * 397323129 ≤ ∑ p ∈ pairs, ((E p.1 ∪ E p.2).card : ℚ) := by
  classical
  refine first_sponsor_mean_union_of_three_head_cap C u v γ w E hb hn hinj hw hE hagree
    (fun U V => ?_) hdistance
  let T := fun i => (E i)ᶜ
  refine ProximityGap.IncidenceConstantLineCap.bad_witness_line_cap_three γ w hinj
    Finset.univ C 536870912 223512374 ?_ (by decide) ?_ T u v
    (fun i _ => hw i) ?_ ?_ ?_ U V
  · simpa only [Finset.card_univ, hb] using
      (show 223512374 + 1 < 1073741825 by decide)
  · rintro z hz ⟨B, hB, hzero⟩
    exact hdistance z hz B (by omega) hzero
  · intro i _
    simpa only [T, compl_compl] using hE i
  · intro i _ x hx
    exact hagree i x (Finset.mem_compl.mp hx)
  · intro i _ h
    obtain ⟨f, hf, g, hg, hfg⟩ := h
    exact hno i ⟨f, hf, g, hg, fun x hx => hfg x (Finset.mem_compl.mpr hx)⟩

set_option maxHeartbeats 800000 in
/-- The per-head error budget gives the exact falling-cubic lower bound
required by the weighted triple ledger. -/
theorem first_sponsor_distinct_agreement_lower_of_error_budget {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] (E : I → Finset X)
    (hb : Fintype.card I = 1073741825) (hn : Fintype.card X = 1073741824)
    (hE : ∀ i, (E i).card ≤ 223512374) :
    let T := fun i => (Finset.univ : Finset X) \ E i
    let pairs := (Finset.univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
    let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
    let n : ℤ := 1073741824
    let g := (n + 1) * (n - 223512374)
    g * (g - n) * (g - 2 * n) ≤ n^2 *
      ∑ p ∈ triples, ((((T p.1.1 ∩ T p.1.2) ∩ T p.2).card : ℕ) : ℤ) := by
  classical
  let T := fun i => (Finset.univ : Finset X) \ E i
  let m := fun x : X => (Finset.univ.filter (fun i : I => x ∈ T i)).card
  let g : ℤ := (1073741824 + 1) * (1073741824 - 223512374)
  have hmass : g ≤ ∑ x, (m x : ℤ) := by
    have hm (x : X) : (m x : ℤ) = ProximityGap.PairUnionMoment.degree T x :=
      locator_degree_eq_count T x
    simp only [hm]
    simpa [g, T, hb, hn] using
      locator_first_moment_of_error_budget E 223512374 hE
  have hc (a : ℕ) : 6 * (a.choose 3 : ℤ) = (a : ℤ) * (a - 1) * (a - 2) := by
    by_cases ha : 2 ≤ a
    · have h := Nat.descFactorial_eq_factorial_mul_choose a 3
      have hn' : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
        rw [← show Nat.factorial 3 * a.choose 3 = 6 * a.choose 3 by rfl, ← h]
        change (a - 2) * ((a - 1) * (a * 1)) = _
        ring
      have hz := congrArg (fun k : ℕ => (k : ℤ)) hn'
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub ha] using hz
    · have ha' : a = 0 ∨ a = 1 := by omega
      rcases ha' with rfl | rfl
      all_goals decide
  have hlower := ProximityGap.IncidenceDistinctTripleMoment.falling_cubic_lower m g
    (by
      rw [hn]
      decide) (by
      rw [hn]
      decide) hmass
  simp only [hn, Nat.cast_sum, Finset.mul_sum, hc, m, locator_degree_eq_count] at hlower
  rw [← Finset.mul_sum] at hlower
  rw [locator_distinct_moment_eq_triple_mass T] at hlower
  simpa only [Nat.cast_ofNat] using hlower

/-- Combine the pair-completion surplus ledger with the ordered triple
agreement budget. The pair index enumerates ordered distinct pairs. -/
theorem first_sponsor_weighted_surplus_of_pairs {I : Type*} (pairs : Finset I)
    (e : I → ℚ) (surplus : I → ℤ) (agreements : ℤ)
    (hcard : pairs.card = 1073741825 * 1073741824)
    (hmean : (pairs.card : ℚ) * 397323129 ≤ ∑ i ∈ pairs, e i)
    (hlocal : ∀ i ∈ pairs, let b : ℚ := 1073741825
      let t : ℚ := 223512374
      let D : ℚ := 536870913
      let a : ℚ := 397000000
      let s := a - t
      let l := D - 2 * t
      let slope := (5 / 4 - 3 * l^2 / (4 * s^2) - l^3 / (2 * s^3)) / 3
      let value := ((s + l)^3 / (4 * s^2) - (D - a) - 100003) / 3
      (b - 2 - 80003) * (value + slope * (e i - a)) ≤ (surplus i : ℚ))
    (hlower : let n : ℤ := 1073741824
      let g := (n + 1) * (n - 223512374)
      g * (g - n) * (g - 2 * n) ≤ n^2 * agreements)
    (hupper : let n : ℤ := 1073741824
      let D : ℤ := 536870913
      let b := n + 1
      agreements + ∑ i ∈ pairs, surplus i ≤
        (n - D) * (b * (b - 1) * (b - 2)) + 2 * D * b) : False := by
  refine first_sponsor_weighted_surplus_contradiction agreements
    (∑ i ∈ pairs, surplus i) hlower hupper ?_
  have h := first_sponsor_pair_surplus_total pairs e (fun i => (surplus i : ℚ)) hmean hlocal
  norm_num [hcard] at h ⊢
  exact_mod_cast h

/-- Close the sponsor ledger on ordered triples using their common
agreement mass and the affine surplus bound for each anchor pair. -/
theorem first_sponsor_contradiction_of_triple_ledger {I : Type*}
    [Fintype I] [DecidableEq I] (pairs : Finset (I × I))
    (unionSize : I × I → ℚ) (errors agreements : (I × I) × I → ℕ)
    (bad : (I × I) × I → Prop) [DecidablePred bad]
    (hn : Fintype.card I = 1073741825)
    (hcard : pairs.card = 1073741825 * 1073741824)
    (hpair : ∀ q ∈ pairs, q.1 ≠ q.2)
    (hmean : (pairs.card : ℚ) * 397323129 ≤ ∑ q ∈ pairs, unionSize q)
    (hlocal : ∀ q ∈ pairs,
      (1073741825 - 2 - 80003 : ℚ) * ((first_sponsor_locator_width (unionSize q) - 100003) / 3) ≤
        ∑ k ∈ (Finset.univ.erase q.1).erase q.2, ((errors (q, k) - 536870913 : ℕ) : ℚ)) :
    let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
    (∀ p ∈ triples, errors p + agreements p = 1073741824) →
    (triples.filter bad).card ≤ 2 * 1073741825 →
    (∀ p ∈ triples, ¬ bad p → 536870913 ≤ errors p) →
    (let n : ℤ := 1073741824
     let g := (n + 1) * (n - 223512374)
     g * (g - n) * (g - 2 * n) ≤ n^2 * ∑ p ∈ triples, (agreements p : ℤ)) →
    False := by
  dsimp only
  intro hpartition hbad hdist hlower
  let triples := (pairs ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
  let mass := fun p : (I × I) × I => ((errors p - 536870913 : ℕ) : ℤ)
  let surplus := fun q : I × I => ∑ k ∈ (Finset.univ.erase q.1).erase q.2, mass (q, k)
  have hsum : (∑ p ∈ triples, mass p) = ∑ q ∈ pairs, surplus q :=
    locator_sum_over_pair_completions pairs mass
  have hcount : triples.card = pairs.card * (Fintype.card I - 2) :=
    locator_card_of_pair_completions pairs hpair
  have hu := locator_agreement_surplus_ledger triples errors agreements 1073741824 536870913
    (by decide) hpartition bad (2 * 1073741825) hbad hdist
  change (∑ p ∈ triples, (agreements p : ℤ)) + (∑ p ∈ triples, mass p) ≤ _ at hu
  rw [hsum] at hu
  refine first_sponsor_weighted_surplus_of_pairs pairs unionSize surplus
    (∑ p ∈ triples, (agreements p : ℤ)) hcard hmean ?_ hlower ?_
  · intro q hq
    have hq' := hlocal q hq
    have hscale :
        let a : ℚ := 397000000
        let t : ℚ := 223512374
        let D : ℚ := 536870913
        let s := a - t
        let l := D - 2 * t
        (first_sponsor_locator_width (unionSize q) - 100003) / 3 =
          ((s + l)^3 / (4 * s^2) - (D - a) - 100003) / 3 +
            ((5 / 4 - 3 * l^2 / (4 * s^2) - l^3 / (2 * s^3)) / 3) * (unionSize q - a) := by
      dsimp only [first_sponsor_locator_width]
      ring
    dsimp only at hscale ⊢
    rw [hscale] at hq'
    simp only [surplus, mass, Int.cast_sum, Int.cast_natCast]
    exact hq'
  · simpa [hcount, hcard, hn] using hu

end ProximityGap.MinimumSupportHeadPlane

#print axioms ProximityGap.MinimumSupportHeadPlane.residual_on_minimum_support
#print axioms ProximityGap.MinimumSupportHeadPlane.agreement_on_residual_line
#print axioms ProximityGap.MinimumSupportHeadPlane.affine_heads_on_minimum_support
#print axioms ProximityGap.MinimumSupportHeadPlane.tight_support_separation
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_reciprocal_locator_margins
#print axioms ProximityGap.MinimumSupportHeadPlane.residual_mul_nodal_complement
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_evaluation
#print axioms ProximityGap.MinimumSupportHeadPlane.support_symmetric_difference_bound
#print axioms ProximityGap.MinimumSupportHeadPlane.near_minimal_support_separation
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_near_minimal_locator_margins
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_weighted_locator_margins
#print axioms ProximityGap.MinimumSupportHeadPlane.residual_mul_nodal_complement_of_degree_band
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_cross_numerator_degree
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_common_agreement_bound
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_collinear_numerator_root
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_margin_tangent
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_regular_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_parameter_inj
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_symmetric_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.residual_mul_nodal_complement_regular
#print axioms ProximityGap.MinimumSupportHeadPlane.residual_nodal_quotient_of_degree_band
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_from_band_residual
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_cross_numerator_eq_zero_iff
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_fraction_common_agreement_bound
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_fraction_collinear_numerator_root
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_line_card_mul_le
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_completion_bound_of_cubic
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_cubic_upper_of_exception_budget
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_cubic_lower_of_head_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_completion_bound_of_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_locator_completion_cap
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_scaled_margin_of_tangent
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_locator_family_cap
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_sum_surplus_of_pair_union_mean
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_weighted_surplus_contradiction
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_pair_surplus_total
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_weighted_surplus_of_pairs
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_completion_surplus_ge
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_band_floor
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_pair_surplus_of_band
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_locator_line_cap
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_exception_budget_of_pair_lines
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_roots_share_on_fraction_line
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_numerator_roots
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_of_support_band
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_residual_zero_off_anchor_errors
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_of_exact_errors
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_residual_degree_of_error_union
#print axioms ProximityGap.MinimumSupportHeadPlane.reciprocal_locator_of_error_union
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_agreement_card_on_restriction
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_restriction_of_anchor_errors
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_fraction_agreement_on_anchor_difference
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_interpolation_at_common_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_triple_bound_of_affine_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_interpolation_on_graph
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_on_pair_graph_iff
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_fraction_exception_budget
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_family_regular_triple_bound
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_fraction_family_cap
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_locator_band_of_pair_union
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_locator_cubic_parameters
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_fraction_agreement_of_exact_errors
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_exact_band_completion_cap
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_exact_pair_surplus
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_agreement_surplus_ledger
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_sum_over_pair_completions
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_card_of_pair_completions
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_contradiction_of_triple_ledger
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_ordered_pair_card
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_triple_agreement_partition
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_code_pencil_of_anchors
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_error_union_distance_of_residual
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_triple_distance_of_exact_errors
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_mean_union_of_agreement_moments
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_first_moment_of_error_budget
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_third_moment_eq_triple_mass
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_third_moment_le_distinct_add_repeat_budget
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_mean_union_of_distinct_agreement
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_distinct_triples_on_finset
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_distinct_moment_eq_triple_mass
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_mean_union_of_error_unions
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_triple_card_le_twice_of_unique_other_heads
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_mean_union_of_three_head_cap
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_mean_union_of_bad_witness
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_distinct_agreement_lower_of_error_budget
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_delete_three_exceptional_completions
#print axioms ProximityGap.MinimumSupportHeadPlane.locator_delete_three_collinear_completions
#print axioms ProximityGap.MinimumSupportHeadPlane.first_sponsor_pair_surplus_of_polynomial_heads
