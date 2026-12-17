/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Divisibility.Basic

/-! # Finding a section outside the remaining ideal

When all differences contain one more copy of f, divide them relative
to one origin. Keep a large fibre of the high coefficient map. The
comparisons only use differences, so the origin can change at every
stage. No division map needs to be defined on the ambient space. -/

set_option autoImplicit false

namespace ProximityGap.McaDivisionDescent
open Finset

variable {R F : Type*} [CommRing R] [Fintype F] [Nonempty F]

omit [CommRing R] in
/-- At least one fibre loses at most a factor of the size of the code space. -/
theorem large_fibre {k : ℕ} (T : Finset R) (image : R → Fin k → F) :
    ∃ U ⊆ T, T.card ≤ Fintype.card F ^ k * U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, image x = image y := by
  classical
  have maps : ∀ x ∈ T, image x ∈ (univ : Finset (Fin k → F)) :=
    fun _ _ => mem_univ _
  obtain ⟨b, _, hb⟩ := exists_max_image univ
    (fun v => (T.filter fun x => image x = v).card) univ_nonempty
  let U := T.filter fun x => image x = b
  have hc : T.card ≤ Fintype.card F ^ k * U.card := by
    calc
      _ = ∑ v, (T.filter fun x => image x = v).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _v : Fin k → F, U.card := sum_le_sum hb
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        rfl
  refine ⟨U, filter_subset _ _, hc, ?_⟩
  intro x hx y hy
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

/-- The size assumption accounts for every successive collection of
discarded coefficients. The predicate keep expresses the weight cutoff.
Once the available powers are exhausted, no two points can coincide
modulo the next power. -/
theorem descend (S : Finset R) (f : R) (last : ℕ)
    (keep : ℕ → R → Prop) (cost : ℕ → ℕ)
    (code : (i : ℕ) → R → Fin (cost i) → F)
    (start : ∀ x ∈ S, ∀ y ∈ S, keep 0 (x - y))
    (stop : ∀ x ∈ S, ∀ y ∈ S, f ^ (last + 1) ∣ x - y → x = y)
    (step : ∀ i < last, ∀ x ∈ S, ∀ y ∈ S, ∀ a b : R,
      x - y = f ^ (i + 1) * (a - b) → keep i (x - y) →
      code i a = code i b → keep (i + 1) (x - y))
    (many : Fintype.card F ^ (∑ i ∈ range last, cost i) < S.card) :
    ∃ i ≤ last, ∃ x ∈ S, ∃ y ∈ S, ∃ g : R,
      x - y = f ^ i * g ∧ ¬ f ∣ g ∧ keep i (x - y) := by
  classical
  by_contra h
  have next : ∀ i ≤ last, ∀ x ∈ S, ∀ y ∈ S,
      f ^ i ∣ x - y → keep i (x - y) → f ^ (i + 1) ∣ x - y := by
    intro i hi x hx y hy hd hk
    obtain ⟨g, hg⟩ := hd
    have hdg : f ∣ g := by
      by_contra hn
      exact h ⟨i, hi, x, hx, y, hy, g, hg, hn, hk⟩
    rw [hg, pow_succ]
    exact mul_dvd_mul_left _ hdg
  have fibres : ∀ i ≤ last, ∃ T ⊆ S,
      Fintype.card F ^ (∑ j ∈ range i, cost j) * T.card ≥ S.card ∧
      ∀ x ∈ T, ∀ y ∈ T, f ^ i ∣ x - y ∧ keep i (x - y) := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨S, Subset.rfl, by simp,
        fun x hx y hy => ⟨by rw [pow_zero]; exact one_dvd _, start x hx y hy⟩⟩
    | succ i ih =>
      obtain ⟨T, hT, hsize, good⟩ := ih (by omega)
      have pos : 0 < T.card := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hsize
        omega
      obtain ⟨z, hz⟩ := card_pos.mp pos
      have div : ∀ x ∈ T, f ^ (i + 1) ∣ x - z := by
        intro x hx
        exact next i (by omega) x (hT hx) z (hT hz) (good x hx z hz).1 (good x hx z hz).2
      choose! a ha using div
      let image := fun x => code i (a x)
      obtain ⟨U, hU, hc, const⟩ := large_fibre T image
      refine ⟨U, hU.trans hT, ?_, ?_⟩
      · rw [sum_range_succ, pow_add, mul_assoc]
        exact hsize.trans (Nat.mul_le_mul_left _ hc)
      · intro x hx y hy
        have hxt := hU hx
        have hyt := hU hy
        have eq : x - y = f ^ (i + 1) * (a x - a y) := by
          rw [mul_sub, ← ha x hxt, ← ha y hyt, sub_sub_sub_cancel_right]
        exact ⟨⟨_, eq⟩, step i hi x (hT hxt) y (hT hyt) (a x) (a y) eq
          (good x hxt y hyt).2 (const x hx y hy)⟩
  obtain ⟨T, hT, hsize, good⟩ := fibres last le_rfl
  have two : 1 < T.card := by
    by_contra! h1
    have he := Nat.mul_le_mul_left (Fintype.card F ^ (∑ i ∈ range last, cost i)) h1
    rw [mul_one] at he
    exact many.not_ge (hsize.trans he)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp two
  exact ne (stop x (hT hx) y (hT hy)
    (next last le_rfl x (hT hx) y (hT hy) (good x hx y hy).1 (good x hx y hy).2))

end ProximityGap.McaDivisionDescent
