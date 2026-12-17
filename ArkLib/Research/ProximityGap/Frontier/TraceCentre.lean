/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Recovering the centre from the two highest ordinate coefficients

A degree-nine coefficient specializing to a ninth power at a marked site
determines the received value there. A message distinct from the trace
can meet only a bounded number of such sites. This yields a penalty in
the contact inequality for the grade-57 case of the half-rate list bound.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.TraceCentre

variable {K : Type*} [Field K]

/-- The numerator of the discrepancy from the negative normalized trace. -/
noncomputable def discrepancy (P : K[X][X]) (f : K[X]) : K[X] :=
  C (9 : K) * (P.coeff 9 * f) + P.coeff 8

/-- Recover the root by comparing the highest two coefficients. -/
theorem eval_discrepancy {P : K[X][X]} {f : K[X]} {a y c : K}
    (hs : P.map (evalRingHom a) = C c * (X - C y)^9) (hf : f.eval a = y) :
    (discrepancy P f).eval a = 0 := by
  have hd : ((X - C y)^9).natDegree = 9 := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h9 := ((monic_X_sub_C y).pow 9).coeff_natDegree
  rw [hd] at h9
  have h8 := (monic_X_sub_C y).nextCoeff_pow 9
  rw [nextCoeff, hd, ite_eq_right (by decide : (9 : ℕ) ≠ 0), nextCoeff_X_sub_C,
    nsmul_eq_mul] at h8
  have top (j : ℕ) :
      (P.coeff j).eval a = c * ((X - C y)^9).coeff j := by
    have e := congrArg (fun R : K[X] => R.coeff j) hs
    simpa only [coeff_map, coe_evalRingHom, coeff_C_mul] using e
  change ((X - C y)^9).coeff 8 = _ at h8
  rw [discrepancy, eval_add, eval_mul, eval_mul, eval_C, hf, top, top, h8, h9]
  push_cast
  ring

/-- There is at most one polynomial to discard for the trace test. -/
theorem unique_trace {P : K[X][X]} {f g : K[X]} (hc : (9 : K) ≠ 0)
    (hP : P.coeff 9 ≠ 0) (hf : discrepancy P f = 0) (hg : discrepancy P g = 0) :
    f = g := by
  have eq := add_right_cancel (show C (9 : K) * (P.coeff 9 * f) + P.coeff 8 =
      C (9 : K) * (P.coeff 9 * g) + P.coeff 8 from hf.trans hg.symm)
  exact mul_left_cancel₀ hP (mul_left_cancel₀ (by simpa using hc : C (9 : K) ≠ 0) eq)

/-- A non-trace message with many marks forces either many missing sites or
a large degree excess of the primitive polynomial. -/
theorem marks_le [DecidableEq K] {S I B : Finset K} {D F : ℕ}
    {P : K[X][X]} {f : K[X]} {y : K → K}
    (hI : I ⊆ S) (hf : f.natDegree ≤ D) (h9 : (P.coeff 9).natDegree ≤ F)
    (h8 : (P.coeff 8).natDegree ≤ D + F) (hne : discrepancy P f ≠ 0)
    (hhit : ∀ a ∈ I, f.eval a = y a)
    (hs : ∀ a ∈ S, a ∉ B → ∃ c : K, P.map (evalRingHom a) = C c * (X - C (y a))^9) :
    I.card ≤ D + F + B.card := by
  have hd : (discrepancy P f).natDegree ≤ D + F := by
    refine natDegree_add_le _ _ |>.trans (max_le ?_ h8)
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le.trans ((Nat.add_le_add h9 hf).trans_eq (Nat.add_comm F D))
  have hc : (I \ B).card ≤ D + F := by
    by_contra! h
    apply hne
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (I \ B) _ (lt_of_le_of_lt hd h)
    intro a ha
    obtain ⟨hi, hb⟩ := mem_sdiff.mp ha
    obtain ⟨c, he⟩ := hs a (hI hi) hb
    exact eval_discrepancy he (hhit a hi)
  have hu : I ⊆ I \ B ∪ B := by
    intro a ha
    by_cases hb : a ∈ B
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hb⟩)
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_right hc _))

#print axioms eval_discrepancy
#print axioms unique_trace
#print axioms marks_le

end ProximityGap.TraceCentre
