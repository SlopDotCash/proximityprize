/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger, Vlad George Iftode

Adapted from Verified-zkEVM/ArkLib PR #1723 (c102eaff3e1467db85611575802b84245082e6ec).
-/

import Lean.Util.CollectAxioms
import ArkLib.ToMathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Local-ring specialization of the Jacobson uniqueness lemma -/

-- With `I` the maximal ideal of a local ring, uniqueness recovers Mathlib's
-- `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`.
example {R : Type*} [CommRing R] [IsLocalRing R] {f : Polynomial R} {a b : R}
    (ha : f.eval a = 0) (hb : f.eval b = 0) (h : ¬ IsUnit (a - b))
    (h' : IsUnit (f.derivative.eval a)) : a = b := by
  refine Polynomial.eq_of_isRoot_of_sub_mem (I := IsLocalRing.maximalIdeal R)
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge (a₀ := a) ?_ ha (by simp) hb ?_
  · exact h'.map (Ideal.Quotient.mk _)
  · have hab : a - b ∈ IsLocalRing.maximalIdeal R := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h
    simpa using (Ideal.neg_mem_iff _).2 hab

/-! Check the kernel dependencies of the exported statements. -/
run_cmd do
  for decl in [``Polynomial.eq_of_isRoot_of_sub_mem] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
