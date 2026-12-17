/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0

Acceptance cases for the corrected formulation of Verified-zkEVM/ArkLib #1837.
-/

import ArkLib.Extensions.Data.Polynomial.MultisetCollision
import Mathlib.Algebra.Field.ZMod

open Polynomial Polynomial.MultisetProd

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- Distinct polynomial multisets alone cannot give a cardinality bound.
example :
    let s : Multiset (ZMod 3)[X] := {1}
    let t : Multiset (ZMod 3)[X] := {1, 1}
    s ≠ t ∧ max s.card t.card <
      (Finset.univ.filter fun x ↦ (s.map (eval x)).prod = (t.map (eval x)).prod).card := by
  dsimp
  constructor
  · intro heq
    have h := congrArg Multiset.card heq
    simp at h
  · simp [ZMod.card]

-- Arbitrary degrees require a sum of degrees and different products.
example (s t : Multiset (ZMod 3)[X]) (h : s.prod ≠ t.prod) :
    (Finset.univ.filter fun x ↦ (s.map (eval x)).prod = (t.map (eval x)).prod).card ≤
      max (s.map natDegree).sum (t.map natDegree).sum :=
  card_eval_prod_eq_le _ s t h

-- A finite sample is enough, even when the coefficient domain is infinite.
example (S : Finset ℤ) (s t : Multiset ℤ) (h : s ≠ t) :
    (S.filter fun x ↦ (multisetProdPoly s).eval x = (multisetProdPoly t).eval x).card ≤
      max s.card t.card :=
  card_eval_eq_le S s t h

-- The strict bound works with repeated roots in positive characteristic.
example (a b : ZMod 3) (h : a ≠ b) :
    (Finset.univ.filter fun x ↦ (multisetProdPoly {a, a}).eval x =
      (multisetProdPoly {b, b}).eval x).card < 2 := by
  have hne : ({a, a} : Multiset (ZMod 3)) ≠ {b, b} := by
    intro heq
    have hmem : a ∈ ({b, b} : Multiset (ZMod 3)) := heq ▸ (by simp : a ∈ ({a, a} : Multiset _))
    simp [h] at hmem
  simpa using card_eval_eq_lt_of_card_eq Finset.univ _ _ hne (by simp)

#print axioms Polynomial.MultisetProd.card_eval_prod_eq_le
#print axioms Polynomial.MultisetProd.card_eval_eq_le
#print axioms Polynomial.MultisetProd.card_eval_eq_lt_of_card_eq
