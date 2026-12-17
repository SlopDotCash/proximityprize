/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0

Corrected formulation and new proofs motivated by Merlin Conrad's
Verified-zkEVM/ArkLib #1837, feaab460c014d040f3297adf14b6adb6409577d9.
The product polynomial is the existing Apache-2.0 implementation from #1829.
-/
module

public import ArkLib.Extensions.Data.Polynomial.MultisetProd
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Collisions of univariate multiset fingerprints

For arbitrary polynomial factors one must distinguish their products and
charge the sum of the degrees. For factors `X - C a`, distinct multisets
of roots suffice, and equal cardinalities save one degree by monicity.
All bounds hold on arbitrary finite samples in an integral domain.
-/

@[expose] public section

namespace Polynomial.MultisetProd

variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

/-- Count collisions of polynomial products, allowing repeated factors of any degree. -/
theorem card_eval_prod_eq_le (S : Finset R) (s t : Multiset R[X]) (hne : s.prod ≠ t.prod) :
    (S.filter fun x ↦ (s.map (eval x)).prod = (t.map (eval x)).prod).card ≤
      max (s.map natDegree).sum (t.map natDegree).sum := by
  apply le_trans _ (max_le_max (natDegree_multiset_prod_le s) (natDegree_multiset_prod_le t))
  apply le_of_not_gt
  intro h
  apply hne
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ _ ?_ h
  intro x hx
  rw [eval_multiset_prod, eval_multiset_prod]
  exact (Finset.mem_filter.mp hx).2

omit [DecidableEq R] in
/-- The fingerprint is monic of degree the multiset cardinality, including repetitions. -/
theorem isMonicOfDegree_multisetProdPoly (s : Multiset R) :
    IsMonicOfDegree (multisetProdPoly s) s.card := by
  refine ⟨natDegree_multiset_prod_X_sub_C_eq_card s, ?_⟩
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [multisetProdPoly_cons]
    exact (monic_X_sub_C a).mul ih

/-- Different multisets have at most the larger cardinality many collisions. -/
theorem card_eval_eq_le (S : Finset R) (s t : Multiset R) (hne : s ≠ t) :
    (S.filter fun x ↦ (multisetProdPoly s).eval x = (multisetProdPoly t).eval x).card ≤
      max s.card t.card := by
  apply le_of_not_gt
  intro h
  apply hne
  apply multisetProdPoly_injective
  rw [← (isMonicOfDegree_multisetProdPoly s).natDegree_eq,
    ← (isMonicOfDegree_multisetProdPoly t).natDegree_eq] at h
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ _ ?_ h
  exact fun _ hx ↦ (Finset.mem_filter.mp hx).2

/-- For equal sizes the leading terms cancel, giving a strict bound. -/
theorem card_eval_eq_lt_of_card_eq (S : Finset R) (s t : Multiset R)
    (hne : s ≠ t) (hcard : s.card = t.card) :
    (S.filter fun x ↦ (multisetProdPoly s).eval x = (multisetProdPoly t).eval x).card <
      s.card := by
  have hpos : s.card ≠ 0 := by
    intro h
    exact hne ((Multiset.card_eq_zero.mp h).trans
      (Multiset.card_eq_zero.mp (hcard.symm.trans h)).symm)
  have ht : IsMonicOfDegree (multisetProdPoly t) s.card :=
    hcard.symm ▸ isMonicOfDegree_multisetProdPoly t
  have hdeg := IsMonicOfDegree.natDegree_sub_lt hpos (isMonicOfDegree_multisetProdPoly s) ht
  apply lt_of_not_ge
  intro h
  apply hne
  apply multisetProdPoly_injective
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ ?_ (hdeg.trans_le h)
  intro x hx
  rw [eval_sub, sub_eq_zero]
  exact (Finset.mem_filter.mp hx).2

end Polynomial.MultisetProd
