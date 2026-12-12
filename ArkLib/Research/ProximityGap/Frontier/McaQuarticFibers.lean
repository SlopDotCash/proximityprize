/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-! # Two relations identify both required fibers of a quartic ratio

The common thirteen sites are the short support, the three pair intersections
and the four private sites of the third vertex. On either the private sites
or the three remaining short-support sites, the two relations have proportional
weights. Testing them on polynomials vanishing away from two sites then gives
the collision used by the integer verifier.
-/
set_option autoImplicit false

namespace ProximityGap.McaQuarticFibers
open Finset Polynomial
open Lagrange (nodal)

variable {F : Type*} [Field F] [DecidableEq F]

/-- A moment relation on common sites and four additional sites. -/
def Relation (K P : Finset F) (w : F → F) : Prop :=
  ∀ f : F[X], f.natDegree ≤ 15 →
    (∑ z ∈ K, w z * f.eval z) + (∑ z ∈ P, w z * f.eval z) = 0

private theorem test_pair {K P : Finset F} {w : F → F} (hw : Relation K P w)
    (hk : K.card = 13) (hp : P.card = 4) {x y : F} (hx : x ∈ K) (hy : y ∈ K)
    (hne : x ≠ y) :
    let H := nodal ((K.erase x).erase y) id
    w x * (H.eval x * (nodal P id).eval x) + w y * (H.eval y * (nodal P id).eval y) = 0 := by
  let D := (K.erase x).erase y
  let f := nodal D id * nodal P id
  have hy' := mem_erase.mpr ⟨Ne.symm hne,hy⟩
  have hd : D.card = 11 := by
    rw [show D = (K.erase x).erase y from rfl,card_erase_of_mem hy',card_erase_of_mem hx,hk]
  have hf : f.natDegree ≤ 15 := by
    apply natDegree_mul_le.trans
    rw [Lagrange.natDegree_nodal,Lagrange.natDegree_nodal,hd,hp]
  have hz (Z : Finset F) (hZ : Z = D ∨ Z = P) : ∑ z ∈ Z, w z * f.eval z = 0 := by
    apply sum_eq_zero
    intro z h
    have he : (nodal Z id).eval z = 0 := Lagrange.eval_nodal_at_node (v := id) h
    rcases hZ with rfl | rfl <;> simp [f,he]
  have hr := hw f hf
  rw [hz P (.inr rfl),add_zero,← add_sum_erase _ _ hx,← add_sum_erase _ _ hy',
    hz D (.inl rfl),add_zero] at hr
  simpa only [f,D,eval_mul] using hr

/-- Wherever both relations have proportional nonzero weights, the quartic
ratio is constant, expressed without division. -/
theorem same_fiber {K P Q : Finset F} {u v : F → F} (hu : Relation K P u)
    (hv : Relation K Q v) (hk : K.card = 13) (hp : P.card = 4) (hq : Q.card = 4)
    {x y : F} (hx : x ∈ K) (hy : y ∈ K) (hux : u x ≠ 0) (hvy : v y ≠ 0)
    (hr : u x * v y = u y * v x) :
    (nodal P id).eval x * (nodal Q id).eval y = (nodal P id).eval y * (nodal Q id).eval x := by
  by_cases h : x = y
  · rw [h]
  let H := nodal ((K.erase x).erase y) id
  have he : H.eval x ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    exact fun _ hz => Ne.symm (mem_erase.mp (mem_erase.mp hz).2).1
  have a := test_pair hu hk hp hx hy h
  have b := test_pair hv hk hq hx hy h
  dsimp only at a b
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hux hvy) he)
  linear_combination v y * (nodal Q id).eval y * a - u y * (nodal P id).eval y * b -
    H.eval x * (nodal P id).eval y * (nodal Q id).eval x * hr

#print axioms same_fiber

end ProximityGap.McaQuarticFibers
