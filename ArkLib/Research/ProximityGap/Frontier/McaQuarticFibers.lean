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
the collision used by the integer verifier. The same test works at length
sixteen, with four common sites and five others, or six common sites and
three others.
-/
set_option autoImplicit false

namespace ProximityGap.McaQuarticFibers
open Finset Polynomial
open Lagrange (nodal)

variable {F : Type*} [Field F]

/-- A moment relation up through degree d on two sets of sites. -/
def MomentRelation (d : ℕ) (K P : Finset F) (w : F → F) : Prop :=
  ∀ f : F[X], f.natDegree ≤ d →
    (∑ z ∈ K, w z * f.eval z) + (∑ z ∈ P, w z * f.eval z) = 0

private theorem test_pair [DecidableEq F] {K P : Finset F} {w : F → F} {d : ℕ}
    (hw : MomentRelation d K P w) (hp : K.card + P.card ≤ d + 2)
    {x y : F} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    let H := nodal ((K.erase x).erase y) id
    w x * (H.eval x * (nodal P id).eval x) + w y * (H.eval y * (nodal P id).eval y) = 0 := by
  let D := (K.erase x).erase y
  let f := nodal D id * nodal P id
  have hy' := mem_erase.mpr ⟨Ne.symm hne,hy⟩
  have hf : f.natDegree ≤ d := by
    apply natDegree_mul_le.trans
    rw [Lagrange.natDegree_nodal, Lagrange.natDegree_nodal,
      show D = (K.erase x).erase y from rfl, card_erase_of_mem hy', card_erase_of_mem hx]
    have hxy : 2 ≤ K.card := by
      have h := card_pos.mpr (show (K.erase x).Nonempty from ⟨y, hy'⟩)
      rw [card_erase_of_mem hx] at h
      omega
    omega
  have hz (Z : Finset F) (hZ : Z = D ∨ Z = P) : ∑ z ∈ Z, w z * f.eval z = 0 := by
    apply sum_eq_zero
    intro z h
    have he : (nodal Z id).eval z = 0 := Lagrange.eval_nodal_at_node (v := id) h
    rcases hZ with rfl | rfl <;> simp [f,he]
  have hr := hw f hf
  rw [hz P (.inr rfl),add_zero,← add_sum_erase _ _ hx,← add_sum_erase _ _ hy',
    hz D (.inl rfl),add_zero] at hr
  simpa only [f,D,eval_mul] using hr

/-- Proportional nonzero weights on two common sites force the same ratio
of the two vanishing polynomials there. -/
theorem same_fiber_of_card {K P Q : Finset F} {u v : F → F} {d : ℕ}
    (hu : MomentRelation d K P u) (hv : MomentRelation d K Q v)
    (hp : K.card + P.card ≤ d + 2) (hq : K.card + Q.card ≤ d + 2)
    {x y : F} (hx : x ∈ K) (hy : y ∈ K) (hux : u x ≠ 0) (hvy : v y ≠ 0)
    (hr : u x * v y = u y * v x) :
    (nodal P id).eval x * (nodal Q id).eval y = (nodal P id).eval y * (nodal Q id).eval x := by
  classical
  by_cases h : x = y
  · rw [h]
  let H := nodal ((K.erase x).erase y) id
  have he : H.eval x ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    exact fun _ hz => Ne.symm (mem_erase.mp (mem_erase.mp hz).2).1
  have a := test_pair hu hp hx hy h
  have b := test_pair hv hq hx hy h
  dsimp only at a b
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hux hvy) he)
  linear_combination v y * (nodal Q id).eval y * a - u y * (nodal P id).eval y * b -
    H.eval x * (nodal P id).eval y * (nodal Q id).eval x * hr

/-- The sixteen moments used at length 32. -/
abbrev Relation (K P : Finset F) (w : F → F) : Prop := MomentRelation 15 K P w

/-- Wherever both relations have proportional nonzero weights, the quartic
ratio is constant, expressed without division. -/
theorem same_fiber {K P Q : Finset F} {u v : F → F} (hu : Relation K P u)
    (hv : Relation K Q v) (hk : K.card = 13) (hp : P.card = 4) (hq : Q.card = 4)
    {x y : F} (hx : x ∈ K) (hy : y ∈ K) (hux : u x ≠ 0) (hvy : v y ≠ 0)
    (hr : u x * v y = u y * v x) :
    (nodal P id).eval x * (nodal Q id).eval y = (nodal P id).eval y * (nodal Q id).eval x :=
  same_fiber_of_card hu hv (by omega) (by omega) hx hy hux hvy hr

#print axioms same_fiber_of_card
#print axioms same_fiber

end ProximityGap.McaQuarticFibers
