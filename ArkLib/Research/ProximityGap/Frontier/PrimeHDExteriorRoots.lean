/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Generalizes the exterior root count in RKursatV's NativeSimpleCount6419.lean
and the inherited ExteriorRootCount6407.lean, both in
ProximityPrize/SubmissionBinaryLower at
proximity-prize/proximity-prize@c41bb69302791ec79e2989b4557a6128940acb2b.
-/

import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Separable

/-!
# Counting simple roots away from forbidden sites

For a split separable factor d, every root is simple until it coincides
with a root of the other factor g. If the derivative of g vanishes in
characteristic p, every such collision uses at least p degrees of g.
The forbidden set only costs the sites that are roots of d.
-/

namespace ArkLib.ProximityGap.Frontier.ExteriorRoots

open Polynomial Finset
open scoped Classical Polynomial

variable {K : Type*} [Field K]

/-- A polynomial with zero derivative spends at least p degrees per root. -/
theorem flat_roots_card (p : ℕ) [Fact p.Prime] [CharP K p]
    {g : K[X]} (hg : g ≠ 0) (hflat : g.derivative = 0) :
    g.roots.toFinset.card ≤ g.natDegree / p := by
  have hp := (Fact.out : p.Prime).pos
  have hfact : ((p-1).factorial : K) ≠ 0 := by
    intro h
    have := (Fact.out : p.Prime).dvd_factorial.mp ((CharP.cast_eq_zero_iff K p _).mp h)
    omega
  have hx (x : K) (h : x ∈ g.roots.toFinset) : p ≤ g.rootMultiplicity x := by
    have hzero : ∀ m ≤ p-1, (derivative^[m] g).IsRoot x := by
      intro m _
      cases m with
      | zero => exact (mem_roots hg).mp (Multiset.mem_toFinset.mp h)
      | succ m =>
        rw [Function.iterate_succ_apply, hflat,
          Function.iterate_fixed (f := derivative) derivative_zero m]
        simp
    have := lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
      hg hzero (mem_nonZeroDivisors_of_ne_zero hfact)
    omega
  apply (Nat.le_div_iff_mul_le hp).mpr
  simpa using (Finset.sum_le_sum hx).trans (sum_rootMultiplicity_le_natDegree _)

/-- A finite set of simple roots of g*d outside any given set of sites.
The bound applies to arbitrary fields of positive prime characteristic. -/
theorem simple_roots_outside (p : ℕ) [Fact p.Prime] [CharP K p]
    {g d : K[X]} (hg : g ≠ 0) (hd : d ≠ 0)
    (hflat : g.derivative = 0) (hsep : d.Separable) (hsplit : d.Splits)
    (bad : Finset K) :
    ∃ S : Finset K,
      d.natDegree - g.natDegree / p - (d.roots.toFinset ∩ bad).card ≤ S.card ∧
      ∀ x ∈ S, x ∉ bad ∧ (g*d).eval x = 0 ∧ (g*d).derivative.eval x ≠ 0 ∧
        (g*d).rootMultiplicity x = 1 := by
  let T := d.roots.toFinset \ bad
  let S := T \ g.roots.toFinset
  have hcard : d.roots.toFinset.card = d.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
    exact hsplit.natDegree_eq_card_roots.symm
  have hT : T.card + (d.roots.toFinset ∩ bad).card = d.natDegree :=
    (Finset.card_sdiff_add_card_inter _ _).trans hcard
  have hS : T.card ≤ S.card + g.roots.toFinset.card :=
    Finset.card_le_card_sdiff_add_card
  refine ⟨S, ?_, ?_⟩
  · have := flat_roots_card p hg hflat
    omega
  intro x hx
  obtain ⟨hxT,hgx⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hdx,hbad⟩ := Finset.mem_sdiff.mp hxT
  have dx : d.eval x = 0 := (mem_roots hd).mp (Multiset.mem_toFinset.mp hdx)
  have gx : g.eval x ≠ 0 := fun h => hgx (Multiset.mem_toFinset.mpr ((mem_roots hg).mpr h))
  have hder : d.derivative.eval x ≠ 0 := by
    intro hz
    obtain ⟨a,b,hab⟩ := hsep
    have he := congrArg (fun u : K[X] => u.eval x) hab
    change (a*d + b*d.derivative).eval x = (1 : K[X]).eval x at he
    simp [dx, hz] at he
  have hroot : (g*d).eval x = 0 := by rw [eval_mul, dx, mul_zero]
  have hsimple : (g*d).derivative.eval x ≠ 0 := by
    rw [derivative_mul, hflat, zero_mul, zero_add, eval_mul]
    exact mul_ne_zero gx hder
  refine ⟨hbad, hroot, hsimple, ?_⟩
  have hne : (g*d).derivative ≠ 0 := fun h => hsimple (by rw [h, eval_zero])
  have hsub := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (g*d) x hne
  rw [rootMultiplicity_eq_zero hsimple] at hsub
  have hpos := (rootMultiplicity_pos (mul_ne_zero hg hd)).mpr hroot
  omega

end ArkLib.ProximityGap.Frontier.ExteriorRoots
