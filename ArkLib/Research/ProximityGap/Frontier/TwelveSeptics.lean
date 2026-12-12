/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicPrizeFailure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twelve degree-seven messages within six errors on the order-sixteen coset

The last six locators use a repeated root. They have eight distinct ordinary
zeros and satisfy both anchor constraints. Each of the first six has nine
ordinary zeros and satisfies the constraint at minus one.
-/

open Polynomial Finset Code
namespace ProximityGap.TwelveSeptics
variable {F : Type} [Field F]

private def rootsAt : Fin 12 → List (Fin 16) :=
  ![[1, 2, 3, 4, 7, 9, 11, 12, 15],
    [1, 2, 4, 5, 6, 9, 10, 13, 14],
    [1, 3, 4, 5, 6, 9, 11, 12, 13],
    [1, 4, 5, 7, 9, 12, 13, 14, 15],
    [2, 3, 6, 7, 10, 11, 12, 14, 15],
    [3, 4, 5, 7, 10, 11, 12, 13, 15],
    [1, 2, 3, 4, 5, 6, 7, 14, 6],
    [1, 2, 3, 4, 6, 9, 10, 11, 2],
    [1, 4, 6, 7, 10, 11, 13, 14, 14],
    [2, 4, 5, 7, 10, 13, 14, 15, 10],
    [2, 4, 6, 9, 11, 13, 14, 15, 6],
    [3, 4, 5, 6, 9, 10, 14, 15, 14]]

private def site (z : F) (i : Fin 16) : F := z ^ i.val

private noncomputable def loc (z : F) : List (Fin 16) → F[X]
  | [] => 1
  | i :: s => (X - C (site z i)) * loc z s

private theorem monic_loc (z : F) (s : List (Fin 16)) :
    (loc z s).IsMonicOfDegree s.length := by
  induction s with
  | nil => exact ⟨natDegree_one, monic_one⟩
  | cons i s ih =>
    rw [loc]
    refine ⟨?_, (monic_X_sub_C _).mul ih.2⟩
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ih.2.ne_zero, ih.1,
      natDegree_X_sub_C, List.length_cons, Nat.add_comm]

private theorem minus_one {z : F} (hz : IsPrimitiveRoot z 16) : z ^ 8 = -1 := by
  apply (sq_eq_one_iff.mp (by simpa only [← pow_mul] using hz.pow_eq_one)).resolve_left
  intro he
  have := hz.pow_inj (i := 8) (j := 0) (by decide) (by decide) (by simpa using he)
  omega

private theorem at_zero (z : F) (s : List (Fin 16)) :
    (loc z s).eval 0 = (-1) ^ s.length * z ^ (s.map Fin.val).sum := by
  induction s with
  | nil => simp [loc]
  | cons i s ih =>
    simp only [loc, eval_mul, eval_sub, eval_X, eval_C, ih, site, List.length_cons,
      List.map_cons, List.sum_cons, pow_add, pow_one]
    ring

private theorem common {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 12) :
    (loc z (rootsAt i)).eval 0 = -1 := by
  have size : ∀ i, (rootsAt i).length = 9 := by decide +kernel
  have total : ∀ i, 16 ∣ ((rootsAt i).map Fin.val).sum := by decide +kernel
  obtain ⟨a, ha⟩ := total i
  rw [at_zero, size, ha, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  ring

set_option maxHeartbeats 2400000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem negative {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 12) :
    (loc z (rootsAt i)).eval (-1) = -4 := by
  have h := minus_one hz
  fin_cases i <;> norm_num [rootsAt, loc, site] <;> grind (splits := 0)

set_option maxHeartbeats 1800000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem positive {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 12)
    (hi : 6 ≤ i.val) : (loc z (rootsAt i)).eval 1 = 4 * z ^ 4 := by
  have h := minus_one hz
  fin_cases i <;> try omega
  all_goals norm_num [rootsAt, loc, site]; grind (splits := 0)

private theorem zero_iff {z : F} (hz : IsPrimitiveRoot z 16) (s : List (Fin 16))
    (j : Fin 16) : (loc z s).eval (site z j) = 0 ↔ j ∈ s := by
  have inj : Function.Injective (site z) := fun a b h => Fin.ext (hz.pow_inj a.isLt b.isLt h)
  induction s with
  | nil => simp [loc]
  | cons i s ih => simp [loc, mul_eq_zero, sub_eq_zero, inj.eq_iff, ih]

private def label (z : F) (j : Fin 16) : F :=
  if j = 0 then 4 * z ^ 4 else if j = 8 then -4 else 0

private def covered (i : Fin 12) : Finset (Fin 16) :=
  insert 8 (if 6 ≤ i.val then insert 0 (rootsAt i).toFinset else (rootsAt i).toFinset)

private theorem hits_label {z : F} (hz : IsPrimitiveRoot z 16) {i : Fin 12} {j : Fin 16}
    (hj : j ∈ covered i) : (loc z (rootsAt i)).eval (site z j) = label z j := by
  by_cases h8 : j = 8
  · subst j
    simpa [site, label, minus_one hz] using negative hz i
  by_cases h0 : j = 0
  · subst j
    have hi : 6 ≤ i.val := (by decide +kernel :
      ∀ a, (0 : Fin 16) ∈ covered a → 6 ≤ a.val) i hj
    simpa [site, label] using positive hz i hi
  simp only [label, h8, h0, ↓reduceIte, zero_iff hz]
  unfold covered at hj
  split at hj <;> simpa [h0, h8] using hj

/-- Twelve different polynomials of degree below eight with ten simultaneous hits each. -/
theorem twelve [DecidableEq F] {z : F} (hz : IsPrimitiveRoot z 16) :
    ∃ (f : Fin 12 → F[X]) (y : Fin 16 → F),
      (∀ i, (f i).natDegree < 8) ∧
      Function.Injective (fun i j => (f i).eval (site z j)) ∧
      ∀ i, 10 ≤ Code.agree (fun j => (f i).eval (site z j)) y := by
  classical
  let R : F[X] := X ^ 9 + C (-1)
  let L (i : Fin 12) := loc z (rootsAt i)
  let f (i : Fin 12) := (R - L i).divX
  let val (j : Fin 16) (b : F) := (R.eval (site z j) - b) / site z j
  have nz (j : Fin 16) : site z j ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have he (i j) : (f i).eval (site z j) = val j ((L i).eval (site z j)) := by
    have hzero : (R - L i).coeff 0 = 0 := by
      simp [coeff_zero_eq_eval_zero, R, L, common hz]
    have h := congrArg (eval (site z j)) (divX_mul_X_add (R - L i))
    rw [hzero, C_0, add_zero, eval_mul, eval_X, eval_sub] at h
    exact (eq_div_iff (nz j)).mpr h
  refine ⟨f, fun j => val j (label z j), ?_, ?_, ?_⟩
  · intro i
    have hR : R.IsMonicOfDegree 9 :=
      ⟨natDegree_X_pow_add_C, monic_X_pow_add_C (-1) (by decide)⟩
    have hL : (L i).IsMonicOfDegree 9 := by
      have ht := monic_loc z (rootsAt i)
      rw [(by decide +kernel : ∀ a, (rootsAt a).length = 9) i] at ht
      exact ht
    have hd := IsMonicOfDegree.natDegree_sub_lt (by decide : 9 ≠ 0) hR hL
    simp only [f, natDegree_divX_eq_natDegree_tsub_one]
    omega
  · intro a b hab
    have sep : ∀ i j : Fin 12, i ≠ j →
        ∃ x : Fin 16, (x ∈ rootsAt i) ≠ (x ∈ rootsAt j) := by decide +kernel
    by_contra h
    obtain ⟨j, hj⟩ := sep a b h
    have eq := congrFun hab j
    simp only [he, val, div_left_inj' (nz j), sub_right_inj] at eq
    apply hj
    exact propext ((zero_iff hz _ _).symm.trans
      ((congrArg (· = 0) eq).to_iff.trans (zero_iff hz _ _)))
  · intro i
    rw [← (by decide +kernel : ∀ a, (covered a).card = 10) i]
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (he i j).trans (congrArg (val j) (hits_label hz hj))⟩

#print axioms twelve

end ProximityGap.TwelveSeptics
