/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicPrizeFailure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A radius-six ball containing thirteen septics on sixteen cyclic sites

After subtracting one list member, the centre is supported at five sites.
The other twelve polynomials each factor into a vanisher away from those
sites and a constant or quadratic. Distinctness uses their combined zeros.
-/

open Polynomial Finset Code
namespace ProximityGap.ThirteenSeptics
variable {F : Type} [Field F]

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

private def rootsAt : Fin 13 → List (Fin 16) :=
  ![[0, 1, 4, 5, 6, 7, 8, 12, 13, 14, 15],
    [6, 7, 8, 12, 13, 14, 15],
    [0, 1, 4, 12, 13, 14, 15],
    [0, 4, 6, 7, 13, 14, 15],
    [1, 4, 6, 7, 12, 14, 15],
    [0, 4, 6, 8, 12, 14, 15],
    [0, 1, 6, 7, 8, 14, 15],
    [1, 4, 6, 8, 12, 13, 15],
    [4, 6, 12, 13, 14],
    [0, 1, 4, 6, 8, 12, 14],
    [0, 5, 6, 8, 14],
    [0, 1, 4, 5, 8, 12, 13],
    [0, 4, 7, 8, 12]]

private def marks : Fin 13 → List (Fin 16) :=
  ![[],
    [9, 10, 11],
    [2, 3, 11],
    [2, 9, 11],
    [2, 10, 11],
    [3, 9, 11],
    [2, 3, 10],
    [3, 10, 11],
    [2, 3, 9, 10, 11],
    [2, 9, 10],
    [2, 3, 9, 10, 11],
    [2, 10, 11],
    [2, 3, 9, 10, 11]]

private def center (z : F) : Fin 16 → F :=
  ![0, 0, 4 * (1 - z) * (1 - z ^ 6), 4 * (1 - z ^ 6),
    0, 0, 0, 0, 0, -4 * (z ^ 2 + z ^ 4 + z ^ 6),
    4 * (1 + z) * (1 - z ^ 6), 4 * z ^ 2 * (1 + z ^ 2), 0, 0, 0, 0]

private noncomputable def quad (a b c : F) : F[X] := C a + C b * X + C c * X ^ 2

private noncomputable def fixed (a : F) : F[X] := C a

private theorem fixed_degree (a : F) : (fixed a).natDegree = 0 := natDegree_C a

private noncomputable def tailPoly (z : F) : Fin 13 → F[X] :=
  ![0,
    fixed (-1 - z - z ^ 2 - 2 * z ^ 3 - z ^ 4 - z ^ 5 - z ^ 6),
    fixed (1 + z ^ 2 + z ^ 4 + z ^ 6),
    fixed (1 - z + z ^ 2 - 2 * z ^ 3 + z ^ 4 - z ^ 5 + z ^ 6),
    fixed (-z - z ^ 5),
    fixed (-2 * z ^ 3),
    fixed (-z + z ^ 5),
    fixed (-1 - z ^ 2 - z ^ 4 - z ^ 6),
    quad (z ^ 3 + 2 * z ^ 5 + z ^ 7) (-2) (-z - 2 * z ^ 3 - z ^ 5),
    fixed (-z - z ^ 3),
    quad (-z ^ 3 + 2 * z ^ 5 + z ^ 7) (2) (-z - 2 * z ^ 3 + z ^ 5),
    fixed (-2 * z ^ 3),
    quad (-2 * z + 2 * z ^ 7) (2 + 2 * z ^ 2) (-2 * z - 2 * z ^ 3)]

private noncomputable def msg (z : F) (i : Fin 13) : F[X] :=
  loc z (rootsAt i) * tailPoly z i

private theorem quad_le (a b c : F) : (quad a b c).natDegree ≤ 2 := by
  apply (natDegree_add_le ..).trans
  rw [max_le_iff]
  refine ⟨(natDegree_add_le ..).trans ?_, (natDegree_C_mul_le ..).trans ?_⟩
  · rw [max_le_iff]
    exact ⟨by simp, (natDegree_C_mul_le ..).trans (by simp)⟩
  · simp

private theorem degree (z : F) (i : Fin 13) : (msg z i).natDegree < 8 := by
  by_cases hi : i = 0
  · subst i
    simp [msg, tailPoly]
  apply (natDegree_mul_le ..).trans_lt
  rw [(monic_loc z (rootsAt i)).1]
  have small (a b c : F) : 5 + (quad a b c).natDegree < 8 :=
    (Nat.add_le_add_left (quad_le a b c) 5).trans_lt (by decide)
  fin_cases i
  · contradiction
  all_goals norm_num [rootsAt, tailPoly, fixed_degree]
  all_goals exact small _ _ _

set_option maxHeartbeats 2000000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem anchor2 {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13)
    (hi : (2 : Fin 16) ∈ marks i) :
    (msg z i).eval (site z 2) = center z 2 := by
  have h := minus_one hz
  have choices : i ∈ ([2, 3, 4, 6, 8, 9, 10, 11, 12] : List (Fin 13)) :=
    (by decide +kernel : ∀ k, (2 : Fin 16) ∈ marks k →
      k ∈ ([2, 3, 4, 6, 8, 9, 10, 11, 12] : List (Fin 13))) i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [msg, rootsAt, loc, tailPoly, fixed, quad, center, site]; grind (splits := 0)

set_option maxHeartbeats 2000000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem anchor3 {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13)
    (hi : (3 : Fin 16) ∈ marks i) :
    (msg z i).eval (site z 3) = center z 3 := by
  have h := minus_one hz
  have choices : i ∈ ([2, 5, 6, 7, 8, 10, 12] : List (Fin 13)) :=
    (by decide +kernel : ∀ k, (3 : Fin 16) ∈ marks k →
      k ∈ ([2, 5, 6, 7, 8, 10, 12] : List (Fin 13))) i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [msg, rootsAt, loc, tailPoly, fixed, quad, center, site]; grind (splits := 0)

set_option maxHeartbeats 2000000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem anchor9 {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13)
    (hi : (9 : Fin 16) ∈ marks i) :
    (msg z i).eval (site z 9) = center z 9 := by
  have h := minus_one hz
  have choices : i ∈ ([1, 3, 5, 8, 9, 10, 12] : List (Fin 13)) :=
    (by decide +kernel : ∀ k, (9 : Fin 16) ∈ marks k →
      k ∈ ([1, 3, 5, 8, 9, 10, 12] : List (Fin 13))) i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [msg, rootsAt, loc, tailPoly, fixed, quad, center, site]; grind (splits := 0)

set_option maxHeartbeats 2000000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem anchor10 {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13)
    (hi : (10 : Fin 16) ∈ marks i) :
    (msg z i).eval (site z 10) = center z 10 := by
  have h := minus_one hz
  have choices : i ∈ ([1, 4, 6, 7, 8, 9, 10, 11, 12] : List (Fin 13)) :=
    (by decide +kernel : ∀ k, (10 : Fin 16) ∈ marks k →
      k ∈ ([1, 4, 6, 7, 8, 9, 10, 11, 12] : List (Fin 13))) i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [msg, rootsAt, loc, tailPoly, fixed, quad, center, site]; grind (splits := 0)

set_option maxHeartbeats 2000000 in
-- Each case expands a factored polynomial and reduces it using the order-sixteen relation.
private theorem anchor11 {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13)
    (hi : (11 : Fin 16) ∈ marks i) :
    (msg z i).eval (site z 11) = center z 11 := by
  have h := minus_one hz
  have choices : i ∈ ([1, 2, 3, 4, 5, 7, 8, 10, 11, 12] : List (Fin 13)) :=
    (by decide +kernel : ∀ k, (11 : Fin 16) ∈ marks k →
      k ∈ ([1, 2, 3, 4, 5, 7, 8, 10, 11, 12] : List (Fin 13))) i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [msg, rootsAt, loc, tailPoly, fixed, quad, center, site]; grind (splits := 0)

private theorem at_mark {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13)
    (j : Fin 16) (h : j ∈ marks i) : (msg z i).eval (site z j) = center z j := by
  have cases : j = 2 ∨ j = 3 ∨ j = 9 ∨ j = 10 ∨ j = 11 :=
    (by decide +kernel : ∀ a b, b ∈ marks a → b = 2 ∨ b = 3 ∨ b = 9 ∨ b = 10 ∨ b = 11) i j h
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact anchor2 hz i h
  · exact anchor3 hz i h
  · exact anchor9 hz i h
  · exact anchor10 hz i h
  · exact anchor11 hz i h

private theorem at_root (z : F) (i : Fin 13) (j : Fin 16)
    (hj : j ∈ rootsAt i) : (msg z i).eval (site z j) = 0 := by
  have aux (s : List (Fin 16)) (hs : j ∈ s) : (loc z s).eval (site z j) = 0 := by
    induction s with
    | nil => simp at hs
    | cons k s ih =>
      rcases List.mem_cons.mp hs with h | h
      · simp [loc, h]
      · simp [loc, ih h]
  simp [msg, aux _ hj]

private theorem nonzero {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 13) (hi : i ≠ 0) :
    msg z i ≠ 0 := by
  have h8 := minus_one hz
  have nz : z ≠ 0 := hz.ne_zero (by decide)
  have h1 (j : ℕ) (hj : j < 16) (hj' : j ≠ 0) : z ^ j ≠ 1 := by
    intro h
    exact hj' (hz.pow_inj hj (j := 0) (by decide) (by simpa using h))
  have hn (j : ℕ) (hj : j < 8) : z ^ j ≠ -1 := by
    intro h
    have he := hz.pow_inj (show j < 16 by omega) (j := 8) (by decide) (h.trans h8.symm)
    omega
  have two : (2 : F) ≠ 0 := by
    intro h
    apply hn 0 (by decide)
    rw [pow_zero, eq_neg_iff_add_eq_zero]
    simpa only [one_add_one_eq_two] using h
  have four : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero two two
  have v2 : center z 2 ≠ 0 := by
    change 4 * (1-z) * (1-z^6) ≠ 0
    have nz1 : z ≠ 1 := by simpa using h1 1 (by decide) (by decide)
    exact mul_ne_zero (mul_ne_zero four (sub_ne_zero.mpr nz1.symm))
      (sub_ne_zero.mpr (h1 6 (by decide) (by decide)).symm)
  have v3 : center z 3 ≠ 0 :=
    mul_ne_zero four (sub_ne_zero.mpr (h1 6 (by decide) (by decide)).symm)
  have v11 : center z 11 ≠ 0 := by
    change 4 * z ^ 2 * (1 + z ^ 2) ≠ 0
    apply mul_ne_zero (mul_ne_zero four (pow_ne_zero _ nz))
    rw [add_comm]
    exact fun h => hn 2 (by decide) (eq_neg_iff_add_eq_zero.mpr h)
  have mark (j : Fin 16) (hj : j ∈ marks i) (ne : center z j ≠ 0) : msg z i ≠ 0 := by
    intro e
    exact ne (by rw [← at_mark hz i j hj, e, eval_zero])
  have m : 2 ∈ marks i ∨ 3 ∈ marks i ∨ 11 ∈ marks i :=
    (by decide +kernel : ∀ a, a ≠ 0 → 2 ∈ marks a ∨ 3 ∈ marks a ∨ 11 ∈ marks a) i hi
  rcases m with h | h | h
  · exact mark 2 h v2
  · exact mark 3 h v3
  · exact mark 11 h v11

private def zeros (i : Fin 13) := (rootsAt i).toFinset

private theorem apart {z : F} (hz : IsPrimitiveRoot z 16) :
    Function.Injective (fun i j => (msg z i).eval (site z j)) := by
  intro a b eq
  by_contra h
  let S := zeros a ∪ zeros b
  have large : 8 ≤ S.card :=
    (by decide +kernel : ∀ i j, i ≠ j → 8 ≤ (zeros i ∪ zeros j).card) a b h
  have inj : Function.Injective (site z) := fun i j he => Fin.ext (hz.pow_inj i.isLt j.isLt he)
  have ha : msg z a = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun j : S => site z j.val)
      (inj.comp Subtype.val_injective)
    · intro j
      rcases mem_union.mp j.property with hj | hj
      · exact at_root z a _ (List.mem_toFinset.mp hj)
      · exact (congrFun eq j.val).trans (at_root z b _ (List.mem_toFinset.mp hj))
    · rw [Fintype.card_coe]
      exact (degree z a).trans_le large
  have hb : msg z b = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro j
      exact (congrFun eq j).symm.trans (by change (msg z a).eval (site z j) = 0; rw [ha, eval_zero])
    · rw [Fintype.card_fin]
      exact (degree z b).trans_le (by decide)
  by_cases h0 : a = 0
  · exact nonzero hz b (fun he => h (h0.trans he.symm)) hb
  · exact nonzero hz a h0 ha

/-- A single centre with thirteen distinct words at ten or more agreements. -/
theorem thirteen [DecidableEq F] {z : F} (hz : IsPrimitiveRoot z 16) :
    ∃ (f : Fin 13 → F[X]) (y : Fin 16 → F),
      (∀ i, (f i).natDegree < 8) ∧
      Function.Injective (fun i (j : Fin 16) => (f i).eval (z ^ j.val)) ∧
      ∀ i, 10 ≤ Code.agree (fun j => (f i).eval (z ^ j.val)) y := by
  refine ⟨msg z, center z, degree z, apart hz, ?_⟩
  intro i
  have count : ∀ a, 10 ≤ (zeros a ∪ (marks a).toFinset).card := by decide +kernel
  apply (count i).trans
  apply card_le_card
  intro j hj
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hj with h | h
  · have hx : j ∈ zeros 0 := (by decide +kernel : ∀ a, zeros a ⊆ zeros 0) i h
    have hy : center z j = 0 := by
      have hroot := (by decide +kernel : ∀ a : Fin 16, a ∈ zeros 0 →
        a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
        a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15) j hx
      rcases hroot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (at_root z i j (List.mem_toFinset.mp h)).trans hy.symm
  · exact at_mark hz i j (List.mem_toFinset.mp h)

#print axioms thirteen

end ProximityGap.ThirteenSeptics
