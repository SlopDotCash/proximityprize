/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ShortListExtension

/-!
# Ten lines with at least four hits on a smooth orbit of size sixteen

The incidence calculation takes place in the free integral basis of
ℤ[Z]/(Z⁸ + 1). Multiplication by Z is a signed rotation. Small inverse
certificates separate the slopes that share the same zero, including in
positive characteristic. The final result uses the adjacent upper bound in
ShortListExtension and the canonical list-size and budget definitions.
-/

namespace ProximityGap.TenSmoothLines
open Code GrandChallenges Finset Polynomial
open scoped NNReal ENNReal

private structure Oct where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq

private def add (x y : Oct) : Oct :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

private def sub (x y : Oct) : Oct :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7⟩

private def scale (k : ℤ) (x : Oct) : Oct :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3, k * x.c4, k * x.c5, k * x.c6, k * x.c7⟩

private def roll (x : Oct) : Oct :=
  ⟨-x.c7, x.c0, x.c1, x.c2, x.c3, x.c4, x.c5, x.c6⟩

private def shift (x : Oct) : ℕ → Oct
  | 0 => x
  | i + 1 => roll (shift x i)

private def mul (x y : Oct) : Oct :=
  add (scale x.c0 (shift y 0)) (
  add (scale x.c1 (shift y 1)) (
  add (scale x.c2 (shift y 2)) (
  add (scale x.c3 (shift y 3)) (
  add (scale x.c4 (shift y 4)) (
  add (scale x.c5 (shift y 5)) (
  add (scale x.c6 (shift y 6)) (scale x.c7 (shift y 7))))))))

variable {F I : Type} [Field F] [Fintype I]

private def ev (z : F) (x : Oct) : F :=
  (x.c0 : F) * z ^ 0 + (x.c1 : F) * z ^ 1 + (x.c2 : F) * z ^ 2 + (x.c3 : F) * z ^ 3 + (x.c4 : F) * z ^ 4 + (x.c5 : F) * z ^ 5 + (x.c6 : F) * z ^ 6 + (x.c7 : F) * z ^ 7

private theorem ev_add (z : F) (x y : Oct) :
    ev z (add x y) = ev z x + ev z y := by
  simp only [ev, add, Int.cast_add]
  ring

private theorem ev_sub (z : F) (x y : Oct) :
    ev z (sub x y) = ev z x - ev z y := by
  simp only [ev, sub, Int.cast_sub]
  ring

private theorem ev_scale (z : F) (k : ℤ) (x : Oct) :
    ev z (scale k x) = (k : F) * ev z x := by
  simp only [ev, scale, Int.cast_mul]
  ring

private theorem ev_roll {z : F} (hz : z ^ 8 = -1) (x : Oct) :
    ev z (roll x) = ev z x * z := by
  simp only [ev, roll, Int.cast_neg]
  linear_combination -(x.c7 : F) * hz

private theorem ev_shift {z : F} (hz : z ^ 8 = -1) (x : Oct) (i : ℕ) :
    ev z (shift x i) = ev z x * z ^ i := by
  induction i with
  | zero => simp [shift]
  | succ n ih => rw [shift, ev_roll hz, ih, pow_succ, mul_assoc]

private theorem ev_mul {z : F} (hz : z ^ 8 = -1) (x y : Oct) :
    ev z (mul x y) = ev z x * ev z y := by
  simp only [mul, ev_add, ev_scale, ev_shift hz]
  unfold ev
  ring

private def slope : Fin 10 → Oct :=
  ![⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨-3, 1, 2, -3, 0, 3, -2, -1⟩,
    ⟨1, -1, 0, 1, 0, -1, 0, 1⟩,
    ⟨1, -1, 0, 1, -1, 0, 1, 0⟩,
    ⟨0, 0, 1, 0, -1, 0, 1, 0⟩,
    ⟨0, 0, -1, 0, 1, 0, -1, 0⟩,
    ⟨1, 0, -1, 0, 1, -1, 0, 1⟩,
    ⟨-2, 2, 0, -2, 2, 1, -3, 1⟩,
    ⟨0, 4, -3, -2, 5, -2, -3, 4⟩]

private def root : Fin 10 → Fin 16 := ![0, 0, 0, 0, 4, 8, 8, 12, 4, 8]
private def owner : Fin 16 → Fin 10 := ![0, 1, 1, 2, 0, 3, 9, 3, 0, 3, 7, 3, 0, 2, 1, 2]
private def hits : Fin 10 → Finset (Fin 16) :=
  ![{0, 4, 8, 12},
    {0, 1, 2, 14},
    {0, 3, 13, 15},
    {0, 5, 7, 9, 11},
    {1, 4, 5, 13},
    {2, 8, 9, 13},
    {3, 7, 8, 14},
    {3, 10, 11, 12},
    {4, 7, 10, 15},
    {6, 8, 11, 15}]

private def inverse (i j : Fin 10) : Oct :=
  match i.val, j.val with
  | 1, 0 => ⟨4, 0, 0, 0, 0, 0, 0, 0⟩
  | 2, 0 => ⟨4, -4, 0, -4, 0, 4, 0, 4⟩
  | 2, 1 => ⟨-4, 0, 0, 2, 0, -2, 0, 0⟩
  | 3, 0 => ⟨-12, -12, -8, -4, 0, 4, 8, 12⟩
  | 3, 1 => ⟨0, -2, 0, 0, 0, 0, 0, 2⟩
  | 3, 2 => ⟨2, 1, 2, 1, 0, -1, -2, -1⟩
  | 4, 0 => ⟨0, -4, -4, -4, 0, 0, 0, 0⟩
  | 5, 0 => ⟨0, 0, -4, 0, -4, 0, -4, 0⟩
  | 6, 0 => ⟨0, 0, 4, 0, 4, 0, 4, 0⟩
  | 6, 5 => ⟨0, 0, 2, 0, 2, 0, 2, 0⟩
  | 7, 0 => ⟨0, 0, 0, 0, 0, 4, 4, 4⟩
  | 8, 0 => ⟨-4, -8, -4, -8, -4, -4, 0, 4⟩
  | 8, 4 => ⟨2, 6, 4, 6, 2, 2, 0, -2⟩
  | 9, 0 => ⟨0, 0, -4, -8, -12, -8, -4, 0⟩
  | 9, 5 => ⟨0, 2, 2, 4, 2, 4, 2, 2⟩
  | 9, 6 => ⟨0, -1, -2, -1, -2, -1, -2, -1⟩
  | _, _ => slope 0

private def constant : Oct := ⟨4, 0, 0, 0, 0, 0, 0, 0⟩

private def ordinate (i : Fin 10) (j : Fin 16) : Oct :=
  sub (shift (slope i) j.val) (shift (slope i) (root i).val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem distinct :
    ∀ i j : Fin 10, j < i → (j = 0 ∨ root i = root j) →
      mul (sub (slope i) (slope j)) (inverse i j) = constant := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem incidence :
    ∀ i : Fin 10, ∀ j : Fin 16, j ∈ hits i → ordinate i j = ordinate (owner j) j := by
  decide +kernel

private theorem count : ∀ i : Fin 10, 4 ≤ (hits i).card := by decide +kernel

private theorem constant_ne {z : F} (hz : IsPrimitiveRoot z 16)
    (h : z ^ 8 = -1) : ev z constant ≠ 0 := by
  have hn : z ^ 8 ≠ z ^ 0 := fun he => (by decide : (8 : ℕ) ≠ 0)
    (hz.pow_inj (by decide) (by decide) he)
  have two : (2 : F) ≠ 0 := by
    intro ht
    apply hn
    rw [h, pow_zero]
    linear_combination -ht
  have ne := pow_ne_zero 2 two
  norm_num [ev, constant] at ne ⊢
  exact ne

private theorem negative {z : F} (hz : IsPrimitiveRoot z 16) : z ^ 8 = -1 := by
  have hn : z ^ 8 ≠ 1 := fun he =>
    (by decide : (8 : ℕ) ≠ 0) (hz.pow_inj (by decide) (by decide)
      (show z ^ 8 = z ^ 0 by rwa [pow_zero]))
  have hp : z ^ 16 = 1 := hz.pow_eq_one
  have h : (z ^ 8 - 1) * (z ^ 8 - -1) = 0 := by linear_combination hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))

private noncomputable def line (z : F) (i : Fin 10) : F[X] :=
  C (ev z (slope i)) * (X - C (z ^ (root i).val))

private theorem eval_line {z : F} (hz : z ^ 8 = -1) (i : Fin 10) (j : Fin 16) :
    (line z i).eval (z ^ j.val) = ev z (ordinate i j) := by
  simp only [line, ordinate, ev_sub, ev_shift hz, eval_mul, eval_C, eval_sub, eval_X, mul_sub]

private theorem separate {z : F} (hz : IsPrimitiveRoot z 16) {i j : Fin 10}
    (lt : j < i) (same : j = 0 ∨ root i = root j) :
    ev z (slope i) ≠ ev z (slope j) := by
  intro eq
  have h := negative hz
  have sep := congrArg (ev z) (distinct i j lt same)
  rw [ev_mul h, ev_sub, eq, sub_self, zero_mul] at sep
  exact constant_ne hz h sep.symm

private theorem unequal {z : F} (hz : IsPrimitiveRoot z 16) {i j : Fin 10}
    (lt : j < i) :
    (fun a : Fin 16 => (line z i).eval (z ^ a.val)) ≠
      fun a : Fin 16 => (line z j).eval (z ^ a.val) := by
  intro he
  have eq (a : Fin 16) := congrFun he a
  simp only [line, eval_mul, eval_C, eval_sub, eval_X] at eq
  have zero := eq 0
  have one := eq 1
  norm_num at zero one
  have same : ev z (slope i) = ev z (slope j) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (z - 1) * (ev z (slope i) - ev z (slope j)) = 0 by
      linear_combination one - zero)).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))
  have pos : (0 : Fin 10) < i := lt_of_le_of_lt (Fin.zero_le j) lt
  have nz : ev z (slope i) ≠ 0 := by
    have aux := separate hz pos (Or.inl rfl)
    simpa [slope, ev] using aux
  have meet := eq (root j)
  rw [sub_self, mul_zero] at meet
  have roots := sub_eq_zero.mp ((mul_eq_zero.mp meet).resolve_left nz)
  have sameRoot : root i = root j :=
    Fin.ext (hz.pow_inj (root i).isLt (root j).isLt roots.symm)
  exact separate hz lt (.inr sameRoot) same

private theorem arrangement [DecidableEq F] (z : F) (hz : IsPrimitiveRoot z 16) :
    ∃ (f : Fin 10 → F[X]) (y : Fin 16 → F), (∀ i, (f i).natDegree < 2) ∧
      Function.Injective (fun i j => (f i).eval (z ^ (j : Fin 16).val)) ∧
      ∀ i, 4 ≤ Code.agree (fun j => (f i).eval (z ^ j.val)) y := by
  refine ⟨line z, fun j => ev z (ordinate (owner j) j), ?_, ?_, ?_⟩
  · intro i
    exact (natDegree_C_mul_le ..).trans_lt ((natDegree_sub_le ..).trans_lt
      (max_lt (by simp) (by simp)))
  · intro i j h
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (unequal hz lt h.symm).elim
    · exact eq
    · exact (unequal hz gt h).elim
  · intro i
    apply (count i).trans
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (eval_line (negative hz) i j).trans (congrArg (ev z) (incidence i j hj))

/-- Ten distinct words fit the same ball through twelve errors. -/
theorem ten [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    10 ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (12 / 16) := by
  have h := ShortListExtension.lower_of_messages (N := 10) (t := 4) arrangement D hn m
  norm_num at h ⊢
  exact h

/-- The first failure for budgets six through nine is exactly twelve errors. -/
noncomputable def resolution [Fintype F] [DecidableEq F] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (lo : 6 ≤ Fintype.card F / 2 ^ 128) (hi : Fintype.card F / 2 ^ 128 ≤ 9)
    (m : ℕ) [NeZero m] :
    GrandListResolution (ReedSolomon.code D 2 : Set (I → F)) m (prizeThreshold : ℝ≥0) := by
  refine ⟨11, by rw [hn]; decide, ?_, ?_⟩
  · apply (FourRateList128.budget_cast (Fintype.card F) _).mpr
    rw [show (gridPt (ι := I) 11 : ℝ) = 11 / 16 by norm_num [gridPt, hn]]
    exact (ShortListExtension.exact_six D hn m).le.trans (by exact_mod_cast lo)
  · apply lt_of_not_ge
    intro good
    have h := (FourRateList128.budget_cast (Fintype.card F) _).mp good
    rw [show (gridPt (ι := I) (11 + 1) : ℝ) = 12 / 16 by norm_num [gridPt, hn]] at h
    have bad : (10 : ℕ∞) ≤ 9 := (ten D hn m).trans (h.trans (by exact_mod_cast hi))
    exact (by decide : ¬ (10 : ℕ∞) ≤ 9) bad

#print axioms ten
#print axioms resolution

end ProximityGap.TenSmoothLines
