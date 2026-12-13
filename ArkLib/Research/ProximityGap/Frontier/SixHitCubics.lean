/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerOrbit
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twenty-one distinct cubics with six hits on a sixteen-site coset

The centre and polynomial coefficients are in the power basis of a sixteenth
root. The kernel checks the entire table of hits. At every other site a
norm that is a power of two certifies a mismatch in every allowed field.
The separate upper census in the research note uses a characteristic bound.
-/

set_option autoImplicit false
open Finset Code Polynomial
namespace ProximityGap.SixHitCubics
variable {F : Type} [Field F]

private structure Digits where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  deriving DecidableEq

private structure Four where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private structure Two where
  a : ℤ
  b : ℤ

private structure Cubic where
  x : Digits
  y : Digits
  z : Digits
  t : Digits

private def value (u : Digits) (z : F) : F :=
  u.a + u.b * z + u.c * z^2 + u.d * z^3 + u.e * z^4 +
  u.f * z^5 + u.g * z^6 + u.h * z^7

private def four (u : Four) (z : F) : F :=
  u.a + u.b * z + u.c * z^2 + u.d * z^3

private def two (u : Two) (z : F) : F := u.a + u.b * z

private def plus (u v : Digits) : Digits :=
  ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d,
   u.e + v.e, u.f + v.f, u.g + v.g, u.h + v.h⟩

private def minus (u v : Digits) : Digits :=
  ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d,
   u.e - v.e, u.f - v.f, u.g - v.g, u.h - v.h⟩

private def shift : ℕ → Digits → Digits
  | 0, u => u
  | k+1, u => shift k ⟨-u.h, u.a, u.b, u.c, u.d, u.e, u.f, u.g⟩

private theorem value_plus (u v : Digits) (z : F) :
    value (plus u v) z = value u z + value v z := by
  simp only [plus, value, Int.cast_add]
  ring

private theorem value_minus (u v : Digits) (z : F) :
    value (minus u v) z = value u z - value v z := by
  simp only [minus, value, Int.cast_sub]
  ring

private theorem value_shift (k : ℕ) (u : Digits) {z : F} (hz : z ^ 8 = -1) :
    value (shift k u) z = value u z * z ^ k := by
  induction k generalizing u with
  | zero => simp [shift]
  | succ k ih =>
    rw [shift, ih, pow_succ, mul_comm (z ^ k), ← mul_assoc]
    congr 1
    simp only [value, Int.cast_neg]
    linear_combination -(u.h : F) * hz

/-- Multiply by the conjugate at the negative argument and reduce modulo z^8+1. -/
private def down (u : Digits) : Four :=
  ⟨u.a^2 - (2*u.c*u.g + u.e^2 - 2*u.b*u.h - 2*u.d*u.f),
   2*u.a*u.c - u.b^2 - (2*u.e*u.g - 2*u.d*u.h - u.f^2),
   2*u.a*u.e + u.c^2 - 2*u.b*u.d - (u.g^2 - 2*u.f*u.h),
   2*u.a*u.g + 2*u.c*u.e - 2*u.b*u.f - u.d^2 + u.h^2⟩

private def down4 (u : Four) : Two :=
  ⟨u.a^2 - u.c^2 + 2*u.b*u.d, 2*u.a*u.c - u.b^2 + u.d^2⟩

private def down2 (u : Two) : ℤ := u.a^2 + u.b^2

private def norm8 (u : Digits) : ℤ := down2 (down4 (down u))

private theorem down_value (u : Digits) {z : F} (hz : z ^ 8 = -1) :
    four (down u) (z ^ 2) = value u z * value u (-z) := by
  unfold down four value
  push_cast
  linear_combination
    -((2 * (u.c : F) * u.g + (u.e : F)^2 - 2 * u.b * u.h - 2 * u.d * u.f) +
      (2 * (u.e : F) * u.g - 2 * u.d * u.h - (u.f : F)^2) * z^2 +
      ((u.g : F)^2 - 2 * u.f * u.h) * z^4 - (u.h : F)^2 * z^6) * hz

private theorem down4_value (u : Four) {z : F} (hz : z ^ 4 = -1) :
    two (down4 u) (z ^ 2) = four u z * four u (-z) := by
  unfold down4 two four
  push_cast
  linear_combination -((u.c : F)^2 - 2 * u.b * u.d - (u.d : F)^2 * z^2) * hz

private theorem down2_value (u : Two) {z : F} (hz : z ^ 2 = -1) :
    (down2 u : F) = two u z * two u (-z) := by
  unfold down2 two
  push_cast
  linear_combination (u.b : F)^2 * hz

private theorem lower_zero (u : Digits) {z : F} (hz : z ^ 8 = -1)
    (he : value u z = 0) : (norm8 u : F) = 0 := by
  have h4 : (z ^ 2) ^ 4 = -1 := by rw [← pow_mul]; exact hz
  have h2 : ((z ^ 2) ^ 2) ^ 2 = -1 := by rw [← pow_mul]; exact h4
  rw [norm8, down2_value _ h2, down4_value _ h4, down_value _ hz, he]
  simp

private theorem half {z : F} (hz : IsPrimitiveRoot z 16) : z ^ 8 = -1 := by
  have h : (z ^ 8) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  apply (sq_eq_one_iff.mp h).resolve_left
  intro he
  have := hz.pow_inj (i := 8) (j := 0) (by decide) (by decide) (by simpa using he)
  omega

private theorem two_ne {z : F} (hz : IsPrimitiveRoot z 16) : (2 : F) ≠ 0 := by
  intro he
  have h1 : (1 : F) + 1 = 0 := by simpa only [one_add_one_eq_two] using he
  have hx : z ^ 8 = z ^ 0 := by rw [half hz, pow_zero, ← eq_neg_of_add_eq_zero_left h1]
  have := hz.pow_inj (i := 8) (j := 0) (by decide) (by decide) hx
  omega


private def coeffs : Fin 21 → Cubic :=
  ![⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
      ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
    ⟨⟨-1, 1, 1, -2, -1, 1, -1, 0⟩,
      ⟨1, 0, 0, 2, 1, 0, 0, 0⟩,
      ⟨-2, 0, 0, -1, 0, 0, 0, 1⟩,
      ⟨2, -1, -1, 1, 0, -1, 1, -1⟩⟩,
    ⟨⟨-1, 0, 0, 0, 1, 0, -2, 0⟩,
      ⟨0, 0, 0, -1, 0, 2, 0, -1⟩,
      ⟨1, 0, 0, 0, -1, 0, 2, 0⟩,
      ⟨0, 0, 0, 1, 0, -2, 0, 1⟩⟩,
    ⟨⟨1, 0, 0, 0, -1, 0, 0, 0⟩,
      ⟨0, 0, 0, 1, 0, 0, 0, 1⟩,
      ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩,
      ⟨0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨1, -1, -1, 0, 1, 1, -1, -2⟩,
      ⟨-1, 2, 2, 0, -3, -2, 2, 4⟩,
      ⟨0, -2, -2, 1, 4, 2, -2, -3⟩,
      ⟨0, 1, 1, -1, -2, -1, 1, 1⟩⟩,
    ⟨⟨-1, -1, 3, 0, -3, 1, 1, -2⟩,
      ⟨-3, 4, 0, -4, 3, 2, -4, 2⟩,
      ⟨4, 0, -4, 3, 2, -4, 2, 3⟩,
      ⟨0, -3, 1, 1, -2, 1, 1, -3⟩⟩,
    ⟨⟨1, 1, 1, -2, -1, 1, 1, 0⟩,
      ⟨-1, -2, -2, 2, 3, 0, -2, -2⟩,
      ⟨-2, 2, 2, 1, -2, -2, 0, 3⟩,
      ⟨2, -1, -1, -1, 0, 1, 1, -1⟩⟩,
    ⟨⟨1, 0, -1, 0, 1, 0, -1, 0⟩,
      ⟨0, -1, 0, 1, 0, 1, 0, -1⟩,
      ⟨-1, 0, 1, 0, -1, 0, 1, 0⟩,
      ⟨0, 1, 0, -1, 0, -1, 0, 1⟩⟩,
    ⟨⟨0, 0, 1, 0, 0, 0, -1, 0⟩,
      ⟨0, -1, 0, 0, 0, 1, 0, 0⟩,
      ⟨0, 0, 1, 0, 0, 0, 1, 0⟩,
      ⟨0, -1, 0, 0, 0, -1, 0, 0⟩⟩,
    ⟨⟨1, 1, -1, 0, 1, -1, -1, 2⟩,
      ⟨1, 2, -2, 0, 3, -2, -2, 4⟩,
      ⟨0, 2, -2, -1, 4, -2, -2, 3⟩,
      ⟨0, 1, -1, -1, 2, -1, -1, 1⟩⟩,
    ⟨⟨2, 0, -1, 0, 0, 0, 1, 0⟩,
      ⟨0, 1, 0, 0, 0, -1, 0, 2⟩,
      ⟨0, 0, -1, 0, 2, 0, -1, 0⟩,
      ⟨0, 1, 0, -2, 0, 1, 0, 0⟩⟩,
    ⟨⟨-1, -1, 1, 2, -1, -1, -1, 0⟩,
      ⟨-1, 0, 0, 2, -1, 0, 0, 0⟩,
      ⟨-2, 0, 0, 1, 0, 0, 0, -1⟩,
      ⟨-2, -1, 1, 1, 0, -1, -1, -1⟩⟩,
    ⟨⟨0, 0, 1, 0, -1, 0, 0, 0⟩,
      ⟨0, -1, 0, 1, 0, 0, 0, 0⟩,
      ⟨-1, 0, 1, 0, 0, 0, 0, 0⟩,
      ⟨0, -1, 0, 0, 0, 0, 0, -1⟩⟩,
    ⟨⟨-2, 0, 2, 0, 0, 0, -2, 0⟩,
      ⟨0, 0, 0, 2, 0, -2, 0, 2⟩,
      ⟨-2, 0, 0, 0, 2, 0, -2, 0⟩,
      ⟨0, -2, 0, 2, 0, -2, 0, 0⟩⟩,
    ⟨⟨1, 0, 1, 0, -1, 0, 1, 0⟩,
      ⟨0, 1, 0, -1, 0, 1, 0, 1⟩,
      ⟨1, 0, -1, 0, 1, 0, 1, 0⟩,
      ⟨0, -1, 0, -1, 0, 1, 0, -1⟩⟩,
    ⟨⟨-1, 1, 3, 0, -3, -1, 1, 2⟩,
      ⟨3, 4, 0, -4, -3, 2, 4, 2⟩,
      ⟨4, 0, -4, -3, 2, 4, 2, -3⟩,
      ⟨0, -3, -1, 1, 2, 1, -1, -3⟩⟩,
    ⟨⟨-1, 0, 2, 0, -1, 0, 0, 0⟩,
      ⟨0, 0, 0, 1, 0, 0, 0, 1⟩,
      ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩,
      ⟨0, -2, 0, 1, 0, 0, 0, -1⟩⟩,
    ⟨⟨2, 0, -1, 0, 0, 0, 1, 0⟩,
      ⟨0, -3, 0, 2, 0, 1, 0, -2⟩,
      ⟨-2, 0, 3, 0, -2, 0, 1, 0⟩,
      ⟨0, 1, 0, -2, 0, 1, 0, 0⟩⟩,
    ⟨⟨1, 0, 2, 0, -3, 0, 2, 0⟩,
      ⟨0, 0, 0, -1, 0, 2, 0, -1⟩,
      ⟨1, 0, 0, 0, -1, 0, 2, 0⟩,
      ⟨0, -2, 0, -1, 0, 2, 0, -3⟩⟩,
    ⟨⟨0, 0, 1, 0, 0, 0, -1, 0⟩,
      ⟨0, -1, 0, 2, 0, -1, 0, 0⟩,
      ⟨-2, 0, 1, 0, 0, 0, -1, 0⟩,
      ⟨0, -1, 0, 0, 0, -1, 0, 0⟩⟩,
    ⟨⟨1, -1, 1, 2, -1, -1, 1, 0⟩,
      ⟨1, -2, 2, 2, -3, 0, 2, -2⟩,
      ⟨-2, -2, 2, -1, -2, 2, 0, -3⟩,
      ⟨-2, -1, 1, -1, 0, 1, -1, -1⟩⟩]

private def received : Fin 16 → Digits :=
  ![⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨-2, 0, 2, 0, -2, 0, 0, 0⟩,
    ⟨0, 0, 2, -2, -2, 2, 0, 0⟩,
    ⟨2, 0, -2, 0, 0, 0, 0, 0⟩,
    ⟨0, -2, 0, 0, 2, 0, -2, -2⟩,
    ⟨2, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, -2, 0⟩,
    ⟨0, 0, 2, 2, -2, -2, 0, 0⟩,
    ⟨2, 0, 2, 0, 0, 0, 0, 0⟩,
    ⟨0, 2, 0, 0, 2, 0, -2, 2⟩,
    ⟨0, 0, 2, 0, -2, 0, 2, 0⟩]

private def marks : Fin 21 → List (Fin 16) :=
  ![[0, 1, 2, 8, 9, 10],
    [0, 1, 3, 4, 14, 15],
    [0, 1, 3, 5, 8, 11],
    [0, 1, 7, 8, 13, 15],
    [0, 1, 10, 11, 12, 15],
    [0, 2, 3, 9, 12, 15],
    [0, 4, 6, 9, 11, 15],
    [0, 5, 6, 8, 13, 14],
    [1, 2, 3, 10, 11, 13],
    [1, 2, 4, 8, 11, 15],
    [1, 2, 5, 7, 10, 15],
    [1, 3, 6, 8, 12, 15],
    [1, 3, 7, 9, 11, 15],
    [1, 4, 6, 9, 12, 14],
    [2, 4, 5, 10, 12, 13],
    [3, 4, 8, 9, 10, 15],
    [3, 4, 9, 11, 12, 13],
    [3, 5, 6, 9, 11, 14],
    [4, 5, 7, 9, 12, 15],
    [6, 7, 9, 13, 14, 15],
    [8, 9, 11, 12, 14, 15]]

private def computed (p : Cubic) (i : ℕ) : Digits :=
  plus p.x (shift i (plus p.y (shift i (plus p.z (shift i p.t)))))

private noncomputable def msg (z : F) (p : Cubic) : F[X] :=
  C (value p.x z) + C (value p.y z) * X + C (value p.z z) * X^2 + C (value p.t z) * X^3

private theorem degree (z : F) (p : Cubic) : (msg z p).natDegree < 4 := by
  unfold msg
  apply (natDegree_add_le ..).trans_lt
  refine max_lt ((natDegree_add_le ..).trans_lt ?_) ((natDegree_C_mul_le ..).trans_lt ?_)
  · refine max_lt ((natDegree_add_le ..).trans_lt ?_) ((natDegree_C_mul_le ..).trans_lt ?_)
    · exact max_lt (by simp) ((natDegree_C_mul_le ..).trans_lt (by simp))
    · simp
  · simp

private theorem eval_msg (p : Cubic) (j : ℕ) {z : F} (hz : IsPrimitiveRoot z 16) :
    (msg z p).eval (z ^ j) = value (computed p j) z := by
  simp only [msg, eval_add, eval_C, eval_mul, eval_X, eval_pow, computed,
    value_plus, value_shift _ _ (half hz)]
  ring

/-- One row of the finite data. A mismatch has norm 2^j for some j at most 16. -/
private def correct (i : Fin 21) (j : Fin 16) : Prop :=
  if j ∈ marks i then computed (coeffs i) j.val = received j
  else ∃ k : Fin 17, norm8 (minus (computed (coeffs i) j.val) (received j)) = 2 ^ k.val

private instance decCorrect (i : Fin 21) (j : Fin 16) : Decidable (correct i j) := by
  unfold correct
  infer_instance

set_option maxHeartbeats 1600000 in
-- The kernel reduces 336 evaluations and all 210 mismatch norms in this one check.
private theorem all_entries : ∀ i j, correct i j := by decide +kernel

private theorem at_site {z : F} (hz : IsPrimitiveRoot z 16) (i : Fin 21) (j : Fin 16) :
    (msg z (coeffs i)).eval (z ^ j.val) = value (received j) z ↔ j ∈ marks i := by
  rw [eval_msg _ _ hz]
  have h := all_entries i j
  unfold correct at h
  by_cases m : j ∈ marks i
  · simp only [m, ↓reduceIte] at h
    simp [h, m]
  · simp only [m, ↓reduceIte] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨fun eq => False.elim ?_, fun he => False.elim (m he)⟩
    have he := lower_zero (minus (computed (coeffs i) j.val) (received j)) (half hz)
      (by rw [value_minus, eq, sub_self])
    rw [hk, Int.cast_pow, Int.cast_ofNat] at he
    exact pow_ne_zero _ (two_ne hz) he

/-- Twenty-one different cubics have six joint hits each, with the same centre. -/
theorem twenty_one [DecidableEq F] {z : F} (hz : IsPrimitiveRoot z 16) :
    ∃ (f : Fin 21 → F[X]) (y : Fin 16 → F),
      (∀ i, (f i).natDegree < 4) ∧
      Function.Injective (fun i (j : Fin 16) => (f i).eval (z ^ j.val)) ∧
      ∀ i, 6 ≤ Code.agree (fun j => (f i).eval (z ^ j.val)) y := by
  refine ⟨fun i => msg z (coeffs i), fun j => value (received j) z,
    fun i => degree _ _, ?_, ?_⟩
  · intro i k eq
    have inj : ∀ i k, (marks i).toFinset = (marks k).toFinset → i = k := by decide +kernel
    apply inj
    ext j
    simp only [List.mem_toFinset, ← at_site hz]
    rw [show (msg z (coeffs i)).eval (z ^ j.val) =
      (msg z (coeffs k)).eval (z ^ j.val) from congrFun eq j]
  · intro i
    have hc : ∀ k, (marks k).toFinset.card = 6 := by decide +kernel
    apply le_of_eq
    unfold Code.agree
    rw [← hc i]
    congr 1
    ext j
    simp only [List.mem_toFinset, mem_filter, mem_univ, true_and, at_site hz]

#print axioms twenty_one


/-- In the prize conventions the code list size is at least twenty-one
at radius 10/16 for every order-sixteen coset and every positive width. -/
theorem smooth [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    21 ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 4 : Set (I → F))) (10 / 16) := by
  classical
  obtain ⟨z, a, e, hz, he⟩ := SmoothPowerOrbit.reindex D hn
  obtain ⟨f, y, deg, inj, hit⟩ := twenty_one hz
  let E : Fin 16 ↪ F := ⟨fun j => z ^ j.val, fun j k h => Fin.ext (hz.pow_inj j.isLt k.isLt h)⟩
  let w (i : Fin 21) (j : I) (_ : Fin m) := (f i).eval (z ^ (e j).val)
  let center' (j : I) (_ : Fin m) := y (e j)
  have unique : Function.Injective w := by
    intro i k h
    apply inj
    funext j
    simpa [w] using congrFun (congrFun h (e.symm j)) 0
  let W := univ.image w
  have size : W.card = 21 := (card_image_of_injective _ unique).trans (by simp)
  have ball : (W : Set (I → Fin m → F)) ⊆ closeCodewordsRel
      (interleavedCodeSet (κ := Fin m) (ReedSolomon.code D 4 : Set (I → F)))
      center' (10 / 16) := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    apply mem_closeCodewordsRel_iff.mpr
    constructor
    · intro j
      apply SmoothDomainMcaEquivalence.mem_code_scale (E := E)
        (w := fun x => (f i).eval (E x)) e a he
      exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f i) (deg i) (fun _ => rfl)
    · have enough : 6 ≤ Code.agree (w i) center' := by
        apply (hit i).trans
        unfold Code.agree
        apply card_le_card_of_injOn e.symm
        · intro j hj
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          funext k
          simpa [w, center'] using (mem_filter.mp hj).2
        · exact e.symm.injective.injOn
      have bound := relHammingDist_le_one_sub_div_of_le_agree enough
      norm_num [hn] at bound ⊢
      exact bound
  simpa [size] using encard_le_Lambda_of_subset_closeCodewordsRel ball

#print axioms smooth

end ProximityGap.SixHitCubics
