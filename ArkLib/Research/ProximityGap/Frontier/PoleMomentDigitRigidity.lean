/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The full first and second integer pole labels determine every bit

The first label uses base -2 and the second uses base 4. This injectivity
requires no uniform path target and no restriction on the number of selected
nodes. It concerns complete integer labels, not evaluated finite-field moments.
-/
set_option autoImplicit false
namespace ProximityGap.PoleMomentDigitRigidity

/-- Integer Horner encoding, beginning with the constant digit. -/
def encode (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: xs => a + q * encode q xs

/-- Digits lie in the indicated closed interval. -/
def Digits (m : ℤ) (xs : List ℤ) : Prop := ∀ a ∈ xs, 0 ≤ a ∧ a ≤ m

/-- Binary expansions in base negative two are unique at fixed length. -/
theorem neg_two_injective (xs ys : List ℤ) (hl : xs.length = ys.length)
    (hx : Digits 1 xs) (hy : Digits 1 ys)
    (he : encode (-2) xs = encode (-2) ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have hx' : Digits 1 xs := fun x h => hx x (by simp [h])
      have hy' : Digits 1 ys := fun x h => hy x (by simp [h])
      simp only [encode] at he
      have hab : a = b := by omega
      have ht : encode (-2) xs = encode (-2) ys := by omega
      have hn : xs.length = ys.length := by simpa using hl
      rw [hab, ih ys hn hx' hy' ht]

/-- Digits zero, one and two have unique base-four expansions. -/
theorem four_injective (xs ys : List ℤ) (hl : xs.length = ys.length)
    (hx : Digits 2 xs) (hy : Digits 2 ys)
    (he : encode 4 xs = encode 4 ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have hx' : Digits 2 xs := fun x h => hx x (by simp [h])
      have hy' : Digits 2 ys := fun x h => hy x (by simp [h])
      simp only [encode] at he
      have hab : a = b := by omega
      have ht : encode 4 xs = encode 4 ys := by omega
      have hn : xs.length = ys.length := by simpa using hl
      rw [hab, ih ys hn hx' hy' ht]

/-- Addition of equal-length lists commutes with the encoding. -/
theorem encode_add (q : ℤ) (xs ys : List ℤ) (hl : xs.length = ys.length) :
    encode q (List.zipWith (· + ·) xs ys) = encode q xs + encode q ys := by
  induction xs generalizing ys with
  | nil => have : ys = [] := List.length_eq_zero_iff.mp hl.symm; subst ys; rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have hn : xs.length = ys.length := by simpa using hl
      simp only [List.zipWith_cons_cons, encode, ih ys hn]
      ring

/-- The sum of two binary lists has digits at most two. -/
theorem digits_add (xs ys : List ℤ) (hx : Digits 1 xs) (hy : Digits 1 ys) :
    Digits 2 (List.zipWith (· + ·) xs ys) := by
  induction xs generalizing ys with
  | nil => simp [Digits]
  | cons a xs ih =>
    cases ys with
    | nil => simp [Digits]
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have ht := ih ys (fun x h => hx x (by simp [h])) (fun x h => hy x (by simp [h]))
      intro z hz
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · omega
      · exact ht z hz

/-- Joint integer first and second labels identify arbitrary two binary strings. -/
theorem joint_injective (a b c d : List ℤ)
    (hab : a.length = b.length) (hac : a.length = c.length)
    (hcd : c.length = d.length)
    (ha : Digits 1 a) (hb : Digits 1 b) (hc : Digits 1 c) (hd : Digits 1 d)
    (hs : encode (-2) a - encode (-2) b = encode (-2) c - encode (-2) d)
    (hu : encode 4 (List.zipWith (· + ·) a b) =
      encode 4 (List.zipWith (· + ·) c d)) : a = c ∧ b = d := by
  have hl : (List.zipWith (· + ·) a b).length =
      (List.zipWith (· + ·) c d).length := by
    simp only [List.length_zipWith]
    omega
  have he := four_injective _ _ hl (digits_add a b ha hb) (digits_add c d hc hd) hu
  have hv := congrArg (encode (-2)) he
  rw [encode_add _ _ _ hab, encode_add _ _ _ hcd] at hv
  have h1 : encode (-2) a = encode (-2) c := by omega
  have h2 : encode (-2) b = encode (-2) d := by omega
  exact ⟨neg_two_injective a c hac ha hc h1,
    neg_two_injective b d (by omega) hb hd h2⟩

end ProximityGap.PoleMomentDigitRigidity
#print axioms ProximityGap.PoleMomentDigitRigidity.neg_two_injective
#print axioms ProximityGap.PoleMomentDigitRigidity.four_injective
#print axioms ProximityGap.PoleMomentDigitRigidity.encode_add
#print axioms ProximityGap.PoleMomentDigitRigidity.digits_add
#print axioms ProximityGap.PoleMomentDigitRigidity.joint_injective
