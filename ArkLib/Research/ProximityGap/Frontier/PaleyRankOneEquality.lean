/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative
import ArkLib.ToMathlib.Polynomial.RootMultiplicity

/-!
# Arithmetic of equality in the rank-one Paley rectangle bound

In the quadratic case the two centered expansions force a common root of a cubic and
one of three dual obstructions. Integral Bézout identities and bounded
divisor checks leave exactly one possible prime and pair of sizes.
-/

namespace ProximityGap.PaleyRankOneEquality

variable {K : Type*} [CommRing K]

/-- Cubic obstruction to vanishing of the third centered coefficient. -/
def cubic (x : K) := 2*x^3 + 12*x^2 - 6*x - 9

/-- Third coefficient on the dual side after clearing denominators. -/
def third (x : K) := 16*x^4 - 4*x^3 - 60*x^2 - 24*x + 9

/-- Fourth coefficient on the dual side after clearing denominators. -/
def fourth (x : K) := 128*x^5 - 80*x^4 - 497*x^3 - 118*x^2 + 90*x - 18

/-- Fifth coefficient on the dual side after clearing denominators. -/
def fifth (x : K) :=
  2560*x^6 - 2368*x^5 - 9995*x^4 - 1296*x^3 + 1656*x^2 - 648*x + 81

private theorem certificates (x : K) (hc : cubic x = 0)
    (hd : third x = 0 ∨ fourth x = 0 ∨ fifth x = 0) :
    (945 : K) = 0 ∨ (3706771005 : K) = 0 ∨ (27185216314095 : K) = 0 := by
  rcases hd with h | h | h
  · left
    calc
      (945 : K) = (352*x^3 - 312*x^2 - 1096*x + 174)*cubic x +
          (-44*x^2 - 236*x + 279)*third x := by unfold cubic third; ring
      _ = 0 := by rw [hc, h, mul_zero, mul_zero, add_zero]
  · right; left
    calc
      (3706771005 : K) =
          (-1804355072*x^4 + 2412995264*x^3 + 5389527020*x^2 -
            2203747478*x - 27127329)*cubic x +
          (28193048*x^2 + 149075892*x - 192368058)*fourth x := by
            unfold cubic fourth
            ring
      _ = 0 := by rw [hc, h, mul_zero, mul_zero, add_zero]
  · right; right
    calc
      (27185216314095 : K) =
          (23178533585920*x^5 - 36796699455616*x^4 - 65427453171518*x^3 +
            31225662528924*x^2 - 8046214127046*x - 1960187445999)*cubic x +
          (-18108229364*x^2 - 96652066896*x + 117821349384)*fifth x := by
            unfold cubic fifth
            ring
      _ = 0 := by rw [hc, h, mul_zero, mul_zero, add_zero]

private theorem candidates {p : ℕ} [Fact p.Prime] (hp : 7 < p)
    (x : ZMod p) (hc : cubic x = 0)
    (hd : third x = 0 ∨ fourth x = 0 ∨ fifth x = 0) :
    p = 31 ∨ p = 59 ∨ p = 73 ∨ p = 17911 ∨ p = 194179 := by
  have prime := (Fact.out : p.Prime)
  have small (a : ℕ) (ha : 0 < a) (hb : a ≤ 7) : ¬p ∣ a :=
    fun h => (not_le.mpr (hb.trans_lt hp)) (Nat.le_of_dvd ha h)
  have h₃ := small 3 (by decide) (by decide)
  have h₅ := small 5 (by decide) (by decide)
  have h₇ := small 7 (by decide) (by decide)
  have unit (a : ℕ) (ha : Nat.Prime a) : p ∣ a ↔ p = a :=
    Nat.prime_dvd_prime_iff_eq prime ha
  rcases certificates x hc hd with h | h | h
  · have he : p ∣ 945 := (ZMod.natCast_eq_zero_iff 945 p).mp (by simpa using h)
    rw [show 945 = 3*3*3*5*7 by decide] at he
    simp only [prime.dvd_mul, h₃, h₅, h₇, or_self] at he
  · have he : p ∣ 3706771005 :=
      (ZMod.natCast_eq_zero_iff 3706771005 p).mp (by simpa using h)
    rw [show 3706771005 = 3*3*3*3*5*7*73*17911 by decide] at he
    simp only [prime.dvd_mul, h₃, h₅, h₇, false_or, unit 73 (by norm_num),
      unit 17911 (by norm_num)] at he
    omega
  · have he : p ∣ 27185216314095 :=
      (ZMod.natCast_eq_zero_iff 27185216314095 p).mp (by simpa using h)
    rw [show 27185216314095 = 3*3*3*3*3*3*3*5*7*31*59*194179 by decide] at he
    simp only [prime.dvd_mul, h₃, h₅, h₇, false_or, unit 31 (by norm_num),
      unit 59 (by norm_num), unit 194179 (by norm_num)] at he
    omega

private def possible (p m : ℕ) : Prop :=
  3 ≤ m → 2*m*m+3 ≤ p → m ∣ (p-3)/2 →
    (2*m^3+12*m^2) % p = (6*m+9) % p → p = 73 ∧ m = 5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem finite_check : ∀ i : Fin 312,
    possible 31 i ∧ possible 59 i ∧ possible 73 i ∧
      possible 17911 i ∧ possible 194179 i := by
  have h0 : ∀ i : Fin 312, possible 31 i := by unfold possible; decide
  have h1 : ∀ i : Fin 312, possible 59 i := by unfold possible; decide
  have h2 : ∀ i : Fin 312, possible 73 i := by unfold possible; decide
  have h3 : ∀ i : Fin 312, possible 17911 i := by unfold possible; decide
  have h4 : ∀ i : Fin 312, possible 194179 i := by unfold possible; decide
  exact fun i => ⟨h0 i, h1 i, h2 i, h3 i, h4 i⟩

/-- The exceptional labels have sizes 6 and 8, over the field of order 73. -/
theorem equality_sizes {p m n : ℕ} [Fact p.Prime]
    (hm : 3 ≤ m) (hmn : m ≤ n) (he : p = 2*m*n+3)
    (hc : cubic (m : ZMod p) = 0)
    (hd : third (m : ZMod p) = 0 ∨ fourth (m : ZMod p) = 0 ∨ fifth (m : ZMod p) = 0) :
    p = 73 ∧ m = 5 ∧ n = 7 := by
  have hb : 2*m*m+3 ≤ p := by rw [he]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hmn) _
  have h := candidates (p := p) (by nlinarith) _ hc hd
  have hlt : m < 312 := by
    have : p ≤ 194179 := by omega
    nlinarith
  have hi := finite_check ⟨m, hlt⟩
  change possible 31 m ∧ possible 59 m ∧ possible 73 m ∧
    possible 17911 m ∧ possible 194179 m at hi
  have ht : possible p m := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hi
    rcases h with h | h | h | h | h <;> rw [h] <;> assumption
  have hv : m ∣ (p-3)/2 := by
    rw [he, Nat.add_sub_cancel, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have hz : ((2*m^3+12*m^2 : ℕ) : ZMod p) = ((6*m+9 : ℕ) : ZMod p) := by
    unfold cubic at hc
    rw [sub_sub, sub_eq_zero] at hc
    push_cast
    exact hc
  have heq : (2*m^3+12*m^2) % p = (6*m+9) % p := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hz
  obtain ⟨hp, hm'⟩ := ht hm hb hv heq
  exact ⟨hp, hm', by rw [hm'] at he; omega⟩

open Polynomial

/-- Double contacts of the bracket force the second weight to vanish
when the quotient is nonzero and shorter than the source locator. -/
theorem bracket_weight {F : Type*} [Field F] (A B : Finset F) (P W : F[X]) (a w : F)
    (hp : ∀ x ∈ A, P.eval x = 0 ∧ (derivative P).eval x ≠ 0)
    (hw : W ≠ 0) (hs : W.natDegree < A.card)
    (hd : P.natDegree + W.natDegree < 2 * B.card)
    (hc : ∀ y ∈ B, (X - C y)^2 ∣
      C a * (P * derivative W) - C w * (derivative P * W)) :
    w = 0 := by
  let J := C a * (P * derivative W) - C w * (derivative P * W)
  have hj : J.natDegree ≤ P.natDegree + W.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      exact Nat.add_le_add_left ((natDegree_derivative_le W).trans (Nat.sub_le _ _)) _
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      exact Nat.add_le_add_right ((natDegree_derivative_le P).trans (Nat.sub_le _ _)) _
  have hz : J = 0 :=
    eq_zero_of_natDegree_lt_mul_of_pow_X_sub_C_dvd_at_injOn id B 2 B.card
      (fun _ _ _ _ h => h) le_rfl hc (hj.trans_lt hd)
  by_contra hn
  apply hw
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' W A ?_ hs
  intro x hx
  obtain ⟨he, hd'⟩ := hp x hx
  have h := congrArg (eval x) hz
  simpa [J, he, hn, hd'] using h

#print axioms bracket_weight

#print axioms equality_sizes

end ProximityGap.PaleyRankOneEquality
