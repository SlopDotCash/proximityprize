/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-! # Two marked trajectories sharing a high-contact relation

The order-17 chart coefficients vanish globally once they vanish on
more sites than their degree. The resulting order-18 coefficient then
determines at most one message if too few sites have lower contact.
The extraction of these two coefficients is a written input.
-/

set_option autoImplicit false

namespace ProximityGap.ContactHighSites

open Polynomial Finset

variable {F ι : Type*} [Field F]

private theorem vanish (T : Finset F) (P : F[X]) (h : P.natDegree < T.card)
    (hz : ∀ x ∈ T, P.eval x = 0) : P = 0 := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
  · simpa using hz
  · simpa using h

/-- This works even if the polynomial multiplying the message vanishes on
some marked sites. The two markings need not coincide. -/
theorem high_sites [DecidableEq F] (grid low I J : Finset F)
    (A D e : ℕ) (length : I.card = A) (length' : J.card = A)
    (subset : I ⊆ grid)
    (f g : F[X]) (different : f ≠ g)
    (degree : f.natDegree ≤ D) (degree' : g.natDegree ≤ D)
    (C₇ : ι → F[X]) (bound : ∀ i, (C₇ i).natDegree ≤ D + e)
    (sites : ∀ i, ∀ x ∈ grid \ low, (C₇ i).eval x = 0)
    (P Q : F[X]) (nonzero : P ≠ 0) (hp : P.natDegree ≤ e) (hq : Q.natDegree ≤ D + e)
    (relation : (∀ i, C₇ i = 0) →
      (∀ x ∈ I \ low, P.eval x * f.eval x + Q.eval x = 0) ∧
      (∀ x ∈ J \ low, P.eval x * g.eval x + Q.eval x = 0)) :
    A ≤ D + e + low.card := by
  by_contra! few
  have cardinal (S : Finset F) (hS : A ≤ S.card) : D + e < (S \ low).card := by
    have cover : S ⊆ (S \ low) ∪ low := by
      intro x hx
      by_cases h : x ∈ low <;> simp [h, hx]
    have hh := (card_le_card cover).trans (card_union_le _ _)
    omega
  have hzero : ∀ i, C₇ i = 0 := fun i =>
    vanish _ _ ((bound i).trans_lt (cardinal grid (length ▸ card_le_card subset))) (sites i)
  have unique (p : F[X]) (T : Finset F) (hd : p.natDegree ≤ D) (ht : T.card = A)
      (hz : ∀ x ∈ T \ low, P.eval x * p.eval x + Q.eval x = 0) : P * p + Q = 0 := by
    refine vanish (T \ low) _ ?_ ?_
    · apply lt_of_le_of_lt (natDegree_add_le _ _) (lt_of_le_of_lt ?_ (cardinal T ht.ge))
      exact max_le ((natDegree_mul_le).trans (by omega)) hq
    · simpa only [eval_add, eval_mul] using hz
  obtain ⟨hf, hg⟩ := relation hzero
  exact different (mul_left_cancel₀ nonzero (add_right_cancel
    ((unique f I degree length hf).trans (unique g J degree' length' hg).symm)))

/-- The all-site loss and the degree excess give a single lower bound. -/
theorem debit (A D e low X saving price : ℕ) (h : A ≤ D + e + low)
    (hp : price ≤ X) (hs : low * price ≤ saving) :
    (A - D) * price ≤ e * X + saving := by
  calc
    _ ≤ (e + low) * price := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) hs

/-- Per-site losses from the retuned degree-25, grade-87 source at last degree two. -/
def losses : Fin 37 → ℤ :=
  ![289426822075385528455011407,
    263502314657962575678583709,
    238201140890662722296437020,
    213625461996643144607557158,
    189881073634846837399492134,
    167075744021956470980626037,
    145316927322655840100340943,
    124709719893770544192029808,
    105355563142087578582078628,
    87351700485452997490787045,
    70791119760652702338935311,
    55762675333530980183968294,
    42351362004903949379674371,
    30638189903443098700328001,
    20700083855326232194202208,
    12609572520917992389237299,
    6434344703512565159067076,
    2237042614707672996750350,
    74957251778249348985761,
    0,
    2055980905376614163209017,
    6270769915309873760803128,
    12665441623647873192525037,
    21256890941818088659070618,
    32057627713808440813203626,
    45075504969011044008762177,
    60313411923571564646097302,
    77769104670253553638422760,
    97434960305693653007935562,
    119297901587442792814991773,
    143339327002591165301755286,
    169535068901863050745457047,
    197855486697405176872752714,
    228265530653596189335670699,
    260715952439456074549823947,
    295148001604934890346913378,
    331506161928814938203690601]

def contactPrice : ℤ := 74957251778249348985761

/-- The marked price is supported by contacts eighteen and nineteen.
Its excess coefficient remains nonnegative. -/
theorem loss_bound (i : Fin 37) :
    0 ≤ losses i ∧ contactPrice * (19 - (i.val : ℤ)) ≤ losses i := by
  fin_cases i <;> norm_num [losses, contactPrice]

def signed (A : ℤ) : ℤ :=
  3744091367535636286392435322167981100 +
    (A - 722279157) * 13060046625495500754186565500 -
    1073741824 * 3486964918102668005535514894 +
    contactPrice * (19 * A - (24 * 536870911 + A - 7))

theorem crossing (A : ℤ) : 0 < signed A ↔ 722279157 ≤ A := by
  unfold signed contactPrice
  omega

theorem margins :
    0 < contactPrice ∧ contactPrice ≤ 1112772824205867074192004 ∧
    signed 722279157 = 406691493706316006811298853 ∧
    signed 722279156 = -12654704362321193235657010345 := by decide

end ProximityGap.ContactHighSites
