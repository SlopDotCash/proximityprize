/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PoleCollisionBudget
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subtracting compulsory roots from an evaluation collision count

For each candidate label, mark `r` sites from a common set `V`. Each pair
pays for both its collisions on the trial set and its common marked sites
from the same degree bound. Double counting the latter sharpens the
collision inequality by a term quadratic in the number of candidates.
-/

namespace ProximityGap.ReservedCollisionBudget

open Finset
open private pairs loss pay from ArkLib.Research.ProximityGap.Frontier.PoleCollisionBudget

variable {A B I J : Type*} [LinearOrder A] [DecidableEq B] [DecidableEq J]

private theorem twice_choose (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  cases n with
  | zero => decide
  | succ k =>
    have h := Nat.add_one_mul_choose_eq k 1
    rw [Nat.choose_one_right] at h
    change (k + 1) * k = (k + 1).choose 2 * 2 at h
    rw [mul_comm 2, ← h]
    ring

private theorem overlap_sum (S : Finset A) (V : Finset J) (c : A → Finset J)
    {r : ℕ} (hsub : ∀ x ∈ S, c x ⊆ V) (hr : ∀ x ∈ S, (c x).card = r) :
    (S.card * r)^2 ≤ V.card *
      (2 * (∑ z ∈ pairs S, (c z.1 ∩ c z.2).card) + S.card * r) := by
  let U (j : J) := S.filter fun x => j ∈ c x
  have total : (∑ j ∈ V, (U j).card) = S.card * r := by
    calc
      _ = ∑ x ∈ S, (V.filter fun j => j ∈ c x).card := by
        simp only [U, card_filter]
        rw [sum_comm]
      _ = ∑ _ ∈ S, r := by
        apply sum_congr rfl
        intro x hx
        rw [← hr x hx]
        exact congrArg Finset.card (by ext j; simp [and_iff_right_of_imp (fun hj => hsub x hx hj)])
      _ = _ := by simp
  have ov : (∑ z ∈ pairs S, (c z.1 ∩ c z.2).card) =
      ∑ j ∈ V, (U j).card.choose 2 := by
    calc
      _ = ∑ z ∈ pairs S, (V.filter fun j => j ∈ c z.1 ∧ j ∈ c z.2).card := by
        apply sum_congr rfl
        intro z hz
        have hx := (mem_product.mp (mem_filter.mp hz).1).1
        apply congrArg Finset.card
        ext j
        simp only [mem_filter, mem_inter]
        exact ⟨fun h => ⟨hsub z.1 hx h.1, h⟩, fun h => h.2⟩
      _ = ∑ j ∈ V, ((pairs S).filter fun z => j ∈ c z.1 ∧ j ∈ c z.2).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro j _
        rw [← card_product_filter_lt]
        apply congrArg Finset.card
        ext z
        simp only [pairs, U, mem_filter, mem_product]
        tauto
  have cs := sq_sum_le_card_mul_sum_sq (s := V) (f := fun j => (U j).card)
  rw [total, Nat.cast_id] at cs
  rw [ov]
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  conv_rhs =>
    rw [← total, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => (twice_choose _).symm)

/-- Collision bound after accounting for pairs already agreeing on reserved sites.
The site set for trials and that for the marks may have different types. -/
theorem count (S : Finset A) (T : Finset I) (V : Finset J)
    (f : I → A → B) (c : A → Finset J) {b d r : ℕ}
    (hsub : ∀ x ∈ S, c x ⊆ V) (hr : ∀ x ∈ S, (c x).card = r)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card + (c x ∩ c y).card ≤ d)
    (bad : ∀ i ∈ T, (S.image (f i)).card ≤ b) :
    2 * V.card * T.card * (S.card - b) + (S.card * r)^2 + V.card * S.card * d ≤
      V.card * (S.card^2 * d + S.card * r) := by
  have collisions : T.card * (S.card - b) ≤
      ∑ z ∈ pairs S, (T.filter fun i => f i z.1 = f i z.2).card := by
    calc
      _ = ∑ _ ∈ T, (S.card - b) := by simp
      _ ≤ ∑ i ∈ T, (loss S (f i)).card := by
        refine sum_le_sum fun i hi => ?_
        have h := pay S (f i)
        have := bad i hi
        omega
      _ = _ := by
        simp only [loss, card_filter]
        rw [sum_comm]
  have combined : T.card * (S.card - b) + (∑ z ∈ pairs S, (c z.1 ∩ c z.2).card) ≤
      S.card.choose 2 * d := by
    refine (Nat.add_le_add_right collisions _).trans ?_
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ pairs S, d := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hm, hlt⟩ := mem_filter.mp hz
        exact hpair _ (mem_product.mp hm).1 _ (mem_product.mp hm).2 hlt.ne
      _ = _ := by simp [pairs, card_product_filter_lt]
  have h := overlap_sum S V c hsub hr
  have h₂ := Nat.mul_le_mul_left (2 * V.card) combined
  have h₃ := congrArg (fun x : ℕ => V.card * x * d) (twice_choose S.card)
  linarith only [h, h₂, h₃]

end ProximityGap.ReservedCollisionBudget

#print axioms ProximityGap.ReservedCollisionBudget.count
