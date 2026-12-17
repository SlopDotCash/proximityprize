/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Average derivative order on a down-set

For each coordinate, the sum of its exponents is bounded by the sum of
the unused order allowances. Summing this comparison yields inequality
(2) of the Hermite trajectory rank argument, including empty down-sets.
-/

namespace ProximityGap.HermiteDownset

open Finset

variable {ι : Type*} [Fintype ι]

/-- Total differential order of a multiindex. -/
def order (a : ι → ℕ) : ℕ := ∑ i, a i

/-- In each coordinate the mean exponent is at most the mean slack.
Send the weight at a positive exponent to its immediate predecessor. -/
theorem coordinate_le_slack {S : Finset (ι → ℕ)} {h : ℕ}
    (down : ∀ b ∈ S, ∀ a : ι → ℕ, (∀ j, a j ≤ b j) → a ∈ S)
    (cap : ∀ a ∈ S, order a ≤ h) (i : ι) :
    ∑ a ∈ S, a i ≤ ∑ a ∈ S, (h - order a) := by
  classical
  let pred (b : ι → ℕ) (j : ι) := if j = i then b j - 1 else b j
  let U := S.filter fun b => 0 < b i
  have sub : U.image pred ⊆ S := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    apply down b (mem_filter.mp hb).1
    intro j
    unfold pred
    split <;> omega
  have recover (b : ι → ℕ) (hb : b ∈ U) (j : ι) :
      pred b j + (if j = i then 1 else 0) = b j := by
    have pos := (mem_filter.mp hb).2
    by_cases hj : j = i
    · subst j
      simp [pred, Nat.sub_add_cancel pos]
    · simp [pred, hj]
  have inj : Set.InjOn pred U := by
    intro b hb c hc eq
    funext j
    rw [← recover b hb j, ← recover c hc j, eq]
  let w (a : ι → ℕ) := (a i + 1) * (h - order a)
  let v (b : ι → ℕ) := b i * (h - order b + 1)
  have bound : ∑ b ∈ S, v b ≤ ∑ a ∈ S, w a := by
    calc
      _ = ∑ b ∈ U, v b := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro b hb hnot
        have zero : b i = 0 := by
          by_contra! ne
          exact hnot (mem_filter.mpr ⟨hb, Nat.pos_of_ne_zero ne⟩)
        simp [v, zero]
      _ = ∑ a ∈ U.image pred, w a := by
        rw [sum_image inj]
        refine sum_congr rfl ?_
        intro b hb
        have step : order (pred b) + 1 = order b := by
          have eq := sum_congr (s₁ := univ) rfl (fun j _ => recover b hb j)
          simpa [order, sum_add_distrib] using eq
        have hi : pred b i + 1 = b i := by simpa using recover b hb i
        have le := cap b (mem_filter.mp hb).1
        have slack : h - order (pred b) = h - order b + 1 := by omega
        unfold w v
        rw [hi, slack]
      _ ≤ _ := sum_le_sum_of_subset sub
  simp only [v, w, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
    sum_add_distrib] at bound
  exact Nat.le_of_add_le_add_left bound

/-- The average total order in a down-set of dimension d is at most d h / (d + 1). -/
theorem order_sum_le {S : Finset (ι → ℕ)} {h : ℕ}
    (down : ∀ b ∈ S, ∀ a : ι → ℕ, (∀ j, a j ≤ b j) → a ∈ S)
    (cap : ∀ a ∈ S, order a ≤ h) :
    (Fintype.card ι + 1) * (∑ a ∈ S, order a) ≤ Fintype.card ι * h * S.card := by
  have bound := sum_le_sum (s := univ) (fun i _ => coordinate_le_slack down cap i)
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at bound
  have total : (∑ a ∈ S, order a) + (∑ a ∈ S, (h - order a)) = h * S.card := by
    rw [← sum_add_distrib, sum_congr rfl (fun a ha => Nat.add_sub_of_le (cap a ha)),
      sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← total, Nat.mul_add]
  exact Nat.add_le_add_left bound _

/-- Aggregate over an arbitrary finite set of words with s + 1 jet coordinates. -/
theorem hermite_bound {W : Type*} {s h : ℕ} (words : Finset W)
    (rows : W → Finset (Fin (s + 1) → ℕ))
    (down : ∀ f ∈ words, ∀ b ∈ rows f, ∀ a : Fin (s + 1) → ℕ,
      (∀ j, a j ≤ b j) → a ∈ rows f)
    (cap : ∀ f ∈ words, ∀ a ∈ rows f, order a ≤ h) :
    (s + 2) * (∑ f ∈ words, ∑ a ∈ rows f, order a) ≤
      (s + 1) * h * ∑ f ∈ words, (rows f).card := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun f hf => ?_
  simpa using order_sum_le (down f hf) (cap f hf)

/-- Charge the common part of the scaled costs to the total degree
and charge the excess at each coordinate to the available slack. -/
theorem weighted_of_slack {m t : ι → ℕ} {B c L N : ℕ}
    (floorCost : ∀ i, B ≤ c * m i)
    (budget : ∑ i, (c * m i - B) ≤ B)
    (slack : ∀ i, t i ≤ L) (total : (∑ i, t i) + L ≤ N) :
    c * (∑ i, m i * t i) ≤ B * N := by
  calc
    _ = ∑ i, (B * t i + (c * m i - B) * t i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_sub_of_le (floorCost i)]
    _ ≤ ∑ i, (B * t i + (c * m i - B) * L) := by
      exact sum_le_sum fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ (slack i)) _
    _ = B * (∑ i, t i) + (∑ i, (c * m i - B)) * L := by
      rw [sum_add_distrib, mul_sum, sum_mul]
    _ ≤ B * (∑ i, t i) + B * L := Nat.add_le_add_left (Nat.mul_le_mul_right _ budget) _
    _ ≤ B * N := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ total

/-- Weighted mean inequality for a single down-set. -/
theorem weighted_order_sum_le {S : Finset (ι → ℕ)} {h B c : ℕ} {m : ι → ℕ}
    (down : ∀ b ∈ S, ∀ a : ι → ℕ, (∀ j, a j ≤ b j) → a ∈ S)
    (cap : ∀ a ∈ S, order a ≤ h)
    (floorCost : ∀ i, B ≤ c * m i) (budget : ∑ i, (c * m i - B) ≤ B) :
    c * (∑ a ∈ S, ∑ i, m i * a i) ≤ B * h * S.card := by
  rw [sum_comm, Nat.mul_assoc B]
  simp_rw [← mul_sum]
  apply weighted_of_slack floorCost budget (coordinate_le_slack down cap)
  rw [sum_comm]
  change (∑ a ∈ S, order a) + _ ≤ _
  rw [← sum_add_distrib, sum_congr rfl (fun a ha => Nat.add_sub_of_le (cap a ha)),
    sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

private theorem four_floor {g : ℕ} (hg : 10 ≤ g) (i : Fin 5) :
    5 * (g + 2) ≤ 6 * (g + i.val) := by omega

private theorem four_budget {g : ℕ} (hg : 10 ≤ g) :
    ∑ i : Fin 5, (6 * (g + i.val) - 5 * (g + 2)) ≤ 5 * (g + 2) := by
  simp [Fin.sum_univ_succ]
  omega

/-- Fourth-order costs g through g + 4 have excess budget 5(g + 2). -/
theorem four_of_slack {t : Fin 5 → ℕ} {g L N : ℕ} (hg : 10 ≤ g)
    (slack : ∀ i, t i ≤ L) (total : (∑ i, t i) + L ≤ N) :
    6 * (∑ i : Fin 5, (g + i.val) * t i) ≤ 5 * (g + 2) * N :=
  weighted_of_slack (m := fun i => g + i.val) (four_floor hg) (four_budget hg)
    slack total

/-- Sum the weighted comparison over all word labels. -/
theorem hermite_weighted {W : Type*} {h B c : ℕ} {m : ι → ℕ}
    (floorCost : ∀ i, B ≤ c * m i) (budget : ∑ i, (c * m i - B) ≤ B)
    (words : Finset W) (rows : W → Finset (ι → ℕ))
    (down : ∀ f ∈ words, ∀ b ∈ rows f, ∀ a : ι → ℕ,
      (∀ j, a j ≤ b j) → a ∈ rows f)
    (cap : ∀ f ∈ words, ∀ a ∈ rows f, order a ≤ h) :
    c * (∑ f ∈ words, ∑ a ∈ rows f, ∑ i, m i * a i) ≤
      B * h * ∑ f ∈ words, (rows f).card := by
  have bound := sum_le_sum (s := words) fun f hf =>
    weighted_order_sum_le (down f hf) (cap f hf) floorCost budget
  rw [← mul_sum, ← mul_sum] at bound
  exact bound

/-- Aggregate the weighted fourth-order estimate over the selected rows of all words. -/
theorem hermite_four {W : Type*} {g h : ℕ} (hg : 10 ≤ g) (words : Finset W)
    (rows : W → Finset (Fin 5 → ℕ))
    (down : ∀ f ∈ words, ∀ b ∈ rows f, ∀ a : Fin 5 → ℕ,
      (∀ j, a j ≤ b j) → a ∈ rows f)
    (cap : ∀ f ∈ words, ∀ a ∈ rows f, order a ≤ h) :
    6 * (∑ f ∈ words, ∑ a ∈ rows f, ∑ i : Fin 5, (g + i.val) * a i) ≤
      5 * (g + 2) * h * ∑ f ∈ words, (rows f).card :=
  hermite_weighted (m := fun i : Fin 5 => g + i.val) (c := 6) (B := 5 * (g + 2))
    (four_floor hg) (four_budget hg) words rows down cap

#print axioms hermite_weighted
#print axioms weighted_of_slack
#print axioms weighted_order_sum_le
#print axioms four_of_slack
#print axioms hermite_four
#print axioms coordinate_le_slack
#print axioms order_sum_le
#print axioms hermite_bound

end ProximityGap.HermiteDownset
