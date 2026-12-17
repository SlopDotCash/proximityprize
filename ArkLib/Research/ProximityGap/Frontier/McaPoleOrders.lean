/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaSplitChart
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-! # A common evaluation point pays for all poles of split roots

Test a nonmonic polynomial at one constant outside the residues of its
roots. Negative orders of the factors there are paid for by its leading
coefficient. Each pole can occur exactly twice per other root in the
ordered product of differences.
-/

set_option autoImplicit false
namespace ProximityGap.McaPoleOrders
open Finset Polynomial McaRootPackets

variable {ι E F : Type*} [Field E] [Field F]

/-- A simultaneous constant may be chosen outside all forbidden residues. -/
theorem avoid [Infinite F] (s : Finset ι) (r : ι → E) (ν : AddValuation E (WithTop ℚ))
    (c : F → E) (hc : ∀ x y, x ≠ y → ν (c x - c y) = 0) :
    ∃ x, ∀ i ∈ s, ν (c x - r i) ≤ 0 := by
  classical
  let bad := fun i x => 0 < ν (c x - r i)
  have uniq : ∀ i x y, bad i x → bad i y → x = y := by
    intro i x y hx hy
    by_contra ne
    have h := lt_of_lt_of_le (lt_min hx hy) (ν.map_sub (c x - r i) (c y - r i))
    rw [sub_sub_sub_cancel_right, hc x y ne] at h
    exact lt_irrefl _ h
  have pick : ∀ i, ∃ x, ∀ y, bad i y → x = y := by
    intro i
    by_cases h : ∃ x, bad i x
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun y => uniq i x y hx⟩
    · exact ⟨0, fun y hy => (h ⟨y, hy⟩).elim⟩
  choose b hb using pick
  obtain ⟨x, hx⟩ := (s.image b).exists_notMem
  exact ⟨x, fun i hi => le_of_not_gt fun h => hx (mem_image.mpr ⟨i, hi, hb i x h⟩)⟩

private theorem min_add (x y a b : ℚ) (ha : a ≤ 0) (hb : b ≤ 0) :
    min x y + (a + b) ≤ min (x + a) (y + b) := by
  apply le_min
  · linarith [min_le_left x y]
  · linarith [min_le_right x y]

/-- Every pole order appears in both positions in the off-diagonal sum. -/
theorem shifted [DecidableEq ι] (s : Finset ι) (x m : ι → ℚ) (hm : ∀ i ∈ s, m i ≤ 0) :
    pairOrder s x + ((2 * s.card - 2 : ℕ) : ℚ) * ∑ i ∈ s, m i ≤
      pairOrder s (fun i => x i + m i) := by
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he, pairOrder]
  have hp := card_pos.mpr hn
  have ident : ∑ i ∈ s, ∑ j ∈ s.erase i, (m i + m j) =
      ((2 * s.card - 2 : ℕ) : ℚ) * ∑ i ∈ s, m i := by
    have row : ∀ i ∈ s, ∑ j ∈ s.erase i, (m i + m j) =
        ((s.card : ℚ) - 1) * m i + ((∑ j ∈ s, m j) - m i) := by
      intro i hi
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
        Nat.cast_sub hp, Nat.cast_one]
      exact congrArg _ (eq_sub_of_add_eq (sum_erase_add _ m hi))
    rw [sum_congr rfl row, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
      nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ 2 * s.card)]
    push_cast
    ring
  rw [← ident, pairOrder, pairOrder, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun j hj => min_add _ _ _ _ (hm i hi) (hm j (mem_of_mem_erase hj))

private theorem value_prod (s : Finset ι) (ν : AddValuation E (WithTop ℚ))
    (r : ι → E) (m : ι → ℚ) (hm : ∀ i ∈ s, (m i : WithTop ℚ) = ν (r i)) :
    ((∑ i ∈ s, m i : ℚ) : WithTop ℚ) = ν (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, WithTop.coe_add, ν.map_mul, hm i (mem_insert_self _ _),
      ih (fun j hj => hm j (mem_insert_of_mem hj))]

/-- An integral evaluation of the *whole* split polynomial suffices.
Only roots with a positive claimed order require an input lower bound. -/
theorem compensate (s : Finset ι) (ν : AddValuation E (WithTop ℚ))
    (r : ι → E) (x : ι → ℚ) (a u : E) (ha : a ≠ 0) (hu : 0 ≤ ν u)
    (hx : ∀ i ∈ s, 0 < x i → (x i : WithTop ℚ) ≤ ν (r i))
    (avoidance : ∀ i ∈ s, ν (u - r i) ≤ 0)
    (test : 0 ≤ ν (a * ∏ i ∈ s, (u - r i))) [DecidableEq ι] :
    (pairOrder s x : WithTop ℚ) ≤
      (2 * s.card - 2) • ν a + ν (signedDisc s r) := by
  have ex : ∀ i ∈ s, ∃ d : ℚ, (d : WithTop ℚ) = ν (u - r i) := by
    intro i hi
    have h0 : (0 : WithTop ℚ) < ⊤ := WithTop.coe_lt_top (0 : ℚ)
    exact WithTop.ne_top_iff_exists.mp ((avoidance i hi).trans_lt h0).ne
  choose! m hm using ex
  obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp ((ν.ne_top_iff).mpr ha)
  rw [ν.map_mul, ← hl, ← value_prod s ν (fun i => u - r i) m hm, ← WithTop.coe_add] at test
  have hbudget : 0 ≤ l + ∑ i ∈ s, m i := WithTop.coe_le_coe.mp test
  have neg : ∀ i ∈ s, m i ≤ 0 := by
    intro i hi
    exact WithTop.coe_le_coe.mp ((hm i hi).trans_le (avoidance i hi))
  have bound : ∀ i ∈ s, ((x i + m i : ℚ) : WithTop ℚ) ≤ ν (r i) := by
    intro i hi
    by_cases h : 0 < x i
    · exact (WithTop.coe_le_coe.mpr (add_le_of_nonpos_right (neg i hi))).trans (hx i hi h)
    · have h1 := ν.map_sub u (u - r i)
      rw [sub_sub_cancel, min_eq_right ((avoidance i hi).trans hu), ← hm i hi] at h1
      exact (WithTop.coe_le_coe.mpr (add_le_of_nonpos_left (not_lt.mp h))).trans h1
  rw [← hl, ← WithTop.coe_nsmul, nsmul_eq_mul]
  refine le_trans ?_ (add_le_add_right (pairOrder_le s ν r _ bound) _)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  linarith only [shifted s x m neg, mul_nonneg
    (Nat.cast_nonneg (α := ℚ) (2 * s.card - 2)) hbudget]

/-- The pole correction in the discriminant identity suffices even at
a site where the leading coefficient vanishes. No shear or unit
leading coefficient is required. The field of constants here is the
coefficient field after adjoining the free scalar. -/
theorem root_bound [Infinite F] (P : F[X][X]) (hd : P.discr ≠ 0)
    (hdeg : 0 < P.natDegree) (y z : F) (φ : F[X] →+* E)
    (ν : AddValuation E (WithTop ℚ))
    (hparam : ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ))
    (hunits : ∀ q : F[X], q.eval y ≠ 0 → ν (φ q) = 0)
    (s : Finset ι) (r : ι → E) (x : ι → ℚ) [DecidableEq ι]
    (hx : ∀ i ∈ s, 0 < x i → (x i : WithTop ℚ) ≤ ν (r i))
    (hsplit : P.map φ = C (φ P.leadingCoeff) * ∏ i ∈ s, (X - C (r i + φ (C z)))) :
    pairOrder s x ≤ (P.discr.rootMultiplicity y : ℚ) := by
  have hzero : ∀ f : F[X], 0 ≤ ν (φ f) := by
    intro f
    by_cases h : f = 0
    · simp [h]
    · rw [order_map _ h y φ ν hparam hunits, ← WithTop.coe_natCast]
      exact WithTop.coe_le_coe.mpr (Nat.cast_nonneg (α := ℚ) _)
  have hc : φ P.leadingCoeff ≠ 0 := by
    apply ν.ne_top_iff.mp
    rw [order_map _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg)) y φ ν
      hparam hunits, ← WithTop.coe_natCast]
    exact WithTop.coe_ne_top
  have hcard : s.card = P.natDegree := by
    have h := natDegree_map_of_leadingCoeff_ne_zero φ hc
    rw [hsplit, natDegree_C_mul hc, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)] at h
    simpa only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using h
  obtain ⟨t, ht⟩ := avoid s r ν (fun a : F => φ (C a)) (by
    intro a b h
    rw [← map_sub, ← map_sub]
    exact hunits _ (by simpa using sub_ne_zero.mpr h))
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_natCast, split_chart_order_sum P hdeg hd y φ ν hparam hunits hc
    s r (φ (C z)) hsplit, ← hcard]
  refine compensate s ν r x _ (φ (C t)) hc (hzero _) hx ht ?_
  have h := hzero (P.eval (C t + C z))
  rw [← eval_map_apply, hsplit, eval_mul, eval_C, eval_prod, map_add] at h
  simpa only [eval_sub, eval_X, eval_C, add_sub_add_right_eq_sub] using h

#print axioms compensate
#print axioms root_bound

end ProximityGap.McaPoleOrders
