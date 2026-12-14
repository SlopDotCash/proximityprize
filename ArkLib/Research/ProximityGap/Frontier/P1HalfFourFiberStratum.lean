/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.P1HalfAllocationDefect

/-! # Hole strata of the first two half-rate counts and the four-fiber stratum

By `P1HalfFourHeadAllocationIff` an overrun at `268,435,457 + j` errors (`j ≤ 17,605,042`) is a
four-head allocation with cores of size at least `T = 805,306,366 - j`. This module records:

* `holes_identity`: the exact conservation law
  `Σ_{i≠j} |K_i ∩ K_j| + 6n = 4 Σ_i |K_i| + 6 |holes| + 2 #{m = 1} + 2 #{m = 4}` for every
  allocation, where `m(x)` counts the occupied cores containing `x`.
* `holes_of_over_budget`: every such overrun has an allocation with
  `1 ≤ |holes|` and `3 |holes| ≤ 4 + 8 j`. At the first open count (`j = 0`) there is exactly
  one hole; at the second (`j = 1`, `268,435,458` errors) there are between one and four.
* `over_budget_of_four_fiber_pencil`: the top stratum at the second count is realized by a
  pencil with **four full fibers of degree `2^28 - 1`**: four pairwise disjoint sets of
  `268,435,455` coordinates whose monic locators span a two-dimensional space give a received
  pair with at least `2^30 + 12` bad scalars at `268,435,458` errors, on every injective domain of
  length `2^30` over a field with more than `(2^30 + 12)^2` elements.

* `four_fiber_pencil_of_four_holes`: conversely, an allocation with cores of size at least
  `805,306,365` and exactly four holes is such a pencil: all slacks in `holes_identity` vanish,
  every non-hole coordinate is missed by exactly one head, the four missed-head classes have
  `268,435,455` elements, each difference `f_i - f_j` is a nonzero multiple of the two
  complementary class locators, and two triangle relations put all four locators in one pencil.

Together the last two theorems identify the four-hole stratum of the second count exactly.
-/

set_option autoImplicit false

noncomputable section

namespace ArkLib.ProximityGap.Frontier.P1HalfFourFiberStratum

open Polynomial Finset Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge
open P1HalfFourHeadAllocationIff
open _root_.ProximityGap.FourHeadPartitionAllocation
  (occupiedCore capacity ordinary holes background)
open scoped NNReal ENNReal

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I]
  [DecidableEq I]

omit [Fintype F] [Nonempty I] in
/-- **Exact hole conservation.** For every allocation, with `m(x)` the number of occupied cores
containing `x`, the ordered off-diagonal core intersections satisfy
`Σ_{i ≠ j} |K_i ∩ K_j| + 6n = 4 Σ_i |K_i| + 6 |holes| + 2 #{m = 1} + 2 #{m = 4}`. -/
theorem holes_identity (dom : I ↪ F) (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)) :
    (∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (occupiedCore dom f choice i ∩ occupiedCore dom f choice j).card) +
      6 * Fintype.card I =
    4 * ∑ i : Fin 4, (occupiedCore dom f choice i).card + 6 * (holes choice).card +
      2 * (univ.filter fun x => (univ.filter fun i : Fin 4 =>
        x ∈ occupiedCore dom f choice i).card = 1).card +
      2 * (univ.filter fun x => (univ.filter fun i : Fin 4 =>
        x ∈ occupiedCore dom f choice i).card = 4).card := by
  classical
  let K := occupiedCore dom f choice
  let m : I → ℕ := fun x => (univ.filter fun i : Fin 4 => x ∈ K i).card
  have hm4 (x : I) : m x ≤ 4 := (card_le_univ _).trans_eq (by simp)
  have hm0 (x : I) (hx : x ∈ holes choice) : m x = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro i _ hxi
    have h1 := (mem_filter.mp hxi).2.1
    rw [(mem_filter.mp hx).2] at h1
    simp at h1
  have hm1 (x : I) (hx : x ∉ holes choice) : 1 ≤ m x := by
    cases hc : choice x with
    | none => exact absurd (show x ∈ holes choice from mem_filter.mpr ⟨mem_univ _, hc⟩) hx
    | some i0 =>
      apply card_pos.mpr
      refine ⟨i0, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, ?_⟩⟩⟩
      unfold background
      rw [hc, Option.getD_some]
  have hlocal (x : I) : m x ^ 2 + 6 = 5 * m x + 6 * (if x ∈ holes choice then 1 else 0) +
      2 * (if m x = 1 then 1 else 0) + 2 * (if m x = 4 then 1 else 0) := by
    by_cases hx : x ∈ holes choice
    · rw [hm0 x hx, ite_eq_left hx]
      norm_num
    · rw [ite_eq_right hx]
      have h1 := hm1 x hx
      have h4 := hm4 x
      have key : ∀ v : ℕ, 1 ≤ v → v ≤ 4 → v ^ 2 + 6 = 5 * v + 6 * 0 +
          2 * (if v = 1 then 1 else 0) + 2 * (if v = 4 then 1 else 0) := by
        intro v hv1 hv4
        interval_cases v <;> simp
      exact key (m x) h1 h4
  have hsum := congrArg (fun g : I → ℕ => ∑ x : I, g x) (funext hlocal)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  have hholes : (∑ x : I, if x ∈ holes choice then 1 else 0) = (holes choice).card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  have h1c : (∑ x : I, if m x = 1 then 1 else 0) = (univ.filter fun x => m x = 1).card := by
    rw [card_filter]
  have h4c : (∑ x : I, if m x = 4 then 1 else 0) = (univ.filter fun x => m x = 4).card := by
    rw [card_filter]
  rw [hholes, h1c, h4c] at hsum
  have hsum_m : (∑ i : Fin 4, (K i).card) = ∑ x : I, m x :=
    ArkLib.Coverage.sum_card_eq_sum_degree K
  have hsum_sq : (∑ i : Fin 4, ∑ j : Fin 4, (K i ∩ K j).card) = ∑ x : I, m x ^ 2 :=
    ArkLib.ProximityGap.Frontier.FSMBCoreAbsorptionLadder.sum_inter_card_eq_sum_degree_sq K
  have hsplit : (∑ i : Fin 4, ∑ j : Fin 4, (K i ∩ K j).card) =
      ∑ i : Fin 4, (K i).card + ∑ i : Fin 4, ∑ j ∈ univ.erase i, (K i ∩ K j).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_sum_erase univ (fun j => (K i ∩ K j).card) (mem_univ i), inter_self]
  change (∑ i : Fin 4, ∑ j ∈ univ.erase i, (K i ∩ K j).card) + 6 * Fintype.card I =
    4 * ∑ i : Fin 4, (K i).card + 6 * (holes choice).card +
      2 * (univ.filter fun x => m x = 1).card + 2 * (univ.filter fun x => m x = 4).card
  omega

/-- **Hole strata.** An overrun at `268,435,457 + j` errors has an allocation with between one
and `(4 + 8 j)/3` holes. -/
theorem holes_of_over_budget {p : ℕ} [CharP F p] (hp : 6404 < p) (dom : I ↪ F)
    (hn : Fintype.card I = 1073741824) {j : ℕ} (hj : j ≤ 17605042)
    (u : WordStack F (Fin 2) I)
    (hG : 1073741824 < (badScalars dom 536870912 (radius j) u).card) :
    ∃ (f : Fin 4 → F[X]) (choice : I → Option (Fin 4)),
      f 0 = 0 ∧ Function.Injective f ∧ (∀ i, (f i).natDegree ≤ 536870910) ∧
      (∀ i, 805306366 - j ≤ (occupiedCore dom f choice i).card) ∧
      1073741824 < capacity dom f choice ∧
      1 ≤ (holes choice).card ∧ 3 * (holes choice).card ≤ 4 + 8 * j := by
  obtain ⟨f, choice, h0, hinj, hdeg, hcore, hcap⟩ :=
    allocation_of_over_budget hp dom hn hj u hG
  have hb := holes_bound dom f choice hinj hdeg hcore
  have hc := capacity_le_holes dom f choice
  rw [hn] at hb hc hcap
  exact ⟨f, choice, h0, hinj, fun i => by have := hdeg i; omega, hcore, hcap, by omega,
    by omega⟩

/-- The monic locator of a coordinate set. -/
def loc (dom : I ↪ F) (S : Finset I) : F[X] :=
  ∏ x ∈ S, (Polynomial.X - Polynomial.C (dom x))

omit [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I] [DecidableEq I] in
theorem loc_eval_eq_zero_iff (dom : I ↪ F) (S : Finset I) (x : I) :
    (loc dom S).eval (dom x) = 0 ↔ x ∈ S := by
  unfold loc
  rw [eval_prod, prod_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at he
    rwa [dom.injective he]
  · intro hx
    exact ⟨x, hx, by rw [eval_sub, eval_X, eval_C, sub_self]⟩

omit [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I] [DecidableEq I] in
theorem loc_monic (dom : I ↪ F) (S : Finset I) : (loc dom S).Monic :=
  monic_prod_of_monic _ _ fun x _ => monic_X_sub_C (dom x)

omit [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I] [DecidableEq I] in
theorem loc_natDegree (dom : I ↪ F) (S : Finset I) : (loc dom S).natDegree = S.card := by
  unfold loc
  rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C (dom x)]
  simp

/-- Keep the finite case split independent of polynomial evaluation. -/
private theorem injective_of_six_ne {α : Type*} (g : Fin 4 → α)
    (d01 : g 0 ≠ g 1) (d02 : g 0 ≠ g 2) (d03 : g 0 ≠ g 3)
    (d12 : g 1 ≠ g 2) (d13 : g 1 ≠ g 3) (d23 : g 2 ≠ g 3) :
    Function.Injective g := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (d01 hij).elim
  · exact (d02 hij).elim
  · exact (d03 hij).elim
  · exact (d01 hij.symm).elim
  · rfl
  · exact (d12 hij).elim
  · exact (d13 hij).elim
  · exact (d02 hij.symm).elim
  · exact (d12 hij.symm).elim
  · rfl
  · exact (d23 hij).elim
  · exact (d03 hij.symm).elim
  · exact (d13 hij.symm).elim
  · exact (d23 hij.symm).elim
  · rfl

set_option maxHeartbeats 800000 in
/-- **The four-fiber stratum at `268,435,458` errors.** Four pairwise disjoint sets of
`268,435,455` coordinates whose locators lie in one pencil give a received pair with at least
`2^30 + 12` bad scalars at `268,435,458` errors. -/
theorem over_budget_of_four_fiber_pencil (dom : I ↪ F) (hn : Fintype.card I = 1073741824)
    (hF : 1073741836 ^ 2 < Fintype.card F) (S : Fin 4 → Finset I)
    (hcard : ∀ i, (S i).card = 268435455)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (α β γ δ : F)
    (h2 : loc dom (S 2) = C α * loc dom (S 0) + C β * loc dom (S 1))
    (h3 : loc dom (S 3) = C γ * loc dom (S 0) + C δ * loc dom (S 1)) :
    ∃ u : WordStack F (Fin 2) I,
      1073741836 ≤ (badScalars dom 536870912 (radius 1) u).card := by
  classical
  let L (i : Fin 4) := loc dom (S i)
  have hz (i : Fin 4) (x : I) : (L i).eval (dom x) = 0 ↔ x ∈ S i := loc_eval_eq_zero_iff dom _ x
  have hne (i : Fin 4) : (S i).Nonempty := by
    rw [← card_pos, hcard]; norm_num
  have hdis (i j : Fin 4) (hij : i ≠ j) (x : I) (hx : x ∈ S i) : x ∉ S j :=
    disjoint_left.mp (hdisj i j hij) hx
  have e2 (x : I) : (L 2).eval (dom x) = α * (L 0).eval (dom x) + β * (L 1).eval (dom x) := by
    have := congrArg (eval (dom x)) h2
    simpa [L, eval_add, eval_mul, eval_C] using this
  have e3 (x : I) : (L 3).eval (dom x) = γ * (L 0).eval (dom x) + δ * (L 1).eval (dom x) := by
    have := congrArg (eval (dom x)) h3
    simpa [L, eval_add, eval_mul, eval_C] using this
  -- nonvanishing of the pencil coordinates
  have hα : α ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne 1
    have h := e2 x
    rw [h0, (hz 1 x).mpr hx] at h
    simp at h
    exact hdis 1 2 (by decide) x hx ((hz 2 x).mp h)
  have hβ : β ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne 0
    have h := e2 x
    rw [h0, (hz 0 x).mpr hx] at h
    simp at h
    exact hdis 0 2 (by decide) x hx ((hz 2 x).mp h)
  have hγ : γ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne 1
    have h := e3 x
    rw [h0, (hz 1 x).mpr hx] at h
    simp at h
    exact hdis 1 3 (by decide) x hx ((hz 3 x).mp h)
  have hδ : δ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne 0
    have h := e3 x
    rw [h0, (hz 0 x).mpr hx] at h
    simp at h
    exact hdis 0 3 (by decide) x hx ((hz 3 x).mp h)
  have hdet : β * γ - α * δ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne 2
    have h2x := e2 x
    have h3x := e3 x
    rw [(hz 2 x).mpr hx] at h2x
    have hl3 : β * (L 3).eval (dom x) = 0 := by
      rw [h3x]
      linear_combination (-δ) * h2x + (L 0).eval (dom x) * h0
    have h30 : (L 3).eval (dom x) = 0 := (mul_eq_zero.mp hl3).resolve_left hβ
    exact hdis 2 3 (by decide) x hx ((hz 3 x).mp h30)
  -- the four polynomials
  let f : Fin 4 → F[X] := ![0, L 2 * L 3, C β * (L 1 * L 3), C δ * (L 1 * L 2)]
  have hf_eval (x : I) :
      (f 0).eval (dom x) = 0 ∧
      (f 1).eval (dom x) = (L 2).eval (dom x) * (L 3).eval (dom x) ∧
      (f 2).eval (dom x) = β * ((L 1).eval (dom x) * (L 3).eval (dom x)) ∧
      (f 3).eval (dom x) = δ * ((L 1).eval (dom x) * (L 2).eval (dom x)) := by
    refine ⟨by simp [f], by simp [f], by simp [f], by simp [f]⟩
  have hdegL (i : Fin 4) : (L i).natDegree = 268435455 := (loc_natDegree dom _).trans (hcard i)
  have hdeg (i : Fin 4) : (f i).natDegree + 2 ≤ 536870912 := by
    fin_cases i
    · simp [f]
    · change (L 2 * L 3).natDegree + 2 ≤ 536870912
      have := natDegree_mul_le (p := L 2) (q := L 3)
      rw [hdegL, hdegL] at this
      omega
    · change (C β * (L 1 * L 3)).natDegree + 2 ≤ 536870912
      have h1 := natDegree_C_mul_le β (L 1 * L 3)
      have := natDegree_mul_le (p := L 1) (q := L 3)
      rw [hdegL, hdegL] at this
      omega
    · change (C δ * (L 1 * L 2)).natDegree + 2 ≤ 536870912
      have h1 := natDegree_C_mul_le δ (L 1 * L 2)
      have := natDegree_mul_le (p := L 1) (q := L 2)
      rw [hdegL, hdegL] at this
      omega
  -- values on each fiber and at the holes
  have hLne (l : Fin 4) (x : I) (hx : x ∉ S l) : (L l).eval (dom x) ≠ 0 :=
    fun h => hx ((hz l x).mp h)
  have fib0 (x : I) (hx : x ∈ S 0) : (f 2).eval (dom x) = (f 1).eval (dom x) ∧
      (f 3).eval (dom x) = (f 1).eval (dom x) ∧ (f 0).eval (dom x) ≠ (f 1).eval (dom x) := by
    obtain ⟨v0, v1, v2, v3⟩ := hf_eval x
    have hl0 : (L 0).eval (dom x) = 0 := (hz 0 x).mpr hx
    have a2 : (L 2).eval (dom x) = β * (L 1).eval (dom x) := by rw [e2, hl0]; ring
    have a3 : (L 3).eval (dom x) = δ * (L 1).eval (dom x) := by rw [e3, hl0]; ring
    have hL1 := hLne 1 x (hdis 0 1 (by decide) x hx)
    refine ⟨by rw [v2, v1, a2, a3]; ring, by rw [v3, v1, a2, a3]; ring, ?_⟩
    rw [v0, v1, a2, a3]
    intro h
    have : β * δ * ((L 1).eval (dom x) * (L 1).eval (dom x)) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact (mul_ne_zero hβ hδ) h1
    · exact hL1 ((mul_self_eq_zero).mp h1)
  have fib1 (x : I) (hx : x ∈ S 1) : (f 2).eval (dom x) = (f 0).eval (dom x) ∧
      (f 3).eval (dom x) = (f 0).eval (dom x) ∧ (f 1).eval (dom x) ≠ (f 0).eval (dom x) := by
    obtain ⟨v0, v1, v2, v3⟩ := hf_eval x
    have hl1 : (L 1).eval (dom x) = 0 := (hz 1 x).mpr hx
    have hL2 := hLne 2 x (hdis 1 2 (by decide) x hx)
    have hL3 := hLne 3 x (hdis 1 3 (by decide) x hx)
    refine ⟨by rw [v2, v0, hl1]; ring, by rw [v3, v0, hl1]; ring, ?_⟩
    rw [v1, v0]
    exact mul_ne_zero hL2 hL3
  have fib2 (x : I) (hx : x ∈ S 2) : (f 1).eval (dom x) = (f 0).eval (dom x) ∧
      (f 3).eval (dom x) = (f 0).eval (dom x) ∧ (f 2).eval (dom x) ≠ (f 0).eval (dom x) := by
    obtain ⟨v0, v1, v2, v3⟩ := hf_eval x
    have hl2 : (L 2).eval (dom x) = 0 := (hz 2 x).mpr hx
    have hL1 := hLne 1 x (hdis 2 1 (by decide) x hx)
    have hL3 := hLne 3 x (hdis 2 3 (by decide) x hx)
    refine ⟨by rw [v1, v0, hl2]; ring, by rw [v3, v0, hl2]; ring, ?_⟩
    rw [v2, v0]
    exact mul_ne_zero hβ (mul_ne_zero hL1 hL3)
  have fib3 (x : I) (hx : x ∈ S 3) : (f 1).eval (dom x) = (f 0).eval (dom x) ∧
      (f 2).eval (dom x) = (f 0).eval (dom x) ∧ (f 3).eval (dom x) ≠ (f 0).eval (dom x) := by
    obtain ⟨v0, v1, v2, v3⟩ := hf_eval x
    have hl3 : (L 3).eval (dom x) = 0 := (hz 3 x).mpr hx
    have hL1 := hLne 1 x (hdis 3 1 (by decide) x hx)
    have hL2 := hLne 2 x (hdis 3 2 (by decide) x hx)
    refine ⟨by rw [v1, v0, hl3]; ring, by rw [v2, v0, hl3]; ring, ?_⟩
    rw [v3, v0]
    exact mul_ne_zero hδ (mul_ne_zero hL1 hL2)
  have hole_inj (x : I) (hx : ∀ l, x ∉ S l) :
      Function.Injective (fun i => (f i).eval (dom x)) := by
    obtain ⟨v0, v1, v2, v3⟩ := hf_eval x
    have n0 := hLne 0 x (hx 0)
    have n1 := hLne 1 x (hx 1)
    have n2 := hLne 2 x (hx 2)
    have n3 := hLne 3 x (hx 3)
    have d01 : (f 0).eval (dom x) ≠ (f 1).eval (dom x) := by
      rw [v0, v1]; exact (mul_ne_zero n2 n3).symm
    have d02 : (f 0).eval (dom x) ≠ (f 2).eval (dom x) := by
      rw [v0, v2]; exact (mul_ne_zero hβ (mul_ne_zero n1 n3)).symm
    have d03 : (f 0).eval (dom x) ≠ (f 3).eval (dom x) := by
      rw [v0, v3]; exact (mul_ne_zero hδ (mul_ne_zero n1 n2)).symm
    have d12 : (f 1).eval (dom x) ≠ (f 2).eval (dom x) := by
      rw [v1, v2, e2]
      intro h
      have : α * ((L 0).eval (dom x) * (L 3).eval (dom x)) = 0 := by linear_combination h
      exact mul_ne_zero hα (mul_ne_zero n0 n3) this
    have d13 : (f 1).eval (dom x) ≠ (f 3).eval (dom x) := by
      rw [v1, v3, e3]
      intro h
      have : γ * ((L 0).eval (dom x) * (L 2).eval (dom x)) = 0 := by linear_combination h
      exact mul_ne_zero hγ (mul_ne_zero n0 n2) this
    have d23 : (f 2).eval (dom x) ≠ (f 3).eval (dom x) := by
      rw [v2, v3, e2, e3]
      intro h
      have : (β * γ - α * δ) * ((L 0).eval (dom x) * (L 1).eval (dom x)) = 0 := by
        linear_combination h
      exact mul_ne_zero hdet (mul_ne_zero n0 n1) this
    exact injective_of_six_ne (fun i => (f i).eval (dom x)) d01 d02 d03 d12 d13 d23
  -- the allocation: every fiber coordinate is assigned to a head outside its own fiber
  let choice : I → Option (Fin 4) := fun x =>
    if x ∈ S 0 then some 1 else if x ∈ S 1 ∨ x ∈ S 2 ∨ x ∈ S 3 then some 0 else none
  have hc0 (x : I) (hx : x ∈ S 0) : choice x = some 1 := by simp [choice, hx]
  have hc1 (x : I) (hx : x ∈ S 1) : choice x = some 0 := by
    simp [choice, hx, hdis 1 0 (by decide) x hx]
  have hc2 (x : I) (hx : x ∈ S 2) : choice x = some 0 := by
    simp [choice, hx, hdis 2 0 (by decide) x hx]
  have hc3 (x : I) (hx : x ∈ S 3) : choice x = some 0 := by
    simp [choice, hx, hdis 3 0 (by decide) x hx]
  have hmem (i : Fin 4) (x : I) (o : Fin 4) (hc : choice x = some o)
      (hv : (f i).eval (dom x) = (f o).eval (dom x)) : x ∈ occupiedCore dom f choice i := by
    refine mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, ?_⟩
    unfold background
    rw [hc, Option.getD_some]
    exact hv
  have hord (x : I) (o i : Fin 4) (hc : choice x = some o)
      (hv : (f i).eval (dom x) ≠ (f o).eval (dom x)) : x ∈ ordinary dom f choice := by
    refine mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, i, ?_⟩
    unfold background
    rw [hc, Option.getD_some]
    exact hv
  have hcard3 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (S a ∪ S b ∪ S c).card = 805306365 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj a c hac, hdisj b c hbc⟩),
      card_union_of_disjoint (hdisj a b hab), hcard, hcard, hcard]
  have hcore (i : Fin 4) : 805306365 ≤ (occupiedCore dom f choice i).card := by
    fin_cases i
    · have hsub : S 1 ∪ S 2 ∪ S 3 ⊆ occupiedCore dom f choice 0 := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · exact hmem 0 x 0 (hc1 x hx) rfl
          · exact hmem 0 x 0 (hc2 x hx) rfl
        · exact hmem 0 x 0 (hc3 x hx) rfl
      have := card_le_card hsub
      rw [hcard3 1 2 3 (by decide) (by decide) (by decide)] at this
      exact this
    · have hsub : S 0 ∪ S 2 ∪ S 3 ⊆ occupiedCore dom f choice 1 := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · exact hmem 1 x 1 (hc0 x hx) rfl
          · exact hmem 1 x 0 (hc2 x hx) (fib2 x hx).1
        · exact hmem 1 x 0 (hc3 x hx) (fib3 x hx).1
      have := card_le_card hsub
      rw [hcard3 0 2 3 (by decide) (by decide) (by decide)] at this
      exact this
    · have hsub : S 0 ∪ S 1 ∪ S 3 ⊆ occupiedCore dom f choice 2 := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · exact hmem 2 x 1 (hc0 x hx) (fib0 x hx).1
          · exact hmem 2 x 0 (hc1 x hx) (fib1 x hx).1
        · exact hmem 2 x 0 (hc3 x hx) (fib3 x hx).2.1
      have := card_le_card hsub
      rw [hcard3 0 1 3 (by decide) (by decide) (by decide)] at this
      exact this
    · have hsub : S 0 ∪ S 1 ∪ S 2 ⊆ occupiedCore dom f choice 3 := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · exact hmem 3 x 1 (hc0 x hx) (fib0 x hx).2.1
          · exact hmem 3 x 0 (hc1 x hx) (fib1 x hx).2.1
        · exact hmem 3 x 0 (hc2 x hx) (fib2 x hx).2.1
      have := card_le_card hsub
      rw [hcard3 0 1 2 (by decide) (by decide) (by decide)] at this
      exact this
  -- the four fibers are ordinary; their complement is the set of holes
  let U := S 0 ∪ S 1 ∪ S 2 ∪ S 3
  have hUcard : U.card = 1073741820 := by
    have h4 : Disjoint (S 0 ∪ S 1 ∪ S 2) (S 3) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj 0 3 (by decide),
        hdisj 1 3 (by decide)⟩, hdisj 2 3 (by decide)⟩
    change (S 0 ∪ S 1 ∪ S 2 ∪ S 3).card = 1073741820
    rw [card_union_of_disjoint h4, hcard3 0 1 2 (by decide) (by decide) (by decide), hcard]
  have hUord : U ⊆ ordinary dom f choice := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact hord x 1 0 (hc0 x hx) (fib0 x hx).2.2
        · exact hord x 0 1 (hc1 x hx) (fib1 x hx).2.2
      · exact hord x 0 2 (hc2 x hx) (fib2 x hx).2.2
    · exact hord x 0 3 (hc3 x hx) (fib3 x hx).2.2
  have hholes : holes choice = Uᶜ := by
    ext x
    simp only [holes, mem_filter, mem_univ, true_and, mem_compl, U, mem_union, not_or]
    constructor
    · intro h
      refine ⟨⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_⟩, fun hx => ?_⟩
      · rw [hc0 x hx] at h; exact Option.some_ne_none _ h
      · rw [hc1 x hx] at h; exact Option.some_ne_none _ h
      · rw [hc2 x hx] at h; exact Option.some_ne_none _ h
      · rw [hc3 x hx] at h; exact Option.some_ne_none _ h
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      simp [choice, h0, h1, h2, h3]
  have hholes_card : (holes choice).card = 4 := by
    rw [hholes, card_compl, hn, hUcard]
  have himg (x : ↥(holes choice)) :
      (univ.image fun i => (f i).eval (dom x.val)).card = 4 := by
    have hx : x.val ∈ Uᶜ := hholes ▸ x.property
    have hall : ∀ l, x.val ∉ S l := by
      intro l hl
      apply mem_compl.mp hx
      fin_cases l
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hl))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hl))
      · exact mem_union_left _ (mem_union_right _ hl)
      · exact mem_union_right _ hl
    rw [card_image_of_injective _ (hole_inj x.val hall)]
    simp
  have hcap_low : 1073741836 ≤ capacity dom f choice := by
    unfold capacity
    rw [sum_congr rfl (fun x _ => himg x)]
    simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, hholes_card]
    have := card_le_card hUord
    omega
  have hcap_up := capacity_le_holes dom f choice
  rw [hn, hholes_card] at hcap_up
  have ht := ceiling_step hn (j := 1) (by omega)
  obtain ⟨u, G, hGcard, hG⟩ := FourHeadPartitionAllocation.realize dom f choice 536870912
    (radius 1)
    (fun i => (degree_le_natDegree (p := f i)).trans_lt
      (WithBot.coe_lt_coe.mpr (show (f i).natDegree < 536870912 by have := hdeg i; omega)))
    (fun i => (degree_le_natDegree (p := Polynomial.X * f i)).trans_lt
      (WithBot.coe_lt_coe.mpr ((natDegree_mul_le (p := Polynomial.X) (q := f i)).trans_lt
        (by rw [natDegree_X]; have := hdeg i; omega))))
    (fun i => by have := hcore i; omega)
    (fun i => by
      have hc := hcore i
      have hle : (1 - radius 1) * (Fintype.card I : ℝ≥0) ≤
          ((⌈(1 - radius 1) * (Fintype.card I : ℝ≥0)⌉₊ : ℕ) : ℝ≥0) := Nat.le_ceil _
      rw [ht] at hle
      exact hle.trans (by exact_mod_cast (by omega :
        805306367 - 1 ≤ (occupiedCore dom f choice i).card + 1)))
    (by have : 1073741836 ^ 2 > 4 := by norm_num
        omega)
    (by
      have h1 : capacity dom f choice * capacity dom f choice ≤ 1073741836 * 1073741836 :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 1073741836 * 1073741836 = 1073741836 ^ 2 := by norm_num
      omega)
  refine ⟨u, ?_⟩
  have hsub : G ⊆ badScalars dom 536870912 (radius 1) u :=
    fun z hz => (mem_badScalars_iff ..).mpr (hG z hz)
  have := card_le_card hsub
  omega

omit [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I] [DecidableEq I] in
private theorem eq_const_mul_loc {dom : I ↪ F} {q : F[X]} {S : Finset I}
    (hq : q ≠ 0) (hdeg : q.natDegree ≤ S.card) (hzero : ∀ x ∈ S, q.eval (dom x) = 0) :
    ∃ c : F, c ≠ 0 ∧ q = C c * loc dom S := by
  have hdvd : loc dom S ∣ q := by
    unfold loc
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro x _ y _ hxy
      exact Polynomial.pairwise_coprime_X_sub_C dom.injective hxy
    · intro x hx
      exact Polynomial.dvd_iff_isRoot.mpr (hzero x hx)
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := fun hz => hq (by rw [hr, hz, mul_zero])
  have hdeg_eq : q.natDegree = (loc dom S).natDegree + r.natDegree := by
    rw [hr, Polynomial.natDegree_mul (loc_monic dom S).ne_zero hr_ne]
  rw [loc_natDegree] at hdeg_eq
  have hr_deg0 : r.natDegree = 0 := by omega
  have hrC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg0
  refine ⟨r.coeff 0, fun hc => hr_ne (by rw [hrC, hc, map_zero]), ?_⟩
  conv_lhs => rw [hr, hrC, mul_comm]

omit [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I] [DecidableEq I] in
private theorem pencil_normalize (L0 L1 L2 : F[X]) (a b c : F) (ha : a ≠ 0)
    (h : C a * L2 = C b * L0 + C c * L1) :
    L2 = C (a⁻¹ * b) * L0 + C (a⁻¹ * c) * L1 := by
  have h1 : C a⁻¹ * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  calc L2 = (C a⁻¹ * C a) * L2 := by rw [h1, one_mul]
    _ = C a⁻¹ * (C a * L2) := by ring
    _ = C a⁻¹ * (C b * L0 + C c * L1) := by rw [h]
    _ = C (a⁻¹ * b) * L0 + C (a⁻¹ * c) * L1 := by rw [C_mul, C_mul]; ring

/-- **The four-hole stratum is a four-full-fiber pencil.** An allocation of four distinct
polynomials of degree at most `536,870,910` on a length-`2^30` domain with all cores of size at
least `805,306,365` and exactly four holes determines four pairwise disjoint sets of
`268,435,455` coordinates (the coordinates missed by each head) whose monic locators lie in one
pencil. With `over_budget_of_four_fiber_pencil` this identifies the four-hole stratum of the
second count `268,435,458` exactly. -/
theorem four_fiber_pencil_of_four_holes (dom : I ↪ F) (hn : Fintype.card I = 1073741824)
    (f : Fin 4 → F[X]) (choice : I → Option (Fin 4))
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).natDegree + 2 ≤ 536870912)
    (hcore : ∀ i, 805306365 ≤ (occupiedCore dom f choice i).card)
    (hh4 : (holes choice).card = 4) :
    ∃ S : Fin 4 → Finset I, (∀ i, (S i).card = 268435455) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      ∃ α β γ δ : F, loc dom (S 2) = C α * loc dom (S 0) + C β * loc dom (S 1) ∧
        loc dom (S 3) = C γ * loc dom (S 0) + C δ * loc dom (S 1) := by
  classical
  let K := occupiedCore dom f choice
  let m : I → ℕ := fun x => (univ.filter fun i : Fin 4 => x ∈ K i).card
  have hid : (∑ i : Fin 4, ∑ j ∈ univ.erase i, (K i ∩ K j).card) + 6 * Fintype.card I =
      4 * ∑ i : Fin 4, (K i).card + 6 * (holes choice).card +
        2 * (univ.filter fun x => m x = 1).card + 2 * (univ.filter fun x => m x = 4).card :=
    holes_identity dom f choice
  have hinter (i j : Fin 4) (hij : i ≠ j) : (K i ∩ K j).card ≤ 536870910 := by
    have hsub : K i ∩ K j ⊆ univ.filter fun x => (f i - f j).eval (dom x) = 0 := by
      intro x hx
      obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
      have e1 := (mem_filter.mp hxi).2.2
      have e2 := (mem_filter.mp hxj).2.2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [eval_sub, e1, e2, sub_self]
    have hne : f i - f j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    have hr := ArkLib.CS25.card_domain_roots_le dom (f i - f j) hne
    have hd := natDegree_sub_le (f i) (f j)
    have := card_le_card hsub
    have hi := hdeg i
    have hj := hdeg j
    omega
  have hoff : (∑ i : Fin 4, ∑ j ∈ univ.erase i, (K i ∩ K j).card) ≤ 12 * 536870910 := by
    calc (∑ i : Fin 4, ∑ j ∈ univ.erase i, (K i ∩ K j).card)
        ≤ ∑ i : Fin 4, ∑ _j ∈ univ.erase i, 536870910 :=
          sum_le_sum fun i _ => sum_le_sum fun j hj => hinter i j (ne_of_mem_erase hj).symm
      _ = 12 * 536870910 := by
          simp [sum_const, card_erase_of_mem]
  have hsumK : 4 * 805306365 ≤ ∑ i : Fin 4, (K i).card := by
    have := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hcore i)
    simpa using this
  rw [hn, hh4] at hid
  have hN1 : (univ.filter fun x => m x = 1).card = 0 := by omega
  have hN4 : (univ.filter fun x => m x = 4).card = 0 := by omega
  have hsumK' : ∑ i : Fin 4, (K i).card = 4 * 805306365 := by omega
  have hKeq (i : Fin 4) : (K i).card = 805306365 := by
    have h0 := hcore 0
    have h1 := hcore 1
    have h2 := hcore 2
    have h3 := hcore 3
    rw [Fin.sum_univ_four] at hsumK'
    change 805306365 ≤ (K 0).card at h0
    change 805306365 ≤ (K 1).card at h1
    change 805306365 ≤ (K 2).card at h2
    change 805306365 ≤ (K 3).card at h3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  -- coordinate multiplicities
  have hm4 (x : I) : m x ≤ 4 := (card_le_univ _).trans_eq (by simp)
  have hm0 (x : I) (hx : x ∈ holes choice) : m x = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro i _ hxi
    have h1 := (mem_filter.mp hxi).2.1
    rw [(mem_filter.mp hx).2] at h1
    simp at h1
  have hm1 (x : I) (hx : x ∉ holes choice) : 1 ≤ m x := by
    cases hc : choice x with
    | none => exact absurd (show x ∈ holes choice from mem_filter.mpr ⟨mem_univ _, hc⟩) hx
    | some i0 =>
      apply card_pos.mpr
      refine ⟨i0, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rw [hc]; rfl, ?_⟩⟩⟩
      unfold background
      rw [hc, Option.getD_some]
  have hne1 (x : I) : m x ≠ 1 := fun h =>
    (filter_eq_empty_iff.mp (card_eq_zero.mp hN1)) (mem_univ x) h
  have hne4 (x : I) : m x ≠ 4 := fun h =>
    (filter_eq_empty_iff.mp (card_eq_zero.mp hN4)) (mem_univ x) h
  have hlocal (x : I) : m x = 2 * (if m x = 2 then 1 else 0) + 3 * (if m x = 3 then 1 else 0) ∧
      (if m x = 2 then 1 else 0) + (if m x = 3 then 1 else 0) +
        (if x ∈ holes choice then 1 else 0) = 1 := by
    by_cases hx : x ∈ holes choice
    · rw [hm0 x hx, ite_eq_left hx]
      simp
    · rw [ite_eq_right hx]
      have a1 := hm1 x hx
      have a4 := hm4 x
      have b1 := hne1 x
      have b4 := hne4 x
      have key : ∀ v : ℕ, 1 ≤ v → v ≤ 4 → v ≠ 1 → v ≠ 4 →
          v = 2 * (if v = 2 then 1 else 0) + 3 * (if v = 3 then 1 else 0) ∧
          (if v = 2 then 1 else 0) + (if v = 3 then 1 else 0) + 0 = 1 := by
        intro v hv1 hv4 hv1' hv4'
        interval_cases v <;> simp_all
      exact key (m x) a1 a4 b1 b4
  have hsum1 : ∑ x : I, m x = 2 * (univ.filter fun x => m x = 2).card +
      3 * (univ.filter fun x => m x = 3).card := by
    rw [sum_congr rfl (fun x _ => (hlocal x).1), sum_add_distrib, ← mul_sum, ← mul_sum,
      ← card_filter, ← card_filter]
  have hsum2 : (univ.filter fun x => m x = 2).card + (univ.filter fun x => m x = 3).card +
      (holes choice).card = 1073741824 := by
    have h := congrArg (fun g : I → ℕ => ∑ x : I, g x) (funext fun x => (hlocal x).2)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h
    rw [← card_filter, ← card_filter, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← card_eq_sum_ones, hn] at h
    exact h
  have hsum_m : (∑ i : Fin 4, (K i).card) = ∑ x : I, m x :=
    ArkLib.Coverage.sum_card_eq_sum_degree K
  have hN2 : (univ.filter fun x => m x = 2).card = 0 := by omega
  have hm3 (x : I) (hx : x ∉ holes choice) : m x = 3 := by
    have a2 : m x ≠ 2 := fun h => (filter_eq_empty_iff.mp (card_eq_zero.mp hN2)) (mem_univ x) h
    have := hm1 x hx
    have := hm4 x
    have := hne1 x
    have := hne4 x
    omega
  -- the missed-head classes
  let S : Fin 4 → Finset I := fun l => univ.filter fun x => x ∉ holes choice ∧ x ∉ K l
  have hK_sub (l : Fin 4) : K l ⊆ (holes choice)ᶜ := by
    intro x hx
    rw [mem_compl]
    intro hh
    have h1 := (mem_filter.mp hx).2.1
    rw [(mem_filter.mp hh).2] at h1
    simp at h1
  have hcover (l : Fin 4) (x : I) (hx : x ∈ S l) (i : Fin 4) (hi : i ≠ l) : x ∈ K i := by
    obtain ⟨_, hnh, hxl⟩ := mem_filter.mp hx
    have h3 := hm3 x hnh
    have hsub : (univ.filter fun i : Fin 4 => x ∈ K i) ⊆ univ.erase l := by
      intro i' hi'
      exact mem_erase.mpr ⟨fun he => hxl (he ▸ (mem_filter.mp hi').2), mem_univ _⟩
    have hcard : (univ.erase l).card = 3 := by
      rw [card_erase_of_mem (mem_univ l)]; simp
    have heq := eq_of_subset_of_card_le hsub (by rw [hcard]; exact h3.ge)
    have hmem : i ∈ univ.erase l := mem_erase.mpr ⟨hi, mem_univ _⟩
    rw [← heq] at hmem
    exact (mem_filter.mp hmem).2
  have hScard (l : Fin 4) : (S l).card = 268435455 := by
    have hunion : S l ∪ K l = (holes choice)ᶜ := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_compl.mpr (mem_filter.mp hx).2.1
        · exact hK_sub l hx
      · intro hx
        by_cases hxl : x ∈ K l
        · exact mem_union_right _ hxl
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_compl.mp hx, hxl⟩)
    have hdisj : Disjoint (S l) (K l) := by
      rw [disjoint_left]
      intro x hx hxl
      exact (mem_filter.mp hx).2.2 hxl
    have h := card_union_of_disjoint hdisj
    rw [hunion, card_compl, hn, hh4, hKeq l] at h
    omega
  have hSdisj (i j : Fin 4) (hij : i ≠ j) : Disjoint (S i) (S j) := by
    rw [disjoint_left]
    intro x hxi hxj
    exact (mem_filter.mp hxj).2.2 (hcover i x hxi j (Ne.symm hij))
  -- each difference is a multiple of the two complementary locators
  have hdiff (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
      (hjl : j ≠ l) (hkl : k ≠ l) :
      ∃ c : F, c ≠ 0 ∧ f i - f j = C c * (loc dom (S k) * loc dom (S l)) := by
    have hzero : ∀ x ∈ S k ∪ S l, (f i - f j).eval (dom x) = 0 := by
      intro x hx
      have hxij : x ∈ K i ∧ x ∈ K j := by
        rcases mem_union.mp hx with hx | hx
        · exact ⟨hcover k x hx i hik, hcover k x hx j hjk⟩
        · exact ⟨hcover l x hx i hil, hcover l x hx j hjl⟩
      have e1 := (mem_filter.mp hxij.1).2.2
      have e2 := (mem_filter.mp hxij.2).2.2
      rw [eval_sub, e1, e2, sub_self]
    have hcardU : (S k ∪ S l).card = 536870910 := by
      rw [card_union_of_disjoint (hSdisj k l hkl), hScard, hScard]
    have hne : f i - f j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    have hd : (f i - f j).natDegree ≤ (S k ∪ S l).card := by
      have := natDegree_sub_le (f i) (f j)
      have := hdeg i
      have := hdeg j
      rw [hcardU]
      omega
    obtain ⟨c, hc, heq⟩ := eq_const_mul_loc hne hd hzero
    refine ⟨c, hc, ?_⟩
    rw [heq]
    unfold loc
    rw [prod_union (hSdisj k l hkl)]
  obtain ⟨c01, hc01, h01⟩ := hdiff 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨c12, _, h12⟩ := hdiff 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨c02, _, h02⟩ := hdiff 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨c13, _, h13⟩ := hdiff 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨c03, _, h03⟩ := hdiff 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  let L (l : Fin 4) := loc dom (S l)
  have hL3 : L 3 ≠ 0 := (loc_monic dom (S 3)).ne_zero
  have hL2 : L 2 ≠ 0 := (loc_monic dom (S 2)).ne_zero
  have p2 : L 3 * (C c01 * L 2 - (C (-c12) * L 0 + C c02 * L 1)) = 0 := by
    rw [C_neg]
    linear_combination -h01 - h12 + h02
  have p3 : L 2 * (C c01 * L 3 - (C (-c13) * L 0 + C c03 * L 1)) = 0 := by
    rw [C_neg]
    linear_combination -h01 - h13 + h03
  have q2 := sub_eq_zero.mp ((mul_eq_zero.mp p2).resolve_left hL3)
  have q3 := sub_eq_zero.mp ((mul_eq_zero.mp p3).resolve_left hL2)
  exact ⟨S, hScard, hSdisj, _, _, _, _, pencil_normalize (L 0) (L 1) (L 2) c01 (-c12) c02 hc01 q2,
    pencil_normalize (L 0) (L 1) (L 3) c01 (-c13) c03 hc01 q3⟩

#print axioms holes_identity
#print axioms holes_of_over_budget
#print axioms over_budget_of_four_fiber_pencil
#print axioms four_fiber_pencil_of_four_holes


end ArkLib.ProximityGap.Frontier.P1HalfFourFiberStratum
