/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaExcessRigidity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! # How much agreement must be lost to save a degree?

Average the restoration of h degrees by making h sites common zeros.
If two choices destroy the same obstruction, both give the same
explanation off the new zeros. A single site therefore certifies all
failures for one label. Count the zeros containing that site.
-/

set_option autoImplicit false
namespace ProximityGap.McaProjectionLoss
open Finset McaUniquePair

variable {I X F : Type} [DecidableEq X] [Field F]

/-- Every loss upon deleting h symbols must include the same site of
the original mask. Here C is the code of smaller dimension. -/
theorem essential (C : Submodule F (X → F)) (d h : ℕ)
    (uniq : ∀ p ∈ C, ∀ q ∈ C, ∀ B : Finset X,
      d ≤ B.card → (∀ x ∈ B, p x = q x) → p = q)
    (u v : X → F) (S : Finset X) (size : d + 2 * h ≤ S.card)
    (bad : ¬ Joint C u v S) :
    ∃ x ∈ S, ∀ B : Finset X, B.card = h → Joint C u v (S \ B) → x ∈ B := by
  classical
  by_cases ex : ∃ B : Finset X, B.card = h ∧ Joint C u v (S \ B)
  · obtain ⟨B,hB,p,hp,q,hq,fit⟩ := ex
    have miss : ∃ x ∈ S, ¬(u x = p x ∧ v x = q x) := by
      by_contra no
      exact bad ⟨p,hp,q,hq,fun x hx => Classical.byContradiction fun z => no ⟨x,hx,z⟩⟩
    obtain ⟨x,hx,hne⟩ := miss
    refine ⟨x,hx,?_⟩
    rintro A hA ⟨r,hr,s,hs,fit'⟩
    have many : d ≤ (S \ (B ∪ A)).card := by
      have := card_le_card_sdiff_add_card (s := S) (t := B ∪ A)
      have := card_union_le B A
      omega
    have both (y : X) (hy : y ∈ S \ (B ∪ A)) : p y = r y ∧ q y = s y := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      have f := fit y (mem_sdiff.mpr ⟨a,fun z => b (mem_union_left _ z)⟩)
      have g := fit' y (mem_sdiff.mpr ⟨a,fun z => b (mem_union_right _ z)⟩)
      exact ⟨f.1.symm.trans g.1, f.2.symm.trans g.2⟩
    have eqr := uniq _ hp _ hr _ many (fun y hy => (both y hy).1)
    have eqs := uniq _ hq _ hs _ many (fun y hy => (both y hy).2)
    by_contra out
    rw [eqr, eqs] at hne
    exact hne (fit' x (mem_sdiff.mpr ⟨hx,out⟩))
  have pos : S.Nonempty := by
    by_contra empty
    exact bad ⟨_, C.zero_mem, _, C.zero_mem, fun x hx => (empty ⟨x,hx⟩).elim⟩
  obtain ⟨x,hx⟩ := pos
  exact ⟨x,hx,fun B hb j => (ex ⟨B,hb,j⟩).elim⟩

variable [Fintype X]

/-- Each site belongs to the same number of possible restorations. -/
theorem frequency {h : ℕ} (pos : 1 ≤ h) (x : X) :
    ∑ B ∈ (univ : Finset X).powersetCard h, (if x ∈ B then 1 else 0 : ℕ) =
      (Fintype.card X - 1).choose (h - 1) := by
  simpa [← sum_filter] using card_filter_powersetCard_subset {x} univ h
    (subset_univ _) (by simpa using pos)

/-- Count new hits by first choosing a site outside the original mask. -/
theorem gains {h : ℕ} (pos : 1 ≤ h) (S : Finset X) :
    ∑ B ∈ (univ : Finset X).powersetCard h, (B \ S).card =
      (Fintype.card X - S.card) * (Fintype.card X - 1).choose (h - 1) := by
  have eq (B : Finset X) : (B \ S).card = ∑ x ∈ univ \ S, if x ∈ B then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, and_comm]
  simp_rw [eq]
  rw [sum_comm]
  simp_rw [frequency pos]
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ]

/-- A deletion costs the original excess and at most h-1 new hits. -/
theorem row {h k : ℕ} (pos : 1 ≤ h) (S : Finset X)
    (lost : Finset X → Prop) [DecidablePred lost]
    (block : ∃ x ∈ S, ∀ B : Finset X, B.card = h → lost B → x ∈ B) :
    let R := (univ : Finset X).powersetCard h
    let e := S.card - k
    let c := (Fintype.card X - 1).choose (h - 1)
    R.card * e + (Fintype.card X - S.card) * c ≤
      (∑ B ∈ R, if lost B then 0 else e + (B \ S).card) + (e + (h - 1)) * c := by
  intro R e c
  obtain ⟨x,hx,imp⟩ := block
  have step (B : Finset X) (hb : B ∈ R) :
      e + (B \ S).card ≤ (if lost B then 0 else e + (B \ S).card) +
        (e + (h - 1)) * (if x ∈ B then 1 else 0) := by
    by_cases l : lost B
    · have sz := (mem_powersetCard.mp hb).2
      have hit := imp B sz l
      have lt := card_pos.mpr (show (S ∩ B).Nonempty from ⟨x, mem_inter.mpr ⟨hx,hit⟩⟩)
      rw [ite_eq_left l, ite_eq_left hit, mul_one, card_sdiff]
      omega
    simp [l]
  have tot := sum_le_sum step
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at tot
  unfold R at *
  rw [frequency pos, gains pos] at tot
  exact tot

variable [Fintype I]

/-- Sum all the moves. The hypotheses describe the maximality inequality
after restoring each h-set, and the obstruction the move can destroy. -/
theorem restore {h k : ℕ} (pos : 1 ≤ h) (bound : h ≤ Fintype.card X)
    (S : I → Finset X) (size : ∀ i, k ≤ (S i).card)
    (lost : I → Finset X → Prop) [∀ i, DecidablePred (lost i)]
    (block : ∀ i, ∃ x ∈ S i, ∀ B : Finset X, B.card = h → lost i B → x ∈ B)
    (D U : ℕ) (mass : ∑ i, ((S i).card - k) = U)
    (maximal : ∀ B : Finset X, B.card = h →
      (∑ i, if lost i B then 0 else ((S i).card - k) + (B \ S i).card) ≤ D + U) :
    h * ((Fintype.card X - k) * Fintype.card I) ≤
      Fintype.card X * D + h * (2 * U + Fintype.card I * (h - 1)) := by
  let n := Fintype.card X
  let l := Fintype.card I
  let R := (univ : Finset X).powersetCard h
  let c := (n - 1).choose (h - 1)
  let g (i : I) := n - (S i).card
  let e (i : I) := (S i).card - k
  let f (i : I) (B : Finset X) := if lost i B then 0 else e i + (B \ S i).card
  have eq (i : I) : g i + e i = n - k := by
    have := size i
    have : (S i).card ≤ n := card_le_univ _
    unfold g e
    omega
  have total : (∑ i, g i) + U = l * (n - k) := by
    rw [← mass]
    change (∑ i, g i) + (∑ i, e i) = _
    rw [← sum_add_distrib]
    simp only [eq, sum_const, card_univ, smul_eq_mul, l]
  have top : (∑ i, ∑ B ∈ R, f i B) ≤ R.card * (D + U) := by
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun B hb => maximal B (mem_powersetCard.mp hb).2
  have hrow (i : I) : R.card * e i + g i * c ≤
      (∑ B ∈ R, f i B) + (e i + (h - 1)) * c :=
    row (k := k) pos (S i) (lost i) (block i)
  have hs := sum_le_sum (s := univ) fun i _ => hrow i
  have hu : ∑ i, e i = U := mass
  rw [sum_add_distrib, ← mul_sum, hu, ← sum_mul, sum_add_distrib,
    ← sum_mul, sum_add_distrib, hu, sum_const, card_univ, smul_eq_mul] at hs
  have mid : (l * (n - k)) * c ≤ R.card * D + (2 * U + l * (h - 1)) * c := by
    rw [← total, add_mul]
    change _ ≤ _ + (2 * U + Fintype.card I * (h - 1)) * c
    rw [show 2 * U + Fintype.card I * (h - 1) =
      U + (U + Fintype.card I * (h - 1)) by omega, add_mul]
    rw [mul_add] at top
    omega
  have reg : n * c = R.card * h := by
    simp only [R, card_powersetCard, card_univ, c, n]
    have a := Nat.add_one_mul_choose_eq (Fintype.card X - 1) (h - 1)
    rwa [Nat.sub_add_cancel (pos.trans bound), Nat.sub_add_cancel pos] at a
  have rp : 0 < R.card := by
    rw [show R = (univ : Finset X).powersetCard h from rfl, card_powersetCard, card_univ]
    exact Nat.choose_pos bound
  apply Nat.le_of_mul_le_mul_left _ rp
  change R.card * (h * ((n - k) * l)) ≤ R.card * (n * D + h * (2 * U + l * (h - 1)))
  calc
    _ = n * (l * (n - k) * c) := by rw [← mul_assoc, ← reg]; ring
    _ ≤ n * (R.card * D + (2 * U + l * (h - 1)) * c) := Nat.mul_le_mul_left _ mid
    _ = _ := by rw [mul_add R.card, ← mul_assoc R.card h, ← reg]; ring

/-- At either BLS score a gain of h degrees costs strictly more than
3h/(8n) of the original total excess. -/
theorem loss (h D U W l H : ℕ)
    (pos : 1 ≤ h) (cap : h ≤ 8389834)
    (mass : D + U = W)
    (start : 154095187621958656428822154526901524486 * 16779667 ≤ W)
    (high : H ≤ 684 * 1073741824 * 10 ^ 18)
    (scores : U ≤ l * (759260000 - 536870912) + H * 536870912)
    (maximal : h * (536870912 * l) ≤
      1073741824 * D + h * (2 * U + l * (h - 1))) :
    3 * h * W < 8 * 1073741824 * D := by
  by_contra! cheap
  have hW := Nat.mul_le_mul_right W cap
  have first : 8 * 1073741824 * D ≤ 3 * 8389834 * W := by
    rw [mul_assoc 3 h W] at cheap
    rw [mul_assoc 3 8389834 W]
    exact cheap.trans (Nat.mul_le_mul_left _ hW)
  have strong : 3 * W + 8 * (2 * U + l * (h - 1)) < 8 * (536870912 * l) := by
    have step := Nat.mul_le_mul_left l (show h - 1 ≤ 8389833 by omega)
    omega
  have strict := Nat.mul_lt_mul_of_pos_left strong pos
  linarith

/-- For each pair of nonproportional columns the exceptional parameters
are among the roots of one minor. We allow ordered pairs here. -/
theorem fieldRoom :
    let p : ℕ :=
      52435875175126190479447740508185965837690552500527637822603658699938581184513
    let m : ℕ := 154095187621958656428822154526901524486
    2 * m * 1073741824 < p ∧
    2 * 8389834 * m ^ 2 < 2 ^ 24 * (p - 2 * m * 1073741824) := by
  norm_num

/-- Accidental collisions or intersections of attached lines are
negligible even compared to the cost of one degree. -/
theorem permanent (h D E W : ℕ) (pos : 1 ≤ h)
    (start : 154095187621958656428822154526901524486 * 16779667 ≤ W)
    (extra : E ≤ 1073741824 ^ 2 * 536870912)
    (loss : 3 * h * W < 8 * 1073741824 * (D + E)) :
    h * W < 3 * 1073741824 * D := by
  have low := Nat.mul_le_mul_right W pos
  rw [mul_assoc 3 h W] at loss
  omega

end ProximityGap.McaProjectionLoss

#print axioms ProximityGap.McaProjectionLoss.essential
#print axioms ProximityGap.McaProjectionLoss.frequency
#print axioms ProximityGap.McaProjectionLoss.gains
#print axioms ProximityGap.McaProjectionLoss.row
#print axioms ProximityGap.McaProjectionLoss.restore
#print axioms ProximityGap.McaProjectionLoss.loss
#print axioms ProximityGap.McaProjectionLoss.fieldRoom
#print axioms ProximityGap.McaProjectionLoss.permanent
