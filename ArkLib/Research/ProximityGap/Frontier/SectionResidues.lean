/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionBoundary
import ArkLib.Research.ProximityGap.Frontier.SectionPyramid
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! # Residue injections for the three remaining jet slots

The weight of a step of size 6, 4 or 3 in slots 2, 3 or 4 is twelve.
At exact weight there are only six residue choices. The enclosing
pyramid for the free value slot uses the discarded weight slack.
-/
set_option autoImplicit false
namespace ProximityGap.SectionHilbert
open Finset

private theorem coords (e : Exp) :
    wt e = e 1 + 2*e 2 + 3*e 3 + 4*e 4 ∧
    Finsupp.weight (fun _ => (1:ℕ)) e = e 0 + e 1 + e 2 + e 3 + e 4 := by
  simp [wt, Finsupp.weight_eq_sum, Fin.sum_univ_succ, Nat.mul_comm, Nat.add_assoc]

private def bulkCode (e : Exp) : (ℕ × ℕ × ℕ) × Triple :=
  ((e 2 % 6, e 3 % 4, e 4 % 3), ⟨e 2 / 6, e 3 / 4, e 4 / 3⟩)

theorem triangleBound (A B : ℕ) :
    (triangle A B).ncard ≤ 72 * (pyramid (B/12) (B/12+1) 1).card := by
  let V := (range 6 ×ˢ range 4 ×ˢ range 3) ×ˢ pyramid (B/12) (B/12+1) 1
  have code : ∀ e ∈ triangle A B, bulkCode e ∈ (↑V : Set _) := by
    intro e he
    have hb : 0 + wt e ≤ B := he.1.2
    have eq := (coords e).1
    simp only [V, bulkCode, mem_coe, mem_product, mem_range, mem_pyramid, Nat.one_mul]
    omega
  have inj : Set.InjOn bulkCode (triangle A B) := by
    intro e he f hf h
    have h0 := he.2.1
    have h1 := he.2.2
    have f0 := hf.2.1
    have f1 := hf.2.2
    have r2 : e 2 % 6 = f 2 % 6 := congrArg (fun v : (ℕ × ℕ × ℕ) × Triple => v.1.1) h
    have r3 : e 3 % 4 = f 3 % 4 := congrArg (fun v : (ℕ × ℕ × ℕ) × Triple => v.1.2.1) h
    have r4 : e 4 % 3 = f 4 % 3 := congrArg (fun v : (ℕ × ℕ × ℕ) × Triple => v.1.2.2) h
    have q2 : e 2 / 6 = f 2 / 6 := congrArg (fun v : (ℕ × ℕ × ℕ) × Triple => v.2.1) h
    have q3 : e 3 / 4 = f 3 / 4 := congrArg (fun v : (ℕ × ℕ × ℕ) × Triple => v.2.2.1) h
    have q4 : e 4 / 3 = f 4 / 3 := congrArg (fun v : (ℕ × ℕ × ℕ) × Triple => v.2.2.2) h
    ext i
    fin_cases i
    · change e 0 = f 0
      omega
    · change e 1 = f 1
      omega
    · change e 2 = f 2
      omega
    · change e 3 = f 3
      omega
    · change e 4 = f 4
      omega
  have h := Set.ncard_le_ncard_of_injOn _ code inj V.finite_toSet
  simpa only [V, Set.ncard_coe_finset, card_product, card_range] using h

private def edgeCode (e : Exp) : (ℕ × ℕ) × Triple :=
  ((e 3 % 4 / 2, e 4 % 3), ⟨e 2 / 6, e 3 / 4, e 0⟩)

private theorem edgeInj (A B s : ℕ) : Set.InjOn edgeCode (boundary A B s) := by
  intro e he f hf h
  have h1 := he.2.1
  have f1 := hf.2.1
  have h2 := he.2.2
  have f2 := hf.2.2
  have we := (coords e).1
  have wf := (coords f).1
  have r3 : e 3 % 4 / 2 = f 3 % 4 / 2 := congrArg (fun v : (ℕ × ℕ) × Triple => v.1.1) h
  have r4 : e 4 % 3 = f 4 % 3 := congrArg (fun v : (ℕ × ℕ) × Triple => v.1.2) h
  have q2 : e 2 / 6 = f 2 / 6 := congrArg (fun v : (ℕ × ℕ) × Triple => v.2.1) h
  have q3 : e 3 / 4 = f 3 / 4 := congrArg (fun v : (ℕ × ℕ) × Triple => v.2.2.1) h
  have q0 : e 0 = f 0 := congrArg (fun v : (ℕ × ℕ) × Triple => v.2.2.2) h
  have eq3 : e 3 = f 3 := by omega
  have eq4 : e 4 = f 4 := by omega
  have eq2 : e 2 = f 2 := by omega
  ext i
  fin_cases i
  · change e 0 = f 0
    omega
  · change e 1 = f 1
    omega
  · change e 2 = f 2
    omega
  · change e 3 = f 3
    omega
  · change e 4 = f 4
    omega

/-- Uniform over all exact faces with offset at most R. -/
theorem boundaryBound (A B s R : ℕ) (hs : s ≤ R) :
    (boundary A B s).ncard ≤
      6 * (pyramid (B/12) (A+1 - (B-R-27)/4) 3).card := by
  let V := (range 2 ×ˢ range 3) ×ˢ pyramid (B/12) (A+1 - (B-R-27)/4) 3
  have code : ∀ e ∈ boundary A B s, edgeCode e ∈ (↑V : Set _) := by
    intro e he
    have ha := he.1.1
    have hb := he.2.2
    have h1 := he.2.1
    obtain ⟨hw,hd⟩ := coords e
    have lower : (B-R-27)/4 ≤ 3*(e 2/6 + e 3/4 + e 4/3) := by omega
    simp only [V, edgeCode, mem_coe, mem_product, mem_range, mem_pyramid]
    omega
  have h := Set.ncard_le_ncard_of_injOn _ code (edgeInj A B s) V.finite_toSet
  simpa only [V, Set.ncard_coe_finset, card_product, card_range] using h

#print axioms triangleBound
#print axioms boundaryBound
end ProximityGap.SectionHilbert
