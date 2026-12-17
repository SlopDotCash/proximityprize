/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Union

/-! # Fold labels with a fixed patch and a variable set of extra sites

For a fixed candidate pair take A and B to be the differences of the
two received rows from its two evaluations. A counted fold fits on
the common patch. It has at least one nonjoint hit either on that patch
or among the extra sites. There is no requirement that the same extra
sites be used by different labels.
-/

set_option autoImplicit false
namespace ProximityGap.McaPatchLabels
open Finset

variable {X W F M : Type*} [Field F]

def Fits (A B : X → W → F) (x : X) (r : F) : Prop :=
  ∀ w, A x w + r * B x w = 0

def Active (A B : X → W → F) (x : X) : Prop :=
  ∃ w, A x w ≠ 0 ∨ B x w ≠ 0

/-- At a nonjoint site at most one fold can fit. -/
theorem one_scalar {A B : X → W → F} {x : X} {r s : F} (diff : Active A B x)
    (hr : Fits A B x r) (hs : Fits A B x s) : r = s := by
  obtain ⟨w, ne⟩ := diff
  have nz : B x w ≠ 0 := by
    intro z
    have h := hr w
    rw [z, mul_zero, add_zero] at h
    exact ne.elim (fun j => j h) (fun j => j z)
  exact mul_right_cancel₀ nz (add_left_cancel ((hr w).trans (hs w).symm))

def Counts (A B : X → W → F) (U V : Finset X) (r : F) : Prop :=
  (∀ x ∈ U, Fits A B x r) ∧ ∃ x, (x ∈ U ∨ x ∈ V) ∧ Active A B x ∧ Fits A B x r

theorem per_mask (A B : X → W → F) (U V : Finset X) (L : Finset F)
    (ok : ∀ r ∈ L, Counts A B U V r) :
    L.card ≤ max 1 V.card := by
  classical
  by_cases h : ∃ x ∈ U, Active A B x
  · obtain ⟨x, hx, diff⟩ := h
    refine le_trans (card_le_one.mpr ?_) (le_max_left _ _)
    intro r hr s hs
    exact one_scalar diff ((ok r hr).1 x hx) ((ok s hs).1 x hx)
  have witness (r : F) (hr : r ∈ L) : ∃ x ∈ V, Active A B x ∧ Fits A B x r := by
    obtain ⟨x, mem, act, fit⟩ := (ok r hr).2
    exact ⟨x, mem.resolve_left (fun hx => h ⟨x,hx,act⟩), act, fit⟩
  by_cases nonempty : L.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    obtain ⟨x, _, _⟩ := witness z hz
    let : Nonempty X := ⟨x⟩
    choose! f hv act using witness
    refine le_trans (card_le_card_of_injOn f (fun r hr => hv r hr) ?_) (le_max_right _ _)
    intro r hr s hs eq
    have hfit := (act r hr).2
    rw [eq] at hfit
    exact one_scalar (act s hs).1 hfit (act s hs).2
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

/-- A numerical consequence of the mask bound from the separate
binary-rank calculation. Overlaps between sets of labels are allowed. -/
theorem two_poles [DecidableEq F] (A B : M → X → W → F) (U V : M → Finset X)
    (S : Finset M) (labels : M → Finset F)
    (masks : S.card ≤ 34857547187097600000000000000000)
    (size : ∀ m ∈ S, (V m).card ≤ 2 * 2^21)
    (ok : ∀ m ∈ S, ∀ r ∈ labels m, Counts (A m) (B m) (U m) (V m) r) :
    (S.biUnion labels).card + 7892038024926444358422154526901524485 ≤
      154095187621958656428822154526901524485 := by
  have row (m) (hm : m ∈ S) : (labels m).card ≤ 2 * 2^21 :=
    (per_mask (A m) (B m) (U m) (V m) (labels m) (ok m hm)).trans
      (max_le (by decide) (size m hm))
  have h := (card_biUnion_le (s := S) (t := labels)).trans (sum_le_sum row)
  rw [sum_const, Nat.nsmul_eq_mul] at h
  omega

#print axioms per_mask
#print axioms two_poles
end ProximityGap.McaPatchLabels
