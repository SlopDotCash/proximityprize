/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditioning a population on response classes

Fixing a hit reduces the interpolation degree by one. A miss leaves
the degree unchanged. Either decision removes the cost of that cell
from the quadratic part of the interpolation deficit.
-/

set_option autoImplicit false
namespace ProximityGap.McaConditioning
open Finset Real

variable {I T : Type*} [DecidableEq I]

/-- H records forced hits. J consists of the still undecided classes. -/
noncomputable def deficit (w : I → ℝ) (r A : ℝ) (H J : Finset I) : ℝ :=
  r - H.card - 2 * (4/5) * (A - ∑ i ∈ H, w i) + ∑ i ∈ J, (4/5 * w i)^2

theorem miss (w : I → ℝ) (r A : ℝ) (H J : Finset I) (x : I) (hx : x ∈ J) :
    deficit w r A H (J.erase x) = deficit w r A H J - (4/5 * w x)^2 := by
  unfold deficit
  rw [← sum_erase_add _ _ hx]
  ring

theorem hit (w : I → ℝ) (r A : ℝ) (H J : Finset I) (x : I)
    (hx : x ∈ J) (hn : x ∉ H) :
    deficit w r A (insert x H) (J.erase x) =
      deficit w r A H J - (1 - 4/5 * w x)^2 := by
  unfold deficit
  rw [card_insert_of_notMem hn, Nat.cast_succ, sum_insert hn,
    ← sum_erase_add J (fun i => (4/5 * w i)^2) hx]
  ring

/-- The recorded decisions match the hit pattern of every surviving label. -/
def agrees (S H J : Finset I) (L : Finset T) (F : T → Finset I) : Prop :=
  ∀ t ∈ L, ∀ x ∈ S, x ∉ J → (x ∈ F t ↔ x ∈ H)

private theorem unscale (p d o l : ℝ) (h : -(11/10) < p) (hd : d ≤ o) :
    exp (l * max 0 (p-d+11/10+o)) = exp (l * (p+11/10+o)) * exp (-(l*d)) := by
  rw [max_eq_right (by linarith : 0 ≤ p-d+11/10+o), ← exp_add]
  congr 1
  ring

/-- If the two possible squared losses admit summable exponential
weights, any cap at the terminal states controls the starting population.
The overshoot appears only once. -/
theorem prune (S : Finset I) (L : Finset T) (F : T → Finset I)
    (w : I → ℝ) (r : ℕ) (A c l o N : ℝ) (hl : 0 ≤ l) (hN : 0 ≤ N)
    (hb : ∀ x ∈ S, c ≤ w x →
      (4/5 * w x)^2 ≤ o ∧ (1 - 4/5 * w x)^2 ≤ o ∧
      exp (-(l * (4/5 * w x)^2)) + exp (-(l * (1 - 4/5 * w x)^2)) ≤ 1)
    (hcap : ∀ H ⊆ S, ∀ J ⊆ S, Disjoint H J → ∀ B ⊆ L, agrees S H J B F →
      (r < H.card ∨ deficit w r A H J ≤ -(11/10) ∨ (∀ i ∈ J, w i < c)) →
      (B.card : ℝ) ≤ N) :
    (L.card : ℝ) ≤ N * exp (l * max 0 (deficit w r A ∅ S + 11/10 + o)) := by
  classical
  suffices aux : ∀ J ⊆ S, ∀ H ⊆ S, Disjoint H J → ∀ B ⊆ L, agrees S H J B F →
      (B.card : ℝ) ≤ N * exp (l * max 0 (deficit w r A H J + 11/10 + o)) by
    exact aux S Subset.rfl ∅ (empty_subset _) (disjoint_empty_left _) L Subset.rfl
      (fun _ _ _ hx hn => (hn hx).elim)
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro hJ H hH hdis B hB hf
    by_cases he : r < H.card ∨ deficit w r A H J ≤ -(11/10) ∨ (∀ i ∈ J, w i < c)
    · exact (hcap H hH J hJ hdis B hB hf he).trans
        (le_mul_of_one_le_right hN (one_le_exp_iff.mpr (mul_nonneg hl (le_max_left _ _))))
    push Not at he
    obtain ⟨_,hp,x,hx,hw⟩ := he
    have hn : x ∉ H := fun h => disjoint_left.mp hdis h hx
    have hsub : J.erase x ⊆ S := (erase_subset _ _).trans hJ
    have h0 := ih (J.erase x) (erase_ssubset hx) hsub
    have h1 := h0 H hH (hdis.mono_right (erase_subset _ _))
      (B.filter fun t => x ∉ F t) ((filter_subset _ _).trans hB)
    have h2 := h0 (insert x H) (insert_subset (hJ hx) hH)
      (disjoint_insert_left.mpr ⟨notMem_erase _ _, hdis.mono_right (erase_subset _ _)⟩)
      (B.filter fun t => x ∈ F t) ((filter_subset _ _).trans hB)
    have hm : agrees S H (J.erase x) (B.filter fun t => x ∉ F t) F := by
      intro t ht y hy hy'
      obtain ⟨ht,hxt⟩ := mem_filter.mp ht
      by_cases h : y = x
      · subst y; simp [hxt,hn]
      exact hf t ht y hy (fun h' => hy' (mem_erase.mpr ⟨h,h'⟩))
    have hh : agrees S (insert x H) (J.erase x) (B.filter fun t => x ∈ F t) F := by
      intro t ht y hy hy'
      obtain ⟨ht,hxt⟩ := mem_filter.mp ht
      by_cases h : y = x
      · subst y; simp [hxt]
      rw [mem_insert, or_iff_right h]
      exact hf t ht y hy (fun h' => hy' (mem_erase.mpr ⟨h,h'⟩))
    obtain ⟨ho₁,ho₂,hs⟩ := hb x (hJ hx) hw
    have h := add_le_add (h1 hm) (h2 hh)
    rw [miss _ _ _ _ _ _ hx, hit _ _ _ _ _ _ hx hn, unscale _ _ _ _ hp ho₁,
      unscale _ _ _ _ hp ho₂, ← mul_add, ← mul_add, ← Nat.cast_add, add_comm
        (B.filter fun t => x ∉ F t).card, card_filter_add_card_filter_not] at h
    rw [max_eq_right (show 0 ≤ deficit w r A H J + 11/10 + o by
      linarith [sq_nonneg (4/5 * w x)])]
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exp_pos _).le hs) hN)

omit [DecidableEq I] in
/-- Once only light cells remain, their quadratic cost is linear in their mass. -/
theorem light (J : Finset I) (w : I → ℝ) (c : ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i ∧ w i ≤ c) :
    ∑ i ∈ J, (4/5 * w i)^2 ≤ 16/25*c * ∑ i ∈ J, w i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by nlinarith [mul_nonneg (hw i hi).1 (sub_nonneg.mpr (hw i hi).2)]

/-- The exceptional cases have a global upper bound U on the excess
of the weights over half occupancy. -/
theorem terminal (r h a C U T P : ℝ)
    (ha : r - h + C/32 ≤ a) (hc : r + C/32 - (h+U)/2 ≤ a)
    (hs : T-a ≤ 31*C/32) (hp : P ≤ r-h-2*(4/5)*a+16/25*(4/25)*T)
    (hu : 524*C - 4976*(r-U) ≤ -11000) :
    P ≤ -(11/10) := by
  linarith

/-- The population cost of one separating equation with the degrees
used in the conditioning argument. -/
def charge (r : ℕ) : ℕ :=
  2^29 * 2048 + (64*(2*r+1)+2)*2^20*2048 + 2^20

theorem budget (M : ℕ)
    (h : M ≤ 2^60 + 2^77 * 8 * charge 255 ∨ M ≤ 2^60 + 8 * charge (2^29)) :
    M < 154095187621958656428822154526901524485 := by
  rcases h with h | h
  · exact h.trans_lt (by decide)
  · exact h.trans_lt (by decide)

#print axioms budget
#print axioms miss
#print axioms hit
#print axioms prune
#print axioms light
#print axioms terminal

end ProximityGap.McaConditioning
