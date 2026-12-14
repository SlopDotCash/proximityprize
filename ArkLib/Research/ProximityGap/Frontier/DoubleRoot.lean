/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.SponsorListLift

/-!
# Two choices for the extra root

An assignment of total size 129 can use root 192 or root 64. Their
locator values at zero, one and minus one differ by factors -1, -ι, ι.
A shift of the exponent label by 384 absorbs both of the first two
factors. The discrepancy in the last is absorbed by the existing sign bit.
-/

namespace ProximityGap.DoubleRoot

open Finset Polynomial SponsorRegimeCeilings SponsorListLift

set_option maxRecDepth 20000

abbrev Blocks := Fin 9 × Fin 2 → Fin 272
abbrev Choice := Blocks × Bool

def sites (z : Choice) : Finset (Fin 256) :=
  if z.2 then insert 64 ((member z.1).erase 192) else member z.1

def phase (z : Choice) : ℕ :=
  (∑ i ∈ member z.1, i.val) + (if z.2 then 384 else 0)

def signIdx (z : Choice) : ℕ := sgn z.1 + (if z.2 then 1 else 0)

theorem absent (f : Blocks) : (64 : Fin 256) ∉ member f :=
  fun h => (mem_member_val h).2.1 rfl

theorem sites_inj : Function.Injective sites := by
  rintro ⟨f, b⟩ ⟨k, c⟩ h
  have keep (u : Blocks) : (64 : Fin 256) ∉ (member u).erase 192 :=
    fun h => absent u (mem_of_mem_erase h)
  cases b <;> cases c <;> simp only [sites, Bool.false_eq_true, ite_false, ite_true] at h
  · rw [member_injective h]
  · exact (absent f (by rw [h]; exact mem_insert_self _ _)).elim
  · exact (absent k (by rw [← h]; exact mem_insert_self _ _)).elim
  · have e := congrArg (fun T : Finset (Fin 256) => T.erase 64) h
    simp only [erase_insert (keep _)] at e
    rw [erase_inj e]

theorem shape (z : Choice) (hc : (member z.1).card = 130) :
    (sites z).card = 130 ∧ (0 : Fin 256) ∉ sites z ∧ (128 : Fin 256) ∉ sites z := by
  have h0 : (0 : Fin 256) ∉ member z.1 := fun h => (mem_member_val h).1 rfl
  have h1 : (128 : Fin 256) ∉ member z.1 := fun h => (mem_member_val h).2.2 rfl
  have h64 : (64 : Fin 256) ∉ (member z.1).erase 192 :=
    fun h => absent _ (mem_of_mem_erase h)
  unfold sites
  split
  · refine ⟨by rw [card_insert_of_notMem h64, card_erase_of_mem (root_mem _), hc], ?_, ?_⟩
    · simp [h0, show (0 : Fin 256) ≠ 64 by decide]
    · simp [h1, show (128 : Fin 256) ≠ 64 by decide]
  · exact ⟨hc, h0, h1⟩

variable {F : Type} [Field F]

noncomputable def atPoint (ω : F) (S : Finset (Fin 256)) (x : F) :=
  ∏ i ∈ S, (x - (ω ^ i.val) ^ 2)

theorem swap_root {ω : F} (hω : ω ^ 256 = -1) (f : Blocks) (x c : F)
    (hc : x - ω ^ 128 = c * (x - -ω ^ 128)) :
    atPoint ω (sites (f, true)) x = c * atPoint ω (member f) x := by
  have h64 : (64 : Fin 256) ∉ (member f).erase 192 :=
    fun h => absent _ (mem_of_mem_erase h)
  have ht : (ω ^ 192) ^ 2 = -ω ^ 128 := by
    rw [← pow_mul, show 192 * 2 = 256 + 128 by rfl, pow_add, hω, neg_one_mul]
  simp only [atPoint, sites, ite_true, prod_insert h64]
  rw [← mul_prod_erase (member f) (fun i => x - (ω ^ i.val) ^ 2) (root_mem f)]
  change (x - (ω ^ 64) ^ 2) * _ = c * ((x - (ω ^ 192) ^ 2) * _)
  rw [(roots_of hω).2.1, ht, hc, mul_assoc]

set_option maxHeartbeats 1600000 in
theorem three {ω : F} (hω : ω ^ 256 = -1) (z : Choice) (hc : (member z.1).card = 130) :
    atPoint ω (sites z) 0 = (-1) ^ 130 * (ω ^ phase z) ^ 2 ∧
    atPoint ω (sites z) 1 = (-(ω ^ 128)) ^ 130 * ω ^ phase z * memberWeight ω ∧
    atPoint ω (sites z) (-1) = -negVal ω (phase z) (signIdx z) (dvec z.1) := by
  have h0 : atPoint ω (member z.1) 0 =
      (-1) ^ 130 * (ω ^ (∑ i ∈ member z.1, i.val)) ^ 2 := by
    rw [atPoint, AnchoredHalfRateSponsorList.locator_zero, hc]
  have h1 : atPoint ω (member z.1) 1 =
      (-(ω ^ 128)) ^ 130 * ω ^ (∑ i ∈ member z.1, i.val) * memberWeight ω := by
    rw [atPoint, locator_one hω, hc]
  have hn : atPoint ω (member z.1) (-1) =
      -negVal ω (∑ i ∈ member z.1, i.val) (sgn z.1) (dvec z.1) := even_neg hω _ hc
  rcases z with ⟨f, b⟩
  cases b
  · simp only [sites, phase, signIdx, Bool.false_eq_true, ite_false, add_zero]
    dsimp only at h0 h1 hn
    exact ⟨h0, h1, hn⟩
  · have hi := (roots_of hω).1
    have ht : ω ^ 384 = -ω ^ 128 := by
      rw [show 384 = 256 + 128 by rfl, pow_add, hω, neg_one_mul]
    dsimp only at h0 h1 hn
    simp only [phase, signIdx, ite_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [swap_root hω f 0 (-1) (by ring), h0, pow_add, ht, mul_pow, neg_sq, hi]
      ring
    · rw [swap_root hω f 1 (-(ω ^ 128)) (by linear_combination hi), h1, pow_add, ht]
      ring
    · rw [swap_root hω f (-1) (ω ^ 128) (by linear_combination -hi), hn]
      simp only [negVal, pow_add, ht, pow_one]
      ring

#print axioms sites_inj
#print axioms shape
#print axioms three

end ProximityGap.DoubleRoot
