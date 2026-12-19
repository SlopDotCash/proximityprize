/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Separating affine products with the same total slope

Compose pairs of maps x ↦ aᵢ x and x ↦ sᵢ x + bᵢ, in index order
from outside to inside. In the difference of translations of two
words, the last unequal prefix isolates one independent coordinate.
The slope sᵢ can be a function of bᵢ, as for dilations about one.
-/

namespace ProximityGap.PaleyAffineWords

open Finset

variable {F : Type*} [Field F]

def pref (a : ℕ → F) (n : ℕ) : F := ∏ i ∈ range n, a i

def shift (a b : ℕ → F) (s : F → F) (n : ℕ) : F :=
  ∑ i ∈ range n, pref a (i + 1) * pref (s ∘ b) i * b i

/-- Append the innermost pair of maps. -/
theorem append_pair (a b : ℕ → F) (s : F → F) (n : ℕ) (x : F) :
    shift a b s (n + 1) + pref a (n + 1) * pref (s ∘ b) (n + 1) * x =
      shift a b s n + pref a n * pref (s ∘ b) n * (a n * (s (b n) * x + b n)) := by
  unfold shift pref
  rw [sum_range_succ, prod_range_succ, prod_range_succ]
  simp only [Function.comp_apply]
  ring

/-- Two different sequences of nonzero multipliers have a last
different prefix, even if their final products agree. -/
theorem last_prefix (a a' : ℕ → F) (n : ℕ)
    (ha : ∀ i < n, a i ≠ 0) (hne : ∃ i < n, a i ≠ a' i) :
    ∃ d < n, pref a (d + 1) ≠ pref a' (d + 1) ∧
      ∀ j < n, d < j → pref a (j + 1) = pref a' (j + 1) := by
  classical
  let T := (range n).filter fun i => pref a (i + 1) ≠ pref a' (i + 1)
  have hT : T.Nonempty := by
    by_contra h
    have he (i : ℕ) (hi : i < n) : pref a (i + 1) = pref a' (i + 1) :=
      Classical.byContradiction fun hh => h ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hh⟩⟩
    obtain ⟨i, hi, hd⟩ := hne
    have hp : pref a i = pref a' i := by
      cases i with
      | zero => simp [pref]
      | succ k => exact he k (Nat.lt_of_succ_lt hi)
    have h0 : pref a i ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => ha j (lt_trans (mem_range.mp hj) hi)
    have eq := he i hi
    change (∏ j ∈ range (i + 1), a j) = ∏ j ∈ range (i + 1), a' j at eq
    rw [prod_range_succ, prod_range_succ] at eq
    change pref a i * a i = pref a' i * a' i at eq
    rw [← hp] at eq
    exact hd (mul_left_cancel₀ h0 eq)
  obtain ⟨hm, hn⟩ := mem_filter.mp (T.max'_mem hT)
  refine ⟨T.max' hT, mem_range.mp hm, hn, fun j hj hd => ?_⟩
  by_contra hc
  exact (not_le.mpr hd) (le_max' T j (mem_filter.mpr ⟨mem_range.mpr hj, hc⟩))

/-- A coincidence of the translations fixes b d uniquely once the
other coordinates are known. -/
theorem unique_letter (a a' : ℕ → F) (s : F → F) (n : ℕ)
    (ha : ∀ i < n, a i ≠ 0) (hne : ∃ i < n, a i ≠ a' i) :
    ∃ d < n, ∀ b c : ℕ → F, (∀ i < n, s (b i) ≠ 0) →
      (∀ i < n, i ≠ d → b i = c i) →
      shift a b s n = shift a' b s n → shift a c s n = shift a' c s n → b d = c d := by
  obtain ⟨d, hd, hx, ht⟩ := last_prefix a a' n ha hne
  refine ⟨d, hd, fun b c hs he hb hc => ?_⟩
  have hp (i : ℕ) (hi : i ≤ d) : pref (s ∘ b) i = pref (s ∘ c) i := by
    refine prod_congr rfl fun j hj => ?_
    have hjd := lt_of_lt_of_le (mem_range.mp hj) hi
    exact congrArg s (he j (lt_trans hjd hd) (ne_of_lt hjd))
  have hz : shift a b s n - shift a' b s n - (shift a c s n - shift a' c s n) = 0 := by
    rw [hb, hc, sub_self, sub_self, sub_self]
  unfold shift at hz
  simp only [← sum_sub_distrib] at hz
  rw [sum_eq_single_of_mem d (mem_range.mpr hd)] at hz
  · have hn : pref (s ∘ b) d ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => hs j (lt_trans (mem_range.mp hj) hd)
    rw [← hp d le_rfl] at hz
    have h : (pref a (d + 1) - pref a' (d + 1)) * pref (s ∘ b) d * (b d - c d) = 0 := by
      rw [← hz]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr hx) hn))
  · intro j hj hjd
    rcases lt_or_gt_of_ne hjd with h | h
    · rw [hp j h.le, he j (mem_range.mp hj) hjd, sub_self]
    · rw [ht j (mem_range.mp hj) h, sub_self, sub_self, sub_self]

#print axioms append_pair
#print axioms last_prefix
#print axioms unique_letter

end ProximityGap.PaleyAffineWords
