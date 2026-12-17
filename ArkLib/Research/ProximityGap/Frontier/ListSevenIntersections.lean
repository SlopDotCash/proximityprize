/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Detecting block structure from sevenfold intersections

A smallest failure of the common residue condition creates two
smaller failures when the ambient sites are split by one test.
The lower bound on the number of sites doubles at each split.
-/

set_option autoImplicit false
namespace ProximityGap.ListSevenIntersections
open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Sites of the ambient set satisfying every test in the selected set. -/
def common (F : ι → Finset α) (A : Finset α) (s : Finset ι) : Finset α :=
  A.filter fun x => ∀ i ∈ s, x ∈ F i

theorem common_insert (F : ι → Finset α) (A : Finset α) (s : Finset ι) (i : ι) :
    common F A (insert i s) = common F (A ∩ F i) s := by
  ext x
  simp [common, and_assoc]

omit [DecidableEq ι] in
theorem split_card (F : ι → Finset α) (A : Finset α) (s : Finset ι) (i : ι) :
    (common F (A \ F i) s).card + (common F (A ∩ F i) s).card = (common F A s).card := by
  have h₁ : common F (A \ F i) s = common F A s \ F i := by
    ext x
    simp [common, and_assoc, and_left_comm, and_comm]
  have h₂ : common F (A ∩ F i) s = common F A s ∩ F i := by
    ext x
    simp [common, and_assoc, and_left_comm, and_comm]
  rw [h₁, h₂, card_sdiff_add_card_inter]

private theorem insert_strict {s t : Finset ι} {i : ι} (hi : i ∉ s) (ht : t ⊂ s) :
    insert i t ⊂ insert i s := by
  refine ⟨insert_subset_insert i ht.1, fun h => ht.2 ?_⟩
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  exact (mem_insert.mp (h (mem_insert_of_mem hj))).resolve_left hji

omit [DecidableEq ι] in
/-- A minimal failure on `s` forces exponentially many sites. The one
possible exceptional cell is allowed a deficit of one block. -/
theorem mass_of_failure (F : ι → Finset α) (s : Finset ι) (A : Finset α)
    (m g : ℕ) (ne : s.Nonempty)
    (proper : ∀ t ⊂ s, (common F A t).card ≡ g [MOD m])
    (bad : ¬ (common F A s).card ≡ g [MOD m]) :
    2^(s.card-1)*m ≤ A.card + if g = 0 then 0 else m := by
  classical
  induction s using Finset.induction_on generalizing A g with
  | empty => simp at ne
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel]
    rw [common_insert] at bad
    have base : (common F A s).card ≡ g [MOD m] :=
      proper s (ssubset_insert hi)
    by_cases hs : s.Nonempty
    · have good₁ : ∀ t ⊂ s, (common F (A ∩ F i) t).card ≡ g [MOD m] := by
        intro t ht
        rw [← common_insert]
        exact proper _ (insert_strict hi ht)
      have good₂ : ∀ t ⊂ s, (common F (A \ F i) t).card ≡ 0 [MOD m] := by
        intro t ht
        have h := proper t (ht.trans (ssubset_insert hi))
        rw [← split_card F A t i] at h
        exact (good₁ t ht).add_right_cancel (by simpa using h)
      have bad₂ : ¬ (common F (A \ F i) s).card ≡ 0 [MOD m] := by
        intro h
        apply bad
        rw [← split_card F A s i] at base
        exact h.add_left_cancel (by simpa using base)
      have pos := ih (A ∩ F i) g hs good₁ bad
      have neg := ih (A \ F i) 0 hs good₂ bad₂
      have succ : 2^s.card*m = 2*(2^(s.card-1)*m) := by
        have hp := card_pos.mpr hs
        calc
          _ = 2^(s.card-1+1)*m := by rw [Nat.sub_add_cancel hp]
          _ = _ := by rw [pow_succ]; ring
      rw [succ]
      have h := card_sdiff_add_card_inter A (F i)
      simp only [↓reduceIte, add_zero] at neg
      omega
    · have se := not_nonempty_iff_eq_empty.mp hs
      subst s
      simp only [card_empty, pow_zero, one_mul]
      split_ifs with hg
      · subst g
        have test (B : Finset α) : common F B ∅ = B := by simp [common]
        rw [test] at base bad
        have ha : 0 < A.card := by
          by_contra! h
          have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
          simp [he, Nat.ModEq] at bad
        simpa using Nat.le_of_dvd ha (Nat.modEq_zero_iff_dvd.mp base)
      · omega

omit [DecidableEq ι] in
/-- Seven tests suffice for arbitrary intersections when a single test,
with a block of slack, uses fewer than 64 blocks. -/
theorem seven_suffice (F : ι → Finset α) (A : Finset α) (m g : ℕ)
    (small : ∀ i, (A ∩ F i).card + m < 64 * m)
    (localTest : ∀ t : Finset ι, t.Nonempty → t.card ≤ 7 →
      (common F A t).card ≡ g [MOD m]) (s : Finset ι) (ne : s.Nonempty) :
    (common F A s).card ≡ g [MOD m] := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ 7
    · exact localTest s ne hs
    obtain ⟨i, hi⟩ := ne
    let u := s.erase i
    have hu : insert i u = s := insert_erase hi
    have hc : u.card + 1 = s.card := card_erase_add_one hi
    have hne : u.Nonempty := card_pos.mp (by omega)
    have hn : i ∉ u := notMem_erase i s
    have proper : ∀ t ⊂ u, (common F (A ∩ F i) t).card ≡ g [MOD m] := by
      intro t ht
      rw [← common_insert]
      exact ih _ (hu ▸ insert_strict hn ht) (insert_nonempty _ _)
    by_contra bad
    have fail : ¬ (common F (A ∩ F i) u).card ≡ g [MOD m] := by
      rwa [← common_insert, hu]
    have h := mass_of_failure F u (A ∩ F i) m g hne proper fail
    have hp : 2^6 ≤ (2:ℕ)^(u.card-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h' := Nat.mul_le_mul_right m hp
    have h'' := small i
    norm_num at h'
    split_ifs at h <;> omega

#print axioms common_insert
#print axioms split_card
#print axioms mass_of_failure
#print axioms seven_suffice
end ProximityGap.ListSevenIntersections
