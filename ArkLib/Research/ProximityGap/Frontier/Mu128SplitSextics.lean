/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Full sextic pencils on the named 128-site subgroups (`mu128-split-sextics.md`)

Standalone Mathlib-only formalization of the `K_4` two-full-triangle lemma, the single-site
coincidence deficit classification (`r - c`), the septic eligible-triangle count for `D ≤ 3`, and
the conditional four-word septic coincidence cap `C ≤ 38` from
`docs/research/proximity-gap/mu128-split-sextics.md`:

1. **`k4_two_full_triangles`:** for symmetric edge counts `e01, e02, e03, e12, e13, e23 ≤ d`
   with total sum `≥ 6 * d - 1` (deficit `≤ 1`), proves that at least one pair of
   distinct triangles of `K_4` has all `5` distinct edges equal to `d`.
2. **`k4_septic_eligible_triangles`:** for `e01, e02, e03, e12, e13, e23 ≤ 7` with deficit
   `D = ∑ (7 - e_ij) ≤ 3`, calling a triangle eligible when its sorted edge counts are `(7, 7, 7)`
   or `(7, 7, 6)`, proves `3 - D < (# eligible triangles)` (covering `D = 0, 1, 2, 3`, where the
   minimum eligible counts are `4, 4, 2, 1`).
3. **`site_coincidence_deficit`:** for any four values `a, b, c, d : α` (`[DecidableEq α]`),
   counting equal unordered pairs `r` and useful coincidences `u = (max multiplicity) - 1`, proves
   `u ≤ r ∧ (r - u = 3 ↔ a = b ∧ b = c ∧ c = d)`.
4. **`septic_four_word_cap`:** combines the identity `D + W = 42 - C`, the quadruple-site bound
   (when a quadruple site forces `D = 0`, `W = 3`, leaving `C - 3 ≤ 34` from the sextic bound),
   and `k4_septic_eligible_triangles` (`W ≤ 3 - D < #elig` contradicts exclusion of disjoint
   eligible triangles) to prove `C ≤ 38`.

This file does NOT formalize the `48,446`-orbit ternary census (`1,828` directed / `142` unordered
triples), antipodal closure lifting over the two named primes, the `μ_64` cubic maximum `16`, the
sextic bound `C ≤ 34` (taken as hypothesis in `septic_four_word_cap`), or
`scripts/probes/probe_mu128_split_sextics.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu128SplitSextics

/-! ### 1. Two full triangles in `K_4` when total deficit is at most `1` -/

theorem k4_two_full_triangles (d e01 e02 e03 e12 e13 e23 : ℕ)
    (h01 : e01 ≤ d) (h02 : e02 ≤ d) (h03 : e03 ≤ d)
    (h12 : e12 ≤ d) (h13 : e13 ≤ d) (h23 : e23 ≤ d)
    (hsum : 6 * d ≤ e01 + e02 + e03 + e12 + e13 + e23 + 1) :
    (e01 = d ∧ e02 = d ∧ e12 = d ∧ e03 = d ∧ e13 = d) ∨
    (e01 = d ∧ e02 = d ∧ e12 = d ∧ e03 = d ∧ e23 = d) ∨
    (e01 = d ∧ e02 = d ∧ e12 = d ∧ e13 = d ∧ e23 = d) ∨
    (e01 = d ∧ e03 = d ∧ e13 = d ∧ e02 = d ∧ e23 = d) ∨
    (e01 = d ∧ e03 = d ∧ e13 = d ∧ e12 = d ∧ e23 = d) ∨
    (e02 = d ∧ e03 = d ∧ e23 = d ∧ e12 = d ∧ e13 = d) := by
  omega

/-! ### 2. Septic eligible triangles in `K_4` for total deficit `D ≤ 3` -/

def isElig (a b c : ℕ) : Bool :=
  (a == 7 && b == 7 && c == 7) ||
  (a == 7 && b == 7 && c == 6) ||
  (a == 7 && b == 6 && c == 7) ||
  (a == 6 && b == 7 && c == 7)

def eligCount (e01 e02 e03 e12 e13 e23 : ℕ) : ℕ :=
  (if isElig e01 e02 e12 then 1 else 0) +
  (if isElig e01 e03 e13 then 1 else 0) +
  (if isElig e02 e03 e23 then 1 else 0) +
  (if isElig e12 e13 e23 then 1 else 0)

theorem k4_septic_eligible_triangles (e01 e02 e03 e12 e13 e23 : ℕ)
    (h01 : e01 ≤ 7) (h02 : e02 ≤ 7) (h03 : e03 ≤ 7)
    (h12 : e12 ≤ 7) (h13 : e13 ≤ 7) (h23 : e23 ≤ 7)
    (hD : (7 - e01) + (7 - e02) + (7 - e03) + (7 - e12) + (7 - e13) + (7 - e23) ≤ 3) :
    let D : ℕ := (7 - e01) + (7 - e02) + (7 - e03) + (7 - e12) + (7 - e13) + (7 - e23)
    3 - D < eligCount e01 e02 e03 e12 e13 e23 := by
  dsimp only [eligCount, isElig]
  set d01 := 7 - e01; set d02 := 7 - e02; set d03 := 7 - e03
  set d12 := 7 - e12; set d13 := 7 - e13; set d23 := 7 - e23
  set t0 := d01 + d02 + d12; set t1 := d01 + d03 + d13
  set t2 := d02 + d03 + d23; set t3 := d12 + d13 + d23
  have ht0 : t0 ≤ 1 → (((e01 == 7 && e02 == 7 && e12 == 7) ||
      (e01 == 7 && e02 == 7 && e12 == 6) || (e01 == 7 && e02 == 6 && e12 == 7) ||
      (e01 == 6 && e02 == 7 && e12 == 7)) = true) := by
    intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have ht1 : t1 ≤ 1 → (((e01 == 7 && e03 == 7 && e13 == 7) ||
      (e01 == 7 && e03 == 7 && e13 == 6) || (e01 == 7 && e03 == 6 && e13 == 7) ||
      (e01 == 6 && e03 == 7 && e13 == 7)) = true) := by
    intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have ht2 : t2 ≤ 1 → (((e02 == 7 && e03 == 7 && e23 == 7) ||
      (e02 == 7 && e03 == 7 && e23 == 6) || (e02 == 7 && e03 == 6 && e23 == 7) ||
      (e02 == 6 && e03 == 7 && e23 == 7)) = true) := by
    intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have ht3 : t3 ≤ 1 → (((e12 == 7 && e13 == 7 && e23 == 7) ||
      (e12 == 7 && e13 == 7 && e23 == 6) || (e12 == 7 && e13 == 6 && e23 == 7) ||
      (e12 == 6 && e13 == 7 && e23 == 7)) = true) := by
    intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
  have hsum_t : t0 + t1 + t2 + t3 = 2 * (d01 + d02 + d03 + d12 + d13 + d23) := by omega
  have hi0 : (if t0 ≤ 1 then 1 else 0) ≤
      (if ((e01 == 7 && e02 == 7 && e12 == 7) || (e01 == 7 && e02 == 7 && e12 == 6) ||
        (e01 == 7 && e02 == 6 && e12 == 7) || (e01 == 6 && e02 == 7 && e12 == 7))
      then 1 else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (ht0 h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hi1 : (if t1 ≤ 1 then 1 else 0) ≤
      (if ((e01 == 7 && e03 == 7 && e13 == 7) || (e01 == 7 && e03 == 7 && e13 == 6) ||
        (e01 == 7 && e03 == 6 && e13 == 7) || (e01 == 6 && e03 == 7 && e13 == 7))
      then 1 else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (ht1 h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hi2 : (if t2 ≤ 1 then 1 else 0) ≤
      (if ((e02 == 7 && e03 == 7 && e23 == 7) || (e02 == 7 && e03 == 7 && e23 == 6) ||
        (e02 == 7 && e03 == 6 && e23 == 7) || (e02 == 6 && e03 == 7 && e23 == 7))
      then 1 else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (ht2 h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hi3 : (if t3 ≤ 1 then 1 else 0) ≤
      (if ((e12 == 7 && e13 == 7 && e23 == 7) || (e12 == 7 && e13 == 7 && e23 == 6) ||
        (e12 == 7 && e13 == 6 && e23 == 7) || (e12 == 6 && e13 == 7 && e23 == 7))
      then 1 else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (ht3 h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hcount : 3 - (d01 + d02 + d03 + d12 + d13 + d23) <
      (if t0 ≤ 1 then 1 else 0) + (if t1 ≤ 1 then 1 else 0) +
      (if t2 ≤ 1 then 1 else 0) + (if t3 ≤ 1 then 1 else 0) := by
    by_cases c0 : t0 ≤ 1 <;> by_cases c1 : t1 ≤ 1 <;>
      by_cases c2 : t2 ≤ 1 <;> by_cases c3 : t3 ≤ 1 <;>
      simp only [c0, c1, c2, c3, ite_true, ite_false] <;> omega
  exact lt_of_lt_of_le hcount
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi0 hi1) hi2) hi3)

/-! ### 3. Single-site equal-pair vs useful-coincidence deficit -/

def pairEq {α : Type*} [DecidableEq α] (a b c d : α) : ℕ :=
  (if a = b then 1 else 0) + (if a = c then 1 else 0) + (if a = d then 1 else 0) +
  (if b = c then 1 else 0) + (if b = d then 1 else 0) + (if c = d then 1 else 0)

def maxMult {α : Type*} [DecidableEq α] (a b c d : α) : ℕ :=
  let m (x : α) : ℕ :=
    (if a = x then 1 else 0) + (if b = x then 1 else 0) +
    (if c = x then 1 else 0) + (if d = x then 1 else 0)
  max (max (m a) (m b)) (max (m c) (m d))

theorem site_coincidence_deficit {α : Type*} [DecidableEq α] (a b c d : α) :
    let r : ℕ := pairEq a b c d
    let u : ℕ := maxMult a b c d - 1
    u ≤ r ∧ (r - u = 3 ↔ a = b ∧ b = c ∧ c = d) := by
  dsimp only [pairEq, maxMult]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had; simp
      · have hda : d ≠ a := Ne.symm had
        simp [had, hda]
    · have hca : c ≠ a := Ne.symm hac
      by_cases had : a = d
      · subst had; simp [hac, hca]
      · have hda : d ≠ a := Ne.symm had
        by_cases hcd : c = d
        · subst hcd; simp [hac, hca]
        · have hdc : d ≠ c := Ne.symm hcd
          simp [hac, hca, had, hda, hcd, hdc]
  · have hba : b ≠ a := Ne.symm hab
    by_cases hac : a = c
    · subst hac
      by_cases had : a = d
      · subst had; simp [hab, hba]
      · have hda : d ≠ a := Ne.symm had
        by_cases hbd : b = d
        · subst hbd; simp [hab, hba]
        · have hdb : d ≠ b := Ne.symm hbd
          simp [hab, hba, had, hda, hbd, hdb]
    · have hca : c ≠ a := Ne.symm hac
      by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc; simp [hab, hba]
        · have hcb : c ≠ b := Ne.symm hbc
          simp [hab, hba, hac, hca, hbc, hcb]
      · have hda : d ≠ a := Ne.symm had
        by_cases hbc : b = c
        · subst hbc
          by_cases hbd : b = d
          · subst hbd; simp [hab, hba]
          · have hdb : d ≠ b := Ne.symm hbd
            simp [hab, hba, had, hda, hbd, hdb]
        · have hcb : c ≠ b := Ne.symm hbc
          by_cases hbd : b = d
          · subst hbd; simp [hab, hba, hac, hca, hbc, hcb]
          · have hdb : d ≠ b := Ne.symm hbd
            by_cases hcd : c = d
            · subst hcd; simp [hab, hba, hac, hca, hbc, hcb]
            · have hdc : d ≠ c := Ne.symm hcd
              simp [hab, hba, hac, hca, had, hda, hbc, hcb, hbd, hdb, hcd, hdc]

/-! ### 4. Conditional four-word septic coincidence bound `C ≤ 38` -/

theorem septic_four_word_cap (C D W e01 e02 e03 e12 e13 e23 : ℕ)
    (h01 : e01 ≤ 7) (h02 : e02 ≤ 7) (h03 : e03 ≤ 7)
    (h12 : e12 ≤ 7) (h13 : e13 ≤ 7) (h23 : e23 ≤ 7)
    (hDdef : D = (7 - e01) + (7 - e02) + (7 - e03) + (7 - e12) + (7 - e13) + (7 - e23))
    (hsum : D + W + C = 42)
    (hquad : ∀ _ : 3 ≤ W, C - 3 ≤ 34)
    (hno_disj : ∀ _ : W < 3, eligCount e01 e02 e03 e12 e13 e23 ≤ W) :
    C ≤ 38 := by
  by_contra hgt
  have hC39 : 39 ≤ C := by omega
  have hDW : D + W ≤ 3 := by omega
  by_cases hW3 : 3 ≤ W
  · have hq := hquad hW3
    omega
  · have hD3 : D ≤ 3 := by omega
    have helig := k4_septic_eligible_triangles e01 e02 e03 e12 e13 e23
      h01 h02 h03 h12 h13 h23 (by omega)
    dsimp only at helig
    have hnd := hno_disj (by omega)
    omega

end ArkLib.Research.ProximityGap.Frontier.Mu128SplitSextics
