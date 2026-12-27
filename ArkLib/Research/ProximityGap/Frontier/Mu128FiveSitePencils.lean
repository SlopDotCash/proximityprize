/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Five-point fibers for split pencils on the 128-site subgroup (`mu128-five-site-pencils.md`)

Standalone Mathlib-only formalization of the quoted five-site histogram table sums, the complete
finite `K_4` deficit/common-triple case analysis proving `C ≤ 33` for four sextics (and the unique
`(6,6,6) + (5,5,5)` equality configuration), and the septic common-root arithmetic from
`docs/research/proximity-gap/mu128-five-site-pencils.md`:

1. **`five_site_histogram_sums`:** verifies the quoted representative and table sums:
   - `4085 + 651 = 4736` (all-even + mixed orbit representatives),
   - Degree `5`: `2 + 6 = 8`, `2 * 8 = 16`,
   - Degree `6`: `8 + 318 + 4 + 275 + 996 = 1601`, `2 * 1601 = 3202`, `280 ≤ 996`,
   - Degree `7`: `35 + 31 + 9 + 18 = 93`, `2 * 93 = 186`.
2. **`sextic_four_word_classification`:** for six edge deficits `d01, d02, d03, d12, d13, d23 : ℕ`
   and four triangle common-triple counts `t012, t013, t023, t123 : ℕ` with `D + T ≤ 3`
   (`D = ∑ d_ij`, `T = ∑ t_k`), imposing the census exclusions:
   - no `(6, 6, 5)` triangle with `t = 0` (i.e. sum of edge deficits `= 1` implies `1 ≤ t`),
   - no `(6, 6, 6)` triangle with `t = 1` (i.e. sum of edge deficits `= 0` implies `t ≠ 1`),
   - no pair of distinct triangles both having `(6, 6, 6)` and `t = 0`,
   proves that `D + T = 3`, all `t_k = 0`, and some vertex has all three incident deficits equal
   to `1` while the opposite triangle has all three deficits equal to `0` (hence `C = 36 - D - W
   ≤ 33`, with equality only in that unique orbit!).
3. **`septic_common_root_caps`:** verifies `6 + 30 = 36` (two common roots) and `3 + 33 = 36`
   (one common root).

This file does NOT formalize the `4,085` / `651` ternary kernel census (`16`, `3,202`, `186`
directed candidates), the `280` sextic field extractions, the `C ≤ 32` cubic-in-`X^2` bound
(`mu128-split-sextics.md`), or `scripts/probes/probe_mu128_five_site_pencils.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Mu128FiveSitePencils

/-! ### 1. Quoted table sums and orbit counts -/

theorem five_site_histogram_sums :
    4085 + 651 = 4736 ∧
    2 + 6 = 8 ∧ 2 * 8 = 16 ∧
    8 + 318 + 4 + 275 + 996 = 1601 ∧ 2 * 1601 = 3202 ∧ 280 ≤ 996 ∧
    35 + 31 + 9 + 18 = 93 ∧ 2 * 93 = 186 := by
  norm_num

/-! ### 2. Unique surviving sextic four-word deficit pattern (`C ≤ 33`) -/

private lemma case_D_zero (t012 t013 t023 t123 : ℕ)
    (hT : t012 + t013 + t023 + t123 ≤ 3)
    (_ht0 : t012 ≠ 1) (_ht1 : t013 ≠ 1) (_ht2 : t023 ≠ 1) (_ht3 : t123 ≠ 1) :
    (t012 = 0 ∧ t013 = 0) ∨ (t012 = 0 ∧ t023 = 0) ∨ (t012 = 0 ∧ t123 = 0) ∨
    (t013 = 0 ∧ t023 = 0) ∨ (t013 = 0 ∧ t123 = 0) ∨ (t023 = 0 ∧ t123 = 0) := by
  omega

private lemma case_D_two_all_le1 (d01 d02 d03 d12 d13 d23 t012 t013 t023 t123 : ℕ)
    (hD : d01 + d02 + d03 + d12 + d13 + d23 = 2)
    (hT : t012 + t013 + t023 + t123 ≤ 1)
    (hl : d01 ≤ 1 ∧ d02 ≤ 1 ∧ d03 ≤ 1 ∧ d12 ≤ 1 ∧ d13 ≤ 1 ∧ d23 ≤ 1)
    (h665_012 : d01 + d02 + d12 = 1 → 1 ≤ t012)
    (h665_013 : d01 + d03 + d13 = 1 → 1 ≤ t013)
    (h665_023 : d02 + d03 + d23 = 1 → 1 ≤ t023)
    (h665_123 : d12 + d13 + d23 = 1 → 1 ≤ t123) : False := by
  have hlt : 2 ≤ (if d01 + d02 + d12 = 1 then 1 else 0) +
      (if d01 + d03 + d13 = 1 then 1 else 0) +
      (if d02 + d03 + d23 = 1 then 1 else 0) +
      (if d12 + d13 + d23 = 1 then 1 else 0) := by
    by_cases c0 : d01 + d02 + d12 = 1 <;> by_cases c1 : d01 + d03 + d13 = 1 <;>
      by_cases c2 : d02 + d03 + d23 = 1 <;> by_cases c3 : d12 + d13 + d23 = 1 <;>
      simp only [c0, c1, c2, c3, ite_true, ite_false] <;> omega
  have a0 : (if d01 + d02 + d12 = 1 then 1 else 0) ≤ t012 := by
    split_ifs with h
    · exact h665_012 h
    · exact Nat.zero_le _
  have a1 : (if d01 + d03 + d13 = 1 then 1 else 0) ≤ t013 := by
    split_ifs with h
    · exact h665_013 h
    · exact Nat.zero_le _
  have a2 : (if d02 + d03 + d23 = 1 then 1 else 0) ≤ t023 := by
    split_ifs with h
    · exact h665_023 h
    · exact Nat.zero_le _
  have a3 : (if d12 + d13 + d23 = 1 then 1 else 0) ≤ t123 := by
    split_ifs with h
    · exact h665_123 h
    · exact Nat.zero_le _
  have hlb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a0 a1) a2) a3
  omega

private lemma case_D_three_no_zero_pairs (s0 s1 s2 s3 : ℕ)
    (hsum : s0 + s1 + s2 + s3 = 6)
    (h0 : s0 = 0 ∨ 2 ≤ s0) (h1 : s1 = 0 ∨ 2 ≤ s1)
    (h2 : s2 = 0 ∨ 2 ≤ s2) (h3 : s3 = 0 ∨ 2 ≤ s3)
    (n01 : ¬(s0 = 0 ∧ s1 = 0)) (n02 : ¬(s0 = 0 ∧ s2 = 0)) (n03 : ¬(s0 = 0 ∧ s3 = 0))
    (n12 : ¬(s1 = 0 ∧ s2 = 0)) (n13 : ¬(s1 = 0 ∧ s3 = 0)) (n23 : ¬(s2 = 0 ∧ s3 = 0)) :
    (s0 = 0 ∧ s1 = 2 ∧ s2 = 2 ∧ s3 = 2) ∨
    (s1 = 0 ∧ s0 = 2 ∧ s2 = 2 ∧ s3 = 2) ∨
    (s2 = 0 ∧ s0 = 2 ∧ s1 = 2 ∧ s3 = 2) ∨
    (s3 = 0 ∧ s0 = 2 ∧ s1 = 2 ∧ s2 = 2) := by
  rcases h0 with z0 | g0 <;> rcases h1 with z1 | g1 <;>
    rcases h2 with z2 | g2 <;> rcases h3 with z3 | g3
  · exact absurd ⟨z0, z1⟩ n01
  · exact absurd ⟨z0, z1⟩ n01
  · exact absurd ⟨z0, z1⟩ n01
  · exact absurd ⟨z0, z1⟩ n01
  · exact absurd ⟨z0, z2⟩ n02
  · exact absurd ⟨z0, z2⟩ n02
  · exact absurd ⟨z0, z3⟩ n03
  · exact Or.inl ⟨z0, by omega, by omega, by omega⟩
  · exact absurd ⟨z1, z2⟩ n12
  · exact absurd ⟨z1, z2⟩ n12
  · exact absurd ⟨z1, z3⟩ n13
  · exact Or.inr (Or.inl ⟨z1, by omega, by omega, by omega⟩)
  · exact absurd ⟨z2, z3⟩ n23
  · exact Or.inr (Or.inr (Or.inl ⟨z2, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨z3, by omega, by omega, by omega⟩))
  · omega

theorem sextic_four_word_classification
    (d01 d02 d03 d12 d13 d23 t012 t013 t023 t123 : ℕ)
    (hsum : d01 + d02 + d03 + d12 + d13 + d23 + t012 + t013 + t023 + t123 ≤ 3)
    (h665_012 : d01 + d02 + d12 = 1 → 1 ≤ t012)
    (h665_013 : d01 + d03 + d13 = 1 → 1 ≤ t013)
    (h665_023 : d02 + d03 + d23 = 1 → 1 ≤ t023)
    (h665_123 : d12 + d13 + d23 = 1 → 1 ≤ t123)
    (h666_012 : d01 + d02 + d12 = 0 → t012 ≠ 1)
    (h666_013 : d01 + d03 + d13 = 0 → t013 ≠ 1)
    (h666_023 : d02 + d03 + d23 = 0 → t023 ≠ 1)
    (h666_123 : d12 + d13 + d23 = 0 → t123 ≠ 1)
    (hno2_1 : ¬(d01 + d02 + d12 = 0 ∧ t012 = 0 ∧ d01 + d03 + d13 = 0 ∧ t013 = 0))
    (hno2_2 : ¬(d01 + d02 + d12 = 0 ∧ t012 = 0 ∧ d02 + d03 + d23 = 0 ∧ t023 = 0))
    (hno2_3 : ¬(d01 + d02 + d12 = 0 ∧ t012 = 0 ∧ d12 + d13 + d23 = 0 ∧ t123 = 0))
    (hno2_4 : ¬(d01 + d03 + d13 = 0 ∧ t013 = 0 ∧ d02 + d03 + d23 = 0 ∧ t023 = 0))
    (hno2_5 : ¬(d01 + d03 + d13 = 0 ∧ t013 = 0 ∧ d12 + d13 + d23 = 0 ∧ t123 = 0))
    (hno2_6 : ¬(d02 + d03 + d23 = 0 ∧ t023 = 0 ∧ d12 + d13 + d23 = 0 ∧ t123 = 0)) :
    t012 = 0 ∧ t013 = 0 ∧ t023 = 0 ∧ t123 = 0 ∧
    ((d01 = 1 ∧ d02 = 1 ∧ d03 = 1 ∧ d12 = 0 ∧ d13 = 0 ∧ d23 = 0) ∨
     (d01 = 1 ∧ d12 = 1 ∧ d13 = 1 ∧ d02 = 0 ∧ d03 = 0 ∧ d23 = 0) ∨
     (d02 = 1 ∧ d12 = 1 ∧ d23 = 1 ∧ d01 = 0 ∧ d03 = 0 ∧ d13 = 0) ∨
     (d03 = 1 ∧ d13 = 1 ∧ d23 = 1 ∧ d01 = 0 ∧ d02 = 0 ∧ d12 = 0)) := by
  have hD3 : d01 + d02 + d03 + d12 + d13 + d23 = 3 := by
    by_contra hne
    have hD2 : d01 + d02 + d03 + d12 + d13 + d23 = 0 ∨
        d01 + d02 + d03 + d12 + d13 + d23 = 1 ∨
        d01 + d02 + d03 + d12 + d13 + d23 = 2 := by omega
    rcases hD2 with hD0 | hD1 | hD2
    · rcases case_D_zero t012 t013 t023 t123 (by omega)
          (h666_012 (by omega)) (h666_013 (by omega))
          (h666_023 (by omega)) (h666_123 (by omega))
        with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact hno2_1 ⟨by omega, a, by omega, b⟩
      · exact hno2_2 ⟨by omega, a, by omega, b⟩
      · exact hno2_3 ⟨by omega, a, by omega, b⟩
      · exact hno2_4 ⟨by omega, a, by omega, b⟩
      · exact hno2_5 ⟨by omega, a, by omega, b⟩
      · exact hno2_6 ⟨by omega, a, by omega, b⟩
    · have hcase : d01 = 1 ∨ d02 = 1 ∨ d03 = 1 ∨ d12 = 1 ∨ d13 = 1 ∨ d23 = 1 := by omega
      rcases hcase with h | h | h | h | h | h
      · have := h665_012 (by omega); have := h665_013 (by omega)
        exact hno2_6 ⟨by omega, by omega, by omega, by omega⟩
      · have := h665_012 (by omega); have := h665_023 (by omega)
        exact hno2_5 ⟨by omega, by omega, by omega, by omega⟩
      · have := h665_013 (by omega); have := h665_023 (by omega)
        exact hno2_3 ⟨by omega, by omega, by omega, by omega⟩
      · have := h665_012 (by omega); have := h665_123 (by omega)
        exact hno2_4 ⟨by omega, by omega, by omega, by omega⟩
      · have := h665_013 (by omega); have := h665_123 (by omega)
        exact hno2_2 ⟨by omega, by omega, by omega, by omega⟩
      · have := h665_023 (by omega); have := h665_123 (by omega)
        exact hno2_1 ⟨by omega, by omega, by omega, by omega⟩
    · by_cases h2e : d01 = 2 ∨ d02 = 2 ∨ d03 = 2 ∨ d12 = 2 ∨ d13 = 2 ∨ d23 = 2
      · rcases h2e with h | h | h | h | h | h
        · have := h666_023 (by omega); have := h666_123 (by omega)
          exact hno2_6 ⟨by omega, by omega, by omega, by omega⟩
        · have := h666_013 (by omega); have := h666_123 (by omega)
          exact hno2_5 ⟨by omega, by omega, by omega, by omega⟩
        · have := h666_012 (by omega); have := h666_123 (by omega)
          exact hno2_3 ⟨by omega, by omega, by omega, by omega⟩
        · have := h666_013 (by omega); have := h666_023 (by omega)
          exact hno2_4 ⟨by omega, by omega, by omega, by omega⟩
        · have := h666_012 (by omega); have := h666_023 (by omega)
          exact hno2_2 ⟨by omega, by omega, by omega, by omega⟩
        · have := h666_012 (by omega); have := h666_013 (by omega)
          exact hno2_1 ⟨by omega, by omega, by omega, by omega⟩
      · exact case_D_two_all_le1 d01 d02 d03 d12 d13 d23 t012 t013 t023 t123
          hD2 (by omega) (by omega) h665_012 h665_013 h665_023 h665_123
  have ht0 : t012 = 0 := by omega
  have ht1 : t013 = 0 := by omega
  have ht2 : t023 = 0 := by omega
  have ht3 : t123 = 0 := by omega
  have hok : ∀ s t, (s = 1 → 1 ≤ t) → t = 0 → s = 0 ∨ 2 ≤ s := fun s t hi ht => by
    have : s ≠ 1 := fun h => by have := hi h; omega
    omega
  have hres := case_D_three_no_zero_pairs
    (d01 + d02 + d12) (d01 + d03 + d13) (d02 + d03 + d23) (d12 + d13 + d23) (by omega)
    (hok _ _ h665_012 ht0) (hok _ _ h665_013 ht1) (hok _ _ h665_023 ht2) (hok _ _ h665_123 ht3)
    (fun ⟨a, b⟩ => hno2_1 ⟨a, ht0, b, ht1⟩) (fun ⟨a, b⟩ => hno2_2 ⟨a, ht0, b, ht2⟩)
    (fun ⟨a, b⟩ => hno2_3 ⟨a, ht0, b, ht3⟩) (fun ⟨a, b⟩ => hno2_4 ⟨a, ht1, b, ht2⟩)
    (fun ⟨a, b⟩ => hno2_5 ⟨a, ht1, b, ht3⟩) (fun ⟨a, b⟩ => hno2_6 ⟨a, ht2, b, ht3⟩)
  have hle1 : d01 ≤ 1 ∧ d02 ≤ 1 ∧ d03 ≤ 1 ∧ d12 ≤ 1 ∧ d13 ≤ 1 ∧ d23 ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra h; exact hno2_6 ⟨by omega, ht2, by omega, ht3⟩
    · by_contra h; exact hno2_5 ⟨by omega, ht1, by omega, ht3⟩
    · by_contra h; exact hno2_3 ⟨by omega, ht0, by omega, ht3⟩
    · by_contra h; exact hno2_4 ⟨by omega, ht1, by omega, ht2⟩
    · by_contra h; exact hno2_2 ⟨by omega, ht0, by omega, ht2⟩
    · by_contra h; exact hno2_1 ⟨by omega, ht0, by omega, ht1⟩
  refine ⟨ht0, ht1, ht2, ht3, ?_⟩
  rcases hres with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### 3. Septic common-root arithmetic -/

theorem septic_common_root_caps :
    6 + 30 = 36 ∧ 3 + 33 = 36 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Mu128FiveSitePencils
