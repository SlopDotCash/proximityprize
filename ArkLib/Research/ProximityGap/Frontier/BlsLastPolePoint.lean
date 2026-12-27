/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Counting the last pole point at BLS12-381 (`bls-opposite-separation.md`)

Standalone Mathlib-only formalization of the final section ("Counting the last pole point as
well") of `docs/research/proximity-gap/bls-opposite-separation.md` (lines `166–238`),
completing the standalone algebraic/arithmetic theorems across the entire note alongside
`OppositeRatioUnits.lean` (PR AE, `#5254`), `BlsLatticeGramCert.lean` (PR AG, `#5256`), and
`BlsLatticeCRTAndCotangent.lean` (PR AH):

1. **`exists_disjoint_same_sum_pairs`:** among any `24` distinct elements of `Icc 1 127`,
   `C(24, 2) = 276 > 251 = |Icc 3 253|`, so there exist two distinct (automatically disjoint)
   `2`-subsets `{a, b}`, `{c, d}` with `a + b = c + d`.
2. **`cayley_pair_sum_eq` & `cayley_pair_sum_ne`:** over any field `F` with `(2 : F) ≠ 0` and a
   primitive 256th root `z : F`, for `c x = (1 + z ^ x) / (1 - z ^ x)` and distinct `2`-subsets
   `{a, b}`, `{c, d} ⊆ Icc 1 127` with `a + b = c + d`, we have
   `c a + c b = 2 * (1 - z ^ (a + b)) / ((1 - z ^ a) * (1 - z ^ b))` and
   `c a + c b ≠ c c + c d`.
3. **`pole_weight_combine`:** exact algebraic combination identity
   `(116 / 132) * (w / 512 + e) + (16 / 132) * ((15 / 16) * (w / 512) + 2 * e) =
   (131 / 132) * (w / 512) + (148 / 132) * e` (and the `s < 24` subtraction bound).
4. **`bls_last_pole_population_lt_budget`:** exact kernel arithmetic check of the final
   inequality in `bls-opposite-separation.md` (`lines 222–233`):
   `⌊(2 * N - (2 * K - h / 132) * w₀) / 512 + ⌊h / 131⌋ * (148 / 132) * A₀ * 2 ^ 64⌋ =
   154072339674379534521452940825949459208 < ⌊P_BLS / 2 ^ 128⌋`.

Note: Standalone theorems closing the remaining analytic/arithmetic steps of
`bls-opposite-separation.md`. The Fourier estimate `2^s / 512 ± 2^64`, the palette/tail
enumeration giving `K, N, w₀, A₀`, and connecting to `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.BlsLastPolePoint

open Finset
open scoped BigOperators

section PairSumPigeonhole

/-- Any `24` distinct integers in `Icc 1 127` contain two disjoint unordered pairs `{a, b}` and
`{c, d}` with `a + b = c + d` (`bls-opposite-separation.md:191–194`). -/
theorem exists_disjoint_same_sum_pairs {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 127) (hcard : S.card = 24) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ a + b = c + d := by
  let pairs := S.powersetCard 2
  let f : Finset ℕ → ℕ := fun P => ∑ x ∈ P, x
  have hp_card : pairs.card = 276 := by
    rw [Finset.card_powersetCard, hcard]; decide
  have hmaps : ∀ P ∈ pairs, f P ∈ Finset.Icc 3 253 := by
    intro P hP
    obtain ⟨hPS, hPc⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPc
    have hx := Finset.mem_Icc.mp (hsub (hPS (by simp : x ∈ ({x, y} : Finset ℕ))))
    have hy := Finset.mem_Icc.mp (hsub (hPS (by simp : y ∈ ({x, y} : Finset ℕ))))
    have hsum : f {x, y} = x + y := by
      dsimp only [f]; rw [Finset.sum_pair hxy]
    rw [hsum, Finset.mem_Icc]
    omega
  have hlt : (Finset.Icc 3 253).card < pairs.card := by
    rw [hp_card, Nat.card_Icc]; decide
  obtain ⟨P, hP, Q, hQ, hPQ, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  obtain ⟨hPS, hPc⟩ := Finset.mem_powersetCard.mp hP
  obtain ⟨hQS, hQc⟩ := Finset.mem_powersetCard.mp hQ
  obtain ⟨x₁, x₂, hxne, rfl⟩ := Finset.card_eq_two.mp hPc
  obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp hQc
  have hsumP : f {x₁, x₂} = x₁ + x₂ := by dsimp only [f]; rw [Finset.sum_pair hxne]
  have hsumQ : f {y₁, y₂} = y₁ + y₂ := by dsimp only [f]; rw [Finset.sum_pair hyne]
  have heq : x₁ + x₂ = y₁ + y₂ := by rw [← hsumP, ← hsumQ, hf]
  -- Order both pairs: a < b and c < d.
  set a := min x₁ x₂
  set b := max x₁ x₂
  set c := min y₁ y₂
  set d := max y₁ y₂
  have hab : a < b := by dsimp [a, b]; omega
  have hcd : c < d := by dsimp [c, d]; omega
  have hab_sum : a + b = x₁ + x₂ := min_add_max x₁ x₂
  have hcd_sum : c + d = y₁ + y₂ := min_add_max y₁ y₂
  have hsum : a + b = c + d := by omega
  have haS : a ∈ S := by
    dsimp [a]; rcases min_choice x₁ x₂ with h | h <;> rw [h]
    · exact hPS (by simp : x₁ ∈ ({x₁, x₂} : Finset ℕ))
    · exact hPS (by simp : x₂ ∈ ({x₁, x₂} : Finset ℕ))
  have hbS : b ∈ S := by
    dsimp [b]; rcases max_choice x₁ x₂ with h | h <;> rw [h]
    · exact hPS (by simp : x₁ ∈ ({x₁, x₂} : Finset ℕ))
    · exact hPS (by simp : x₂ ∈ ({x₁, x₂} : Finset ℕ))
  have hcS : c ∈ S := by
    dsimp [c]; rcases min_choice y₁ y₂ with h | h <;> rw [h]
    · exact hQS (by simp : y₁ ∈ ({y₁, y₂} : Finset ℕ))
    · exact hQS (by simp : y₂ ∈ ({y₁, y₂} : Finset ℕ))
  have hdS : d ∈ S := by
    dsimp [d]; rcases max_choice y₁ y₂ with h | h <;> rw [h]
    · exact hQS (by simp : y₁ ∈ ({y₁, y₂} : Finset ℕ))
    · exact hQS (by simp : y₂ ∈ ({y₁, y₂} : Finset ℕ))
  have hne_pair : ¬ (a = c ∧ b = d) := by
    rintro ⟨hac, hbd⟩
    apply hPQ
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hp1 : w = x₁ ∨ w = x₂ ↔ w = a ∨ w = b := by
      rcases le_total x₁ x₂ with h | h
      · simp [a, b, min_eq_left h, max_eq_right h]
      · simp [a, b, min_eq_right h, max_eq_left h, or_comm]
    have hp2 : w = y₁ ∨ w = y₂ ↔ w = c ∨ w = d := by
      rcases le_total y₁ y₂ with h | h
      · simp [c, d, min_eq_left h, max_eq_right h]
      · simp [c, d, min_eq_right h, max_eq_left h, or_comm]
    rw [hp1, hp2, hac, hbd]
  refine ⟨a, haS, b, hbS, c, hcS, d, hdS, hab, hcd, ?_, ?_, ?_, ?_, hsum⟩ <;> omega

end PairSumPigeonhole

section CayleyPairSum

variable {F : Type*} [Field F]

/-- Cayley weight `c_z(x) = (1 + z ^ x) / (1 - z ^ x)` (`bls-opposite-separation.md:195–198`). -/
def cayleyWt (z : F) (x : ℕ) : F :=
  (1 + z ^ x) / (1 - z ^ x)

/-- Exact identity for the sum of two Cayley weights:
`c a + c b = 2 * (1 - z ^ (a + b)) / ((1 - z ^ a) * (1 - z ^ b))`. -/
theorem cayley_pair_sum_eq (z : F) {a b : ℕ}
    (ha : z ^ a ≠ 1) (hb : z ^ b ≠ 1) :
    cayleyWt z a + cayleyWt z b =
      2 * (1 - z ^ (a + b)) / ((1 - z ^ a) * (1 - z ^ b)) := by
  unfold cayleyWt
  have h1 : 1 - z ^ a ≠ 0 := sub_ne_zero.mpr ha.symm
  have h2 : 1 - z ^ b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [pow_add]
  field_simp [h1, h2]; ring

/-- Distinct ordered pairs `{a, b}` and `{c, d}` in `Icc 1 127` with `a + b = c + d` give
distinct Cayley weight sums `c a + c b ≠ c c + c d` (`bls-opposite-separation.md:195–201`). -/
theorem cayley_pair_sum_ne {z : F} (hz : IsPrimitiveRoot z 256) (h2 : (2 : F) ≠ 0)
    {a b c d : ℕ}
    (ha : a ∈ Finset.Icc 1 127) (hb : b ∈ Finset.Icc 1 127)
    (hc : c ∈ Finset.Icc 1 127) (hd : d ∈ Finset.Icc 1 127)
    (hab : a < b) (hcd : c < d) (hac : a ≠ c) (hsum : a + b = c + d) :
    cayleyWt z a + cayleyWt z b ≠ cayleyWt z c + cayleyWt z d := by
  have ha1 := Finset.mem_Icc.mp ha
  have hb1 := Finset.mem_Icc.mp hb
  have hc1 := Finset.mem_Icc.mp hc
  have hd1 := Finset.mem_Icc.mp hd
  have hne1 : ∀ x : ℕ, 1 ≤ x → x < 256 → z ^ x ≠ 1 := fun x hx1 hx2 =>
    hz.pow_ne_one_of_pos_of_lt (by omega) hx2
  rw [cayley_pair_sum_eq z (hne1 a ha1.1 (by omega)) (hne1 b hb1.1 (by omega)),
    cayley_pair_sum_eq z (hne1 c hc1.1 (by omega)) (hne1 d hd1.1 (by omega)),
    hsum]
  have hda : 1 - z ^ a ≠ 0 := sub_ne_zero.mpr (hne1 a ha1.1 (by omega)).symm
  have hdb : 1 - z ^ b ≠ 0 := sub_ne_zero.mpr (hne1 b hb1.1 (by omega)).symm
  have hdc : 1 - z ^ c ≠ 0 := sub_ne_zero.mpr (hne1 c hc1.1 (by omega)).symm
  have hdd : 1 - z ^ d ≠ 0 := sub_ne_zero.mpr (hne1 d hd1.1 (by omega)).symm
  have hnum_ne : 2 * (1 - z ^ (c + d)) ≠ 0 :=
    mul_ne_zero h2 (sub_ne_zero.mpr (hne1 (c + d) (by omega) (by omega)).symm)
  intro heq
  rw [div_eq_div_iff (mul_ne_zero hda hdb) (mul_ne_zero hdc hdd)] at heq
  have hden_eq : (1 - z ^ a) * (1 - z ^ b) = (1 - z ^ c) * (1 - z ^ d) :=
    mul_left_cancel₀ hnum_ne heq.symm
  have hprod_eq : z ^ a * z ^ b = z ^ c * z ^ d := by
    rw [← pow_add, ← pow_add, hsum]
  have hsum_eq : z ^ a + z ^ b = z ^ c + z ^ d := by
    linear_combination hprod_eq - hden_eq
  have hfac : (z ^ a - z ^ c) * (z ^ a - z ^ d) = 0 := by
    linear_combination z ^ a * hsum_eq - hprod_eq
  rcases mul_eq_zero.mp hfac with h | h
  · have : a = c := hz.pow_inj (by omega) (by omega) (sub_eq_zero.mp h)
    exact hac this
  · have : a = d := hz.pow_inj (by omega) (by omega) (sub_eq_zero.mp h)
    omega

end CayleyPairSum

section ExactPopulationBound

/-- Exact weight-combination identity for a label with `131` opposite sites
(`bls-opposite-separation.md:208–215`). -/
theorem pole_weight_combine (w e : ℚ) :
    (116 / 132 : ℚ) * (w / 512 + e) + (16 / 132 : ℚ) * ((15 / 16 : ℚ) * (w / 512) + 2 * e) =
      (131 / 132 : ℚ) * (w / 512) + (148 / 132 : ℚ) * e := by
  ring

/-- Subtraction step for `s ≥ 24` (`bls-opposite-separation.md:203–206`):
`(w / 512 + e) - (w / (16 * 512) - e) = (15 / 16) * (w / 512) + 2 * e`. -/
theorem pole_subtraction_bound {pop w e bad : ℚ}
    (hbad : w / (16 * 512) - e ≤ bad) (hsub : pop ≤ (w / 512 + e) - bad) :
    pop ≤ (15 / 16 : ℚ) * (w / 512) + 2 * e := by
  linarith

/-- Exact BLS12-381 last-pole population inequality (`bls-opposite-separation.md:222–233`):
`⌊(2 * N - (2 * K - h / 132) * w₀) / 512 + ⌊h / 131⌋ * (148 / 132) * A₀ * 2 ^ 64⌋ =
154072339674379534521452940825949459208 < ⌊P_BLS / 2 ^ 128⌋`. -/
theorem bls_last_pole_population_lt_budget :
    let h : ℕ := 2 ^ 22
    let K : ℕ := 15981
    let N : ℕ := 39450243506692381201180188937362166646904
    let w0 : ℕ := 372530555104058235897641154300542976
    let A0 : ℕ := 159868837758
    let P_BLS : ℕ :=
      52435875175126190479447740508185965837690552500527637822603658699938581184513
    let total : ℚ :=
      ((2 * (N : ℚ) - (2 * (K : ℚ) - (h : ℚ) / 132) * (w0 : ℚ)) / 512) +
      ((h / 131 : ℕ) : ℚ) * (148 / 132 : ℚ) * (A0 : ℚ) * (2 ^ 64 : ℚ)
    let claimed : ℕ := 154072339674379534521452940825949459208
    (claimed : ℚ) ≤ total ∧
    total < (claimed + 1 : ℚ) ∧
    claimed < P_BLS / 2 ^ 128 := by
  dsimp only
  norm_num

end ExactPopulationBound

end ProximityGap.BlsLastPolePoint
