/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.FullPrizeContract
import ArkLib.Data.CodingTheory.ProximityGap.MCAThresholdLedger

/-! # The three formulations of the sponsor's threshold agree

The sponsor asks for "the largest `δ*`" with error at most `ε*`. Three formal readings are in
the tree: the first failing error count (`FullPrizeReview.correctBoundary`), the supremum of the
safe radii (`MCAThresholdLedger.mcaDeltaStar`), and an attained maximum. This file proves, for an
arbitrary safety predicate with first failing count `e`:

* the supremum of the safe radii in `[0,1]` is `e / n` (`sSup_safe_eq`);
* the supremum is not a safe radius (`not_safe_boundary`), and if `0 < e` no safe radius is
  largest (`no_largest_safe`), so the attained-maximum reading has no solution;
* if `0 < e` the largest safe grid point is `(e - 1) / n` (`largest_safe_grid`).

`mcaDeltaStar_eq_of_correctBoundary` specialises the first item to the MCA error of a linear
code. `SponsorDetermination` is the statement a complete solution in the sponsor's stated range
has to prove for two explicit answer functions of `(|F|, n, k)`; `SponsorDetermination.mca_unique`
and `.list_unique` show that the answers are forced at every realised parameter triple.
Nothing here determines a threshold.
-/
set_option autoImplicit false

namespace ProximityPrize.ContractFormulations
open Code ProximityGap ProximityGap.GrandChallenges CoreDefinitions FullPrizeReview
open ProximityGap.MCAThresholdLedger
open scoped NNReal ENNReal

/-- The boundary radius is at most one. -/
theorem boundary_le_one {n : ℕ} (e : Fin (n + 1)) : (e.val : ℝ≥0) / n ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ e.isLt) (by positivity)

/-- The supremum of the safe radii in `[0,1]` is the first failing count divided by the length. -/
theorem sSup_safe_eq {n : ℕ} {e : Fin (n + 1)} {safe : ℝ≥0 → Prop}
    (h : correctBoundary n (some e) safe) :
    sSup {δ : ℝ≥0 | δ ≤ 1 ∧ safe δ} = (e.val : ℝ≥0) / n := by
  have hset : {δ : ℝ≥0 | δ ≤ 1 ∧ safe δ} = Set.Iio ((e.val : ℝ≥0) / n) := by
    ext δ
    constructor
    · rintro ⟨h1, hs⟩
      exact (h δ h1).mp hs
    · intro hlt
      have h1 : δ ≤ 1 := (le_of_lt hlt).trans (boundary_le_one e)
      exact ⟨h1, (h δ h1).mpr hlt⟩
  rw [hset]
  have hbdd : BddAbove (Set.Iio ((e.val : ℝ≥0) / n)) := ⟨_, fun _ hb => le_of_lt hb⟩
  apply le_antisymm
  · exact csSup_le' (fun b hb => le_of_lt hb)
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    exact lt_of_lt_of_le hcd (le_csSup hbdd hd)

/-- The boundary radius itself is not safe. -/
theorem not_safe_boundary {n : ℕ} {e : Fin (n + 1)} {safe : ℝ≥0 → Prop}
    (h : correctBoundary n (some e) safe) : ¬ safe ((e.val : ℝ≥0) / n) := fun hs =>
  lt_irrefl _ ((h _ (boundary_le_one e)).mp hs)

/-- With a positive first failing count, no safe radius in `[0,1]` is largest. -/
theorem no_largest_safe {n : ℕ} {e : Fin (n + 1)} {safe : ℝ≥0 → Prop}
    (h : correctBoundary n (some e) safe) :
    ¬ ∃ δ : ℝ≥0, δ ≤ 1 ∧ safe δ ∧ ∀ δ' : ℝ≥0, δ' ≤ 1 → safe δ' → δ' ≤ δ := by
  rintro ⟨δ, h1, hs, hmax⟩
  have hlt := (h δ h1).mp hs
  obtain ⟨d, hδd, hd⟩ := exists_between hlt
  have hd1 : d ≤ 1 := (le_of_lt hd).trans (boundary_le_one e)
  exact absurd (hmax d hd1 ((h d hd1).mpr hd)) (not_le.mpr hδd)

/-- With a positive first failing count `e`, the grid point `(e - 1) / n` is safe and every safe
grid point `j / n` has `j ≤ e - 1`. -/
theorem largest_safe_grid {n : ℕ} (hn : 0 < n) {e : Fin (n + 1)} {safe : ℝ≥0 → Prop}
    (h : correctBoundary n (some e) safe) (he : 0 < e.val) :
    safe (((e.val - 1 : ℕ) : ℝ≥0) / n) ∧
      ∀ j : ℕ, j ≤ n → safe ((j : ℝ≥0) / n) → j ≤ e.val - 1 := by
  have hpos : 0 < (n : ℝ≥0) := by exact_mod_cast hn
  constructor
  · have hlt : ((e.val - 1 : ℕ) : ℝ≥0) / n < (e.val : ℝ≥0) / n :=
      (div_lt_div_iff_of_pos_right hpos).mpr (by exact_mod_cast Nat.sub_one_lt he.ne')
    exact (h _ ((le_of_lt hlt).trans (boundary_le_one e))).mpr hlt
  · intro j hj hs
    have h1 : (j : ℝ≥0) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
    have hlt := (h _ h1).mp hs
    have : j < e.val := by exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp hlt
    omega

/-- When every radius is safe the supremum of the safe radii is one, and it is attained. -/
theorem sSup_safe_eq_one {n : ℕ} {safe : ℝ≥0 → Prop} (h : correctBoundary n none safe) :
    sSup {δ : ℝ≥0 | δ ≤ 1 ∧ safe δ} = 1 ∧ safe 1 := by
  have hset : {δ : ℝ≥0 | δ ≤ 1 ∧ safe δ} = Set.Iic 1 := by
    ext δ
    exact ⟨fun hδ => hδ.1, fun h1 => ⟨h1, (h δ h1).mpr trivial⟩⟩
  exact ⟨by rw [hset, csSup_Iic], (h 1 le_rfl).mpr trivial⟩

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Nonempty ι]
  [DecidableEq ι]

/-- The supremum threshold `mcaDeltaStar` of a linear code equals the first failing count of the
operational contract divided by the length. -/
theorem mcaDeltaStar_eq_of_correctBoundary [SampleableType F] (C : Submodule F (ι → F))
    (ε : ℝ≥0) {e : Fin (Fintype.card ι + 1)}
    (h : correctBoundary (Fintype.card ι) (some e) (fun δ =>
      mcaError (AffineLineGenerator F) C (δ : ℝ) ≤ (ε : ENNReal))) :
    mcaDeltaStar (F := F) (A := F) (C : Set (ι → F)) (ε : ℝ≥0∞) =
      (e.val : ℝ≥0) / Fintype.card ι := by
  unfold mcaDeltaStar mcaGoodRadii
  simp_rw [epsMCA_eq_mcaError]
  exact sSup_safe_eq h

/-- If radius zero is safe, the first failing count is positive. For a proper Reed–Solomon code
radius zero is safe exactly when `2 ^ 128 ≤ |F|`; this is the reading of the sponsor's clause
"assuming `|F|` is sufficiently large so that such a `δ*` exists" under which the challenge is
non-degenerate. -/
theorem first_failure_pos_of_safe_zero {n : ℕ} {e : Fin (n + 1)} {safe : ℝ≥0 → Prop}
    (h : correctBoundary n (some e) safe) (h0 : safe 0) : 0 < e.val := by
  have hlt := (h 0 zero_le_one).mp h0
  rcases Nat.eq_zero_or_pos e.val with h' | h'
  · simp [h'] at hlt
  · exact h'

/-- The statement that two explicit answer functions determine both thresholds on every smooth
Reed–Solomon code in the range the sponsor names: `2 ^ 128 ≤ |F| < 2 ^ 256`, dimension
`k ≤ 2 ^ 40`, one of the four rates, tolerance `2 ^ (-128)`, and every interleaving width
`m > 0`. The answers may depend only on the field size, the length, the dimension and, for
lists, the interleaving width. A complete solution in the sponsor's stated range consists of two
explicit functions together with a proof of this proposition. -/
def SponsorDetermination (mcaAns : (q n k : ℕ) → Boundary n)
    (listAns : (q n k m : ℕ) → Boundary n) : Prop :=
  ∀ (F ι : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (D : ι ↪ F) [ReedSolomon.Smooth D] (k : ℕ),
    2 ^ 128 ≤ Fintype.card F → Fintype.card F < 2 ^ 256 → k ≤ 2 ^ 40 →
    hasPrizeRate (Fintype.card ι) k →
    correctBoundary (Fintype.card ι) (mcaAns (Fintype.card F) (Fintype.card ι) k) (fun δ =>
      mcaError (AffineLineGenerator F) (ReedSolomon.code D k) (δ : ℝ) ≤
        ((prizeThreshold : ℝ≥0) : ENNReal)) ∧
    ∀ m : ℕ, 0 < m →
      correctBoundary (Fintype.card ι) (listAns (Fintype.card F) (Fintype.card ι) k m) (fun δ =>
        (Code.Lambda (interleavedCodeSet (κ := Fin m)
          (ReedSolomon.code D k : Set (ι → F))) (δ : ℝ) : ENNReal) ≤
          ((prizeThreshold : ℝ≥0) : ENNReal) * (Fintype.card F : ENNReal))

/-- Two solutions of the sponsor's contract give the same MCA answer at every realised triple
`(|F|, n, k)` in the range, so the contract has at most one solution there. -/
theorem SponsorDetermination.mca_unique {a a' : (q n k : ℕ) → Boundary n}
    {l l' : (q n k m : ℕ) → Boundary n} (h : SponsorDetermination a l)
    (h' : SponsorDetermination a' l')
    (F ι : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (D : ι ↪ F) [ReedSolomon.Smooth D] (k : ℕ)
    (hq : 2 ^ 128 ≤ Fintype.card F) (hq' : Fintype.card F < 2 ^ 256) (hk : k ≤ 2 ^ 40)
    (hr : hasPrizeRate (Fintype.card ι) k) :
    a (Fintype.card F) (Fintype.card ι) k = a' (Fintype.card F) (Fintype.card ι) k :=
  correctBoundary_unique Fintype.card_pos (h F ι D k hq hq' hk hr).1 (h' F ι D k hq hq' hk hr).1

/-- The same uniqueness for the list answer at every interleaving width. -/
theorem SponsorDetermination.list_unique {a a' : (q n k : ℕ) → Boundary n}
    {l l' : (q n k m : ℕ) → Boundary n} (h : SponsorDetermination a l)
    (h' : SponsorDetermination a' l')
    (F ι : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (D : ι ↪ F) [ReedSolomon.Smooth D] (k m : ℕ)
    (hq : 2 ^ 128 ≤ Fintype.card F) (hq' : Fintype.card F < 2 ^ 256) (hk : k ≤ 2 ^ 40)
    (hr : hasPrizeRate (Fintype.card ι) k) (hm : 0 < m) :
    l (Fintype.card F) (Fintype.card ι) k m = l' (Fintype.card F) (Fintype.card ι) k m :=
  correctBoundary_unique Fintype.card_pos ((h F ι D k hq hq' hk hr).2 m hm)
    ((h' F ι D k hq hq' hk hr).2 m hm)

#print axioms first_failure_pos_of_safe_zero
#print axioms SponsorDetermination.mca_unique
#print axioms SponsorDetermination.list_unique
#print axioms sSup_safe_eq
#print axioms no_largest_safe
#print axioms largest_safe_grid
#print axioms mcaDeltaStar_eq_of_correctBoundary
end ProximityPrize.ContractFormulations
