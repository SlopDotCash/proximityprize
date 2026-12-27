import Mathlib.Tactic

/-!
# GradedEleven

Standalone algebraic and arithmetic checks from `graded-eleven.md`.
Covers:
- Enlarged triangular contact rank `R'(a) = ∑_{λ ∈ S} (a - λ)` (truncated natural
  subtraction) and its finite rank increment `c(g) = R'(m) - R'(m - g)`.
- Monotonicity of `c(g)` and the concavity / tangent-slope bound
  `c(g + 1) - c(g) ≤ c(1) = R'(m) - R'(m - 1)`.
- Content-run compression inequality: if `H * Y ≥ M * z` and `c(g + 1) - c(g) ≤ z`,
  then stepping `g ↦ g + 1` and `h ↦ h + 1` does not increase `M * c(g) - H * Y * h`.
- Summary table totals for the run at `722,298,000` hits across degrees 22, 23, 24.

Note: This file does not formalize the JSON price domination checker, the
iterated variance proof, or the Newton state reconstruction.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.GradedEleven

/-- Enlarged triangular contact rank `R'(a) = ∑_{λ ∈ S} max(0, a - λ)`. -/
def triRank (S : Multiset ℕ) (a : ℕ) : ℕ :=
  (S.map (fun lam => a - lam)).sum

/-- Finite rank increment `c(g) = R'(m) - R'(m - g)`. -/
def rankInc (S : Multiset ℕ) (m g : ℕ) : ℕ :=
  triRank S m - triRank S (m - g)

/-- `triRank S` is monotone in `a`. -/
theorem triRank_mono (S : Multiset ℕ) {a b : ℕ} (h : a ≤ b) :
    triRank S a ≤ triRank S b := by
  induction S using Multiset.induction_on with
  | empty => simp [triRank]
  | cons lam s ih =>
    simp only [triRank, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    omega

/-- Single-step difference of `triRank S`: `(a + 1) - λ - (a - λ) = 1` iff `λ ≤ a`. -/
theorem triRank_succ_sub (S : Multiset ℕ) (a : ℕ) :
    triRank S (a + 1) - triRank S a = (S.filter (fun lam => lam ≤ a)).card := by
  induction S using Multiset.induction_on with
  | empty => simp [triRank]
  | cons lam s ih =>
    simp only [triRank, Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    by_cases h : lam ≤ a
    · have hle : triRank s a ≤ triRank s (a + 1) := triRank_mono s (Nat.le_succ a)
      simp only [triRank] at hle ih
      have hdiff : (a + 1 - lam) = (a - lam) + 1 := by omega
      rw [hdiff, Multiset.card_add, ite_eq_left h, Multiset.card_singleton]
      omega
    · have hsub1 : a + 1 - lam = 0 := by omega
      have hsub0 : a - lam = 0 := by omega
      rw [hsub1, hsub0, zero_add, zero_add, ite_eq_right h, zero_add]
      exact ih

/-- `rankInc S m` is monotone in `g`. -/
theorem rankInc_mono (S : Multiset ℕ) (m : ℕ) {g1 g2 : ℕ} (h : g1 ≤ g2) :
    rankInc S m g1 ≤ rankInc S m g2 := by
  simp only [rankInc]
  have hle : triRank S (m - g2) ≤ triRank S (m - g1) :=
    triRank_mono S (Nat.sub_le_sub_left h m)
  omega

/-- Concavity / tangent-slope bound: `c(g + 1) - c(g) ≤ c(1)` for `g + 1 ≤ m`. -/
theorem rankInc_step_le_slope (S : Multiset ℕ) (m g : ℕ) (hg : g + 1 ≤ m) :
    rankInc S m (g + 1) - rankInc S m g ≤ rankInc S m 1 := by
  have h1 : triRank S (m - (g + 1)) ≤ triRank S (m - g) :=
    triRank_mono S (Nat.sub_le_sub_left (Nat.le_succ g) m)
  have h2 : triRank S (m - g) ≤ triRank S m := triRank_mono S (Nat.sub_le m g)
  have h3 : triRank S (m - 1) ≤ triRank S m := triRank_mono S (Nat.sub_le m 1)
  have hstep : rankInc S m (g + 1) - rankInc S m g
      = triRank S (m - g) - triRank S (m - (g + 1)) := by
    simp only [rankInc]
    omega
  have hrhs : rankInc S m 1 = triRank S m - triRank S (m - 1) := rfl
  have hstep1 := triRank_succ_sub S (m - (g + 1))
  rw [show m - (g + 1) + 1 = m - g by omega] at hstep1
  have hstep2 := triRank_succ_sub S (m - 1)
  rw [show m - 1 + 1 = m by omega] at hstep2
  rw [hstep, hrhs, hstep1, hstep2]
  have hfilt : S.filter (fun lam => lam ≤ m - (g + 1)) ≤ S.filter (fun lam => lam ≤ m - 1) := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [Multiset.count_filter]
    split_ifs <;> omega
  exact Multiset.card_le_card hfilt

/-- Content-run compression inequality in integer form: when `H * Y ≥ M * z` and
    `c(g + 1) - c(g) ≤ z`, stepping both `g` and `h` by `1` cannot increase
    `M * c(g) - H * Y * h`. -/
theorem content_run_step {M z H Y cg cg1 h : ℤ}
    (hM : 0 ≤ M) (hslope : cg1 - cg ≤ z) (hHY : M * z ≤ H * Y) :
    M * cg1 - H * Y * (h + 1) ≤ M * cg - H * Y * h := by
  have h1 : M * (cg1 - cg) ≤ M * z := mul_le_mul_of_nonneg_left hslope hM
  linarith

/-- Table totals for the `722,298,000`-hit run across degrees 22, 23, and 24. -/
theorem graded_eleven_table_totals :
    1148 + 1442 + 1786 = 4376
      ∧ 1148 + 1440 + 1774 = 4362
      ∧ 269466 + 390975 + 559643 = 1220084
      ∧ 28 + 128 = 156
      ∧ 147994 + 964040 = 1112034 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.GradedEleven
