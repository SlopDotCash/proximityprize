/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointProductRank

/-! # Summing the joint-product ranks over a complete contact grade

The scalar-direction blocks collapse to one contact deficit per source jet.
The formula allows different derivative and joint caps in every total degree.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointGradeCount
open MvPolynomial Finset ThirdTaylorParent ThirdTaylorParentBand ThirdJointProductRank
noncomputable section

/-- Remaining local scalar coefficients for one jet monomial. -/
def deficit (m W K : ℕ) (e : Exp) : ℕ := m - e 0 -
  ThirdJointContactGain.gain (e 0) (e 1) (e 2)
    (W - (e 1 + 2 * e 2 + 3 * e 3)) (K - (e 2 + e 3))

/-- A complete homogeneous grade, allowing a joint high-jet cap. -/
def count (m t W K : ℕ) : ℕ := ∑ e ∈ band t 0 W K, deficit m W K e

/-- A nonrectangular profile is counted grade by grade. -/
def profile (m v : ℕ) (W K : ℕ → ℕ) : ℕ :=
  ∑ t ∈ range (v + 1), count m t (W t) (K t)

private theorem count_interval (m t W K : ℕ) {e : Exp}
    (he : e ∈ band t 0 W K) :
    ((range (W + m)).filter fun z => W-z ≤ e 1 + 2*e 2 + 3*e 3 ∧
      contact W K e < W+m-(z+t)).card = deficit m W K e := by
  have hh := (mem_band t 0 W K e).mp he
  have hs : ((range (W + m)).filter fun z => W-z ≤ e 1 + 2*e 2 + 3*e 3 ∧
      contact W K e < W+m-(z+t)) =
      Ico (W-(e 1+2*e 2+3*e 3)) (W+m-(t+contact W K e)) := by
    ext z
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hs, Nat.card_Ico]
  dsimp [deficit, contact]
  omega

private theorem filtered_band (m t W K z : ℕ) :
    (band t (W-z) W K).filter (fun e => contact W K e < W+m-(z+t)) =
      (band t 0 W K).filter (fun e => W-z ≤ e 1+2*e 2+3*e 3 ∧
        contact W K e < W+m-(z+t)) := by
  ext e
  simp only [mem_filter, mem_band]
  omega

/-- Exact summation of all complementary-weight blocks, including empty boundaries. -/
theorem sum_blocks (m t W K : ℕ) :
    (∑ z ∈ range (W+m), ((band t (W-z) W K).filter
      fun e => contact W K e < W+m-(z+t)).card) = count m t W K := by
  classical
  simp_rw [filtered_band, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  simpa only [← sum_filter, ← card_eq_sum_ones] using count_interval m t W K he

/-- Actual Taylor ranks of all scalar-direction blocks obey the deficit sum. -/
theorem sum_rank_le {F : Type*} [Field F] (m t W K : ℕ) :
    (∑ z ∈ range (W+m), ThirdTaylorParentBand.rank (F := F)
      t (W-z) W K (W+m-(z+t))) ≤ count m t W K := by
  rw [← sum_blocks]
  exact sum_le_sum fun z _ => rank_bound (F := F) _ _ _ _ _

/-- Uniform grade-dependent aggregation; no regularity of the profile is needed
for this block inequality. Translation closure is a separate support condition. -/
theorem profile_rank_le {F : Type*} [Field F] (m v : ℕ) (W K : ℕ → ℕ) :
    (∑ t ∈ range (v+1), ∑ z ∈ range (W t+m),
      ThirdTaylorParentBand.rank (F := F) t (W t-z) (W t) (K t)
        (W t+m-(z+t))) ≤ profile m v W K :=
  sum_le_sum fun t _ => sum_rank_le m t (W t) (K t)

/-- Direct natural-number evaluator, avoiding finite-support exponent encodings. -/
def tripleCount (m t W K : ℕ) : ℕ :=
  ∑ q ∈ triples t 0 W K, (m - (t-q.1-q.2.1-q.2.2) -
    ThirdJointContactGain.gain (t-q.1-q.2.1-q.2.2) q.1 q.2.1
      (W-(q.1+2*q.2.1+3*q.2.2)) (K-(q.2.1+q.2.2)))

theorem count_eq_tripleCount (m t W K : ℕ) : count m t W K = tripleCount m t W K := by
  classical
  rw [count,band,sum_image]
  · simp [tripleCount,deficit,exponent]
  · intro a _ b _ he
    exact Prod.ext (congrArg (fun e : Exp => e 1) he)
      (Prod.ext (congrArg (fun e : Exp => e 2) he) (congrArg (fun e : Exp => e 3) he))

/-- A zero joint allowance still permits first-difference products, but not
all unrestricted triangular replacements. -/
theorem small_joint_boundary :
    profile 3 1 (fun _ => 3) (fun _ => 0) = 7 ∧
    profile 3 1 (fun _ => 3) (fun _ => 1) = 12 := by
  simp only [profile,count_eq_tripleCount]
  decide +kernel

#print axioms count_eq_tripleCount
#print axioms small_joint_boundary
#print axioms sum_blocks
#print axioms sum_rank_le
#print axioms profile_rank_le
end
end ProximityGap.ThirdJointGradeCount
