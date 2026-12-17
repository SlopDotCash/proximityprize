/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrizeEighth

/-!
# Exact optimum of three nested removal allowances

The running-maximum charge from `PrizeEighth` is attained under the degree
constraints alone. Apply the result separately to each additive degree.
This does not assert realizability of an extremizing degree allocation by
polynomial factors. The production MCA argument in `quarter-mca-reserved.md`
is written mathematics with exact arithmetic checks, not a theorem here.
-/

set_option autoImplicit false

namespace ProximityGap.McaThreeRoundOptimum

/-- Running-maximum price for three nested allowances and one reserved survivor. -/
def envelope (c₀ c₁ c₂ e₀ e₁ e₂ s : ℚ) : ℚ :=
  c₀ * (e₀ - s) + (max c₀ c₁ - c₀) * (e₁ - s) +
    (max (max c₀ c₁) c₂ - max c₀ c₁) * (e₂ - s)

/-- Four greedy allocations attain the envelope, depending on the price order.
No integrality or sign assumption on the prices is needed for attainability. -/
theorem envelope_attained (c₀ c₁ c₂ e₀ e₁ e₂ s : ℚ)
    (h₀ : e₁ ≤ e₀) (h₁ : e₂ ≤ e₁) (hs : s ≤ e₂) :
    ∃ r₀ r₁ r₂ : ℚ,
      0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧
      r₀ + r₁ + r₂ + s ≤ e₀ ∧ r₁ + r₂ + s ≤ e₁ ∧ r₂ + s ≤ e₂ ∧
      c₀ * r₀ + c₁ * r₁ + c₂ * r₂ = envelope c₀ c₁ c₂ e₀ e₁ e₂ s := by
  rcases le_total c₁ c₀ with hc | hc
  · rcases le_total c₂ c₀ with hd | hd
    · refine ⟨e₀ - s, 0, 0, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · simp [envelope, max_eq_left hc, max_eq_left hd]
    · refine ⟨e₀ - e₂, 0, e₂ - s, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · simp only [envelope, max_eq_left hc, max_eq_right hd]
        ring
  · rcases le_total c₂ c₁ with hd | hd
    · refine ⟨e₀ - e₁, e₁ - s, 0, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · simp only [envelope, max_eq_right hc, max_eq_left hd]
        ring
    · refine ⟨e₀ - e₁, e₁ - e₂, e₂ - s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · simp only [envelope, max_eq_right hc, max_eq_right hd]
        ring

/-- The envelope is exactly the universal upper bound for nonnegative removals
under these nested allowances. This is an optimum of the stated relaxation. -/
theorem universal_bound_iff (c₀ c₁ c₂ e₀ e₁ e₂ s bound : ℚ)
    (hc₀ : 0 ≤ c₀) (h₀ : e₁ ≤ e₀) (h₁ : e₂ ≤ e₁) (hs : s ≤ e₂) :
    (∀ r₀ r₁ r₂ : ℚ, 0 ≤ r₀ → 0 ≤ r₁ → 0 ≤ r₂ →
      r₀ + r₁ + r₂ + s ≤ e₀ → r₁ + r₂ + s ≤ e₁ → r₂ + s ≤ e₂ →
      c₀ * r₀ + c₁ * r₁ + c₂ * r₂ ≤ bound) ↔
      envelope c₀ c₁ c₂ e₀ e₁ e₂ s ≤ bound := by
  constructor
  · intro h
    obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, he₀, he₁, he₂, heq⟩ :=
      envelope_attained c₀ c₁ c₂ e₀ e₁ e₂ s h₀ h₁ hs
    rw [← heq]
    exact h r₀ r₁ r₂ hr₀ hr₁ hr₂ he₀ he₁ he₂
  · intro h r₀ r₁ r₂ _ hr₁ hr₂ he₀ he₁ he₂
    exact (PrizeEighth.three_round_partial_summation
      c₀ c₁ c₂ r₀ r₁ r₂ e₀ e₁ e₂ s hc₀ hr₁ hr₂ he₀ he₁ he₂).trans h

/-- Any strictly smaller proposed price fails on an explicit nonnegative
allocation. This says nothing about existence of a corresponding MCA witness. -/
theorem smaller_price_counterallocation (c₀ c₁ c₂ e₀ e₁ e₂ s bound : ℚ)
    (h₀ : e₁ ≤ e₀) (h₁ : e₂ ≤ e₁) (hs : s ≤ e₂)
    (hb : bound < envelope c₀ c₁ c₂ e₀ e₁ e₂ s) :
    ∃ r₀ r₁ r₂ : ℚ,
      0 ≤ r₀ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧
      r₀ + r₁ + r₂ + s ≤ e₀ ∧ r₁ + r₂ + s ≤ e₁ ∧ r₂ + s ≤ e₂ ∧
      bound < c₀ * r₀ + c₁ * r₁ + c₂ * r₂ := by
  obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, he₀, he₁, he₂, heq⟩ :=
    envelope_attained c₀ c₁ c₂ e₀ e₁ e₂ s h₀ h₁ hs
  exact ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, he₀, he₁, he₂, heq ▸ hb⟩

#print axioms envelope_attained
#print axioms universal_bound_iff
#print axioms smaller_price_counterallocation

end ProximityGap.McaThreeRoundOptimum
