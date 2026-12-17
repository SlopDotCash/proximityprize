/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PoleCollisionBudget
import Mathlib.Tactic.Linarith

/-! # Quarter-rate block palettes: distinct evaluation labels

The block census and the physical MCA construction are written inputs in
`docs/research/proximity-gap/quarter-block-anchor.md`. This module proves
the numerical comparison and the finite evaluation-label conclusion. It does
not assert that the external census, or the production MCA ceiling, is formalized.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterBlockAnchor
open Finset

/-- Lower bound on the covered masks before choosing their common product. -/
def covered : ℕ := 25436982238780918602563926571219840777384

/-- Guaranteed size of one of the 128 product classes. -/
def masks : ℕ := 198726423740475926582530676337655006074

/-- Strict field cutoff; nineteen surplus polynomials pay for collisions. -/
def cutoff : ℕ := (masks - 18) * 2 ^ 128

/-- Check the census's stated arithmetic, without asserting its enumerated counts. -/
theorem census_arithmetic :
    covered = 4 * 6360963584527842443141339068865989591020 -
      2 * 2344299355263186141938056329065632044 -
      4 * 545875154981199429388397896496580652 ∧
    (covered + 127) / 128 = masks ∧
    4 * (2 ^ 22 - 2 * 1572864) ≥ 2 ^ 22 - 1 ∧
    2 ^ 30 - (66 * 2 ^ 22 + (2 ^ 22 - 1) + 1) = 792723456 := by
  decide

/-- Pigeonholing the stated union bound has the claimed integer consequence. -/
theorem product_floor (largest : ℕ) (h : covered ≤ 128 * largest) :
    masks ≤ largest := by
  unfold covered at h
  unfold masks
  omega

/-- The new interval strictly extends the earlier split-branch interval,
but remains strictly below the top of the 256-bit range. -/
theorem interval_extension :
    67080335775319950793255579884657789532758641070433297760349027955616528728064
      < cutoff ∧ cutoff < 2 ^ 256 := by
  decide

/-- The exact raw-incidence maxima from the external census would not support
either the full-range one-site averaging certificate or a two-site BLS one.
This is an arithmetic limitation of that certificate, not a coding upper bound. -/
theorem averaging_limits :
    25443854338111369772565356275463958364080 < 128 * 2 ^ 128 ∧
    13734881339330796343642924857907404913392 <
      128 * (52435875175126190479447740508185965837690552500527637822603658699938581184513 /
        2 ^ 128) := by
  decide

/-- Enough members can be retained, and fewer than nineteen labels are lost
on average. The lower bound includes the whole BLS-to-256-bit interval. -/
theorem interval {q : ℕ} (lo : 2 ^ 254 ≤ q) (hi : q < cutoff) :
    let B := q / 2 ^ 128
    B + 19 ≤ masks ∧ 32 * masks * (B + 18) < 19 * (q - 256) := by
  dsimp [masks]
  unfold cutoff masks at hi
  constructor <;> omega

/-- The pair-collision budget for the actual retained subfamily. -/
theorem budget {q t : ℕ} (ht : t + 256 = q)
    (lo : 2 ^ 254 ≤ q) (hi : q < cutoff) :
    (q / 2 ^ 128 + 19).choose 2 * 64 < t * 19 := by
  let b := q / 2 ^ 128
  obtain ⟨hkeep, hroom⟩ := interval lo hi
  have hchoose : (b + 19).choose 2 * 64 ≤ (b + 19) * (b + 18) * 32 := by
    rw [Nat.choose_two_right, show b + 19 - 1 = b + 18 by omega]
    have h := Nat.div_mul_le_self ((b + 19) * (b + 18)) 2
    nlinarith
  have hmul := Nat.mul_le_mul_right (b + 18) hkeep
  change b + 19 ≤ masks at hkeep
  change 32 * masks * (b + 18) < 19 * (q - 256) at hroom
  have hsub : q - 256 = t := by omega
  rw [hsub] at hroom
  exact hchoose.trans_lt (by nlinarith)

/-- Given the counted polynomial family and the degree-64 pairwise root bound,
some off-grid evaluation has strictly more labels than the sponsor budget.
This invokes the existing finite collision consumer, without treating the
external mask count as a Lean theorem. -/
theorem many {A B I : Type*} [LinearOrder A] [DecidableEq B]
    (S : Finset A) (T : Finset I) (f : I → A → B) {q : ℕ}
    (hs : masks ≤ S.card) (ht : T.card + 256 = q)
    (lo : 2 ^ 254 ≤ q) (hi : q < cutoff)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card ≤ 64) :
    ∃ i ∈ T, q / 2 ^ 128 < (S.image (f i)).card := by
  obtain ⟨U, hsub, hcard⟩ := exists_subset_card_eq ((interval lo hi).1.trans hs)
  by_contra! bad
  have h := PoleCollisionBudget.count U T f
    (fun x hx y hy hne => hpair x (hsub hx) y (hsub hy) hne)
    (fun i hi => (card_le_card (image_mono (f i) hsub)).trans (bad i hi))
  rw [hcard, show q / 2 ^ 128 + 19 - q / 2 ^ 128 = 19 by omega] at h
  exact (budget ht lo hi).not_ge h

#print axioms census_arithmetic
#print axioms product_floor
#print axioms interval_extension
#print axioms averaging_limits
#print axioms interval
#print axioms budget
#print axioms many

end ProximityGap.QuarterBlockAnchor
