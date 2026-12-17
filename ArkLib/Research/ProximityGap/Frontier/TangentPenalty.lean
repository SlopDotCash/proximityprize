/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Signed width differences for tangential interpolation

Holding the cutoff constant through the first h reductions can make the
space of multiples *smaller* than the next source. The ordinary nonnegative
loss estimate then discards a useful saving. Add the unspent part of the
initial cutoff charge to the source dimension and telescope these adjusted
dimensions instead.

The statements assume dimension comparisons. They do not construct the
local quotients, or interpret tangent orders as intersection multiplicities.
See docs/research/proximity-gap/tangent-caps.md.
-/

namespace ProximityGap.TangentPenalty
open TelescopingQuotient

/-- The refund at a single monomial is exact when its width covers Δ. -/
theorem refund (width Δ : Nat) :
    width - Δ + min Δ width = width := by omega

/-- Replace the true degree by its upper bound only after subtracting the
refund on the guaranteed full-width part of the reduced support. -/
theorem early_payment {z Z Δ M B S : Nat} (θ : Nat)
    (small : z ≤ Z) (deg : Δ ≤ M) (recover : B + Δ * z ≤ S) :
    B + (Δ + θ) * Z ≤ S + θ * Z + M * (Z - z) := by
  have key := Nat.mul_le_mul_right (Z - z) deg
  have split : Δ * Z = Δ * z + Δ * (Z - z) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le small]
  rw [Nat.add_mul]
  omega

/-- Unspent adjustment at the beginning of a stage. -/
def balance (h Δ θ Z i : Nat) := (h - i) * ((Δ + θ) * Z)

/-- The cost of the transition numbered i + 1 enters the corresponding
term in the positive-index prefix sum. -/
def payment (h θ Z M : Nat) (z loss : Nat → Nat) (j : Nat) :=
  if j ≤ h then θ * Z + M * (Z - z j) else loss j

/-- The early steps recover Δ times at least z columns. After those steps
the tail uses its ordinary width losses. No estimate on the intermediate
local ranks R is required. -/
theorem tangent_cut (S B R z loss : Nat → Nat) (h last θ Δ M Z base allowance : Nat)
    (ends : h ≤ last) (empty : S last = 0) (deg : Δ ≤ M)
    (rank : R 0 ≤ allowance)
    (initial : base ≤ S 0 + h * ((Δ + θ) * Z))
    (early : ∀ i < h, z (i + 1) ≤ Z ∧ B (i + 1) + Δ * z (i + 1) ≤ S (i + 1))
    (late : ∀ i, h ≤ i → i < last → B (i + 1) ≤ S (i + 1) + loss (i + 1))
    (margin : allowance + total (payment h θ Z M z loss) last < base) :
    ∃ i < last, R i + B (i + 1) < S i + R (i + 1) := by
  apply Classical.byContradiction
  intro no
  have bad : ∀ i < last, S i + R (i + 1) ≤ R i + B (i + 1) := by
    intro i hi
    exact Nat.le_of_not_gt (fun g => no ⟨i, hi, g⟩)
  have step : ∀ i < last, B (i+1) + balance h Δ θ Z i ≤
      S (i+1) + balance h Δ θ Z (i+1) + payment h θ Z M z loss (i+1) := by
    intro i hi
    unfold balance payment
    by_cases e : i < h
    · have eq : h - i = (h - (i + 1)) + 1 := by omega
      rw [if_pos (by omega), eq, Nat.succ_mul]
      have pay := early_payment θ (early i e).1 deg (early i e).2
      omega
    · have pay := late i (by omega) hi
      rw [if_neg (by omega), Nat.sub_eq_zero_of_le (by omega : h ≤ i),
        Nat.sub_eq_zero_of_le (by omega : h ≤ i + 1), Nat.zero_mul]
      omega
  have cumulative : ∀ j ≤ last, S 0 + balance h Δ θ Z 0 + R j ≤
      R 0 + S j + balance h Δ θ Z j + total (payment h θ Z M z loss) j := by
    intro j
    induction j with
    | zero => intro _; simp only [total]; omega
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have cur := step j hj
      have cmp := bad j hj
      rw [total]
      omega
  have fin := cumulative last (Nat.le_refl _)
  simp only [balance, Nat.sub_zero, Nat.sub_eq_zero_of_le ends, Nat.zero_mul, empty] at fin
  omega

#print axioms refund
#print axioms early_payment
#print axioms tangent_cut

end ProximityGap.TangentPenalty
