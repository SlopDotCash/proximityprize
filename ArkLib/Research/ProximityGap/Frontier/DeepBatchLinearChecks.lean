/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical thresholds for a single simultaneous linear check

These are integer comparisons for the one-fold estimate described in the
accompanying note. They do not formalize the sampling experiment.
-/

namespace ProximityGap.DeepBatch.LinearChecks

/-- Coarse lower bound on the projective cancellation ratio of Wang and Xiang,
Proposition B.3. Avoid evaluating a power with a production-size exponent. -/
theorem minimax_coarse {q k t : ℕ} (hq : 2 ≤ q) (ht : t < k) :
    q ^ k - 1 ≤ 2 * q ^ t * (q ^ (k - t) - 1) := by
  have hpow : 2 ≤ q ^ (k - t) := by
    apply hq.trans
    simpa using (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ k - t))
  have htwice : q ^ (k - t) ≤ 2 * (q ^ (k - t) - 1) := by omega
  calc
    _ ≤ q ^ k := Nat.sub_le _ _
    _ = q ^ t * q ^ (k - t) := by rw [← pow_add, Nat.add_sub_of_le ht.le]
    _ ≤ q ^ t * (2 * (q ^ (k - t) - 1)) := Nat.mul_le_mul_left _ htwice
    _ = _ := by ring

def q : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def R : ℕ := 2 ^ 128

/-- After subtracting the line term, the remaining numerator at target 1/R. -/
def slack (e : ℕ) : ℕ := (q - 1) ^ 2 - R * q * (e + 1)

/-- Cube comparison for (1 + (k-1)/2^b) / q^3. -/
def fits (k e L b : ℕ) : Prop :=
  (R * q * L) ^ 3 * (2 ^ b + k - 1) ≤ (slack e) ^ 3 * 2 ^ b

/-- The two-check obstruction uses only the list summand, so it also applies
without the projection factor. The last inequality lower-bounds the support
size of any uniform seed producing a small enough worst-case kernel probability. -/
def certificate (k e L b minBits : ℕ) : Prop :=
  0 < slack e ∧ 0 < b ∧ 2 ^ b ≤ q ∧
  fits k e L b ∧ ¬ fits k e L (b - 1) ∧
  2 * q ^ 2 < (R * L) ^ 3 ∧
  (slack e) ^ 3 * 2 ^ (minBits - 1) < ((k - 1) / 3) * (R * q ^ 2 * L) ^ 3

theorem half : certificate 536870912 347262783
    152897994896295316042862945298145660764 35 792 := by
  unfold certificate fits
  decide +kernel

theorem quarter : certificate 268435456 594075856
    153418452727377499823100066641222991503 35 791 := by
  unfold certificate fits
  decide +kernel

theorem eighth : certificate 134217728 756446318
    154005882061731594184717194011971870019 37 790 := by
  unfold certificate fits
  decide +kernel

theorem sixteenth : certificate 67108864 862745373
    153607481441334012659822955558440096177 33 789 := by
  unfold certificate fits
  decide +kernel

#print axioms minimax_coarse
#print axioms half
#print axioms quarter
#print axioms eighth
#print axioms sixteenth
end ProximityGap.DeepBatch.LinearChecks
