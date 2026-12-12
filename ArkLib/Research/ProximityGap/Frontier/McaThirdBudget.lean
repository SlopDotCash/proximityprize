/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic

/-! # Removing order-three factors by a height test

The degree of the regular graph is bounded by the height times a coefficient.
The competing quotient loss decreases with height. Thus one height per degree
pair suffices. The verifier in probe_mca_third_quotient.py supplies the rank
moments and the maximum of these tests. The geometry remains a written proof.
-/
set_option autoImplicit false

namespace ProximityGap.McaThirdBudget

/-- First allowed height that does not fit in the remaining regular budget. -/
def boundary (floor room factor d : ℕ) : ℕ :=
  let b := 24 * room / factor
  if b < floor then d else max d (b + 1)

/-- An over-budget product lies above the single height tested for its degree pair. -/
theorem boundary_le {floor room factor d h : ℕ} (hf : 0 < factor) (hd : d ≤ h)
    (hover : 24 * room < max h floor * factor) : boundary floor room factor d ≤ h := by
  have hn : ¬ max h floor ≤ 24 * room / factor := by
    intro he
    exact Nat.not_le_of_gt hover ((Nat.le_div_iff_mul_le hf).mp he)
  unfold boundary
  dsimp
  split
  · exact hd
  · omega

/-- Either the product fits the regular budget, or the quotient test succeeds. -/
theorem cut_or_count {floor room factor d h hmax surplus : ℕ} (loss : ℕ → ℕ)
    (hf : 0 < factor) (hd : d ≤ h) (ht : h ≤ hmax)
    (hmono : ∀ i j, i ≤ j → loss j ≤ loss i)
    (test : boundary floor room factor d ≤ hmax → loss (boundary floor room factor d) < surplus) :
    max h floor * factor ≤ 24 * room ∨ loss h < surplus := by
  by_cases he : max h floor * factor ≤ 24 * room
  · exact Or.inl he
  have hb := boundary_le hf hd (Nat.lt_of_not_ge he)
  exact Or.inr (Nat.lt_of_le_of_lt (hmono _ _ hb) (test (Nat.le_trans hb ht)))

/-- The mixed degree coefficient, before division by the covering degree 24. -/
def coefficient (k w : ℕ) : ℕ :=
  let t := k * (w - 2) + 4
  2 * t^4 + 8 * k * (2 * w + 1) * t^3 + 12 * k^2 * w * (w + 1) * t^2

/-- Cleared exceptional charge, both interpolation tests, and the worst supplied cell. -/
def check (den A floor endpoint h v q p lam m₀ m W V H C₀ J₀ R₀ C J R
    room maxLoss hw dw ww : ℕ) : Bool :=
  let n := 2^30
  let k := n / den
  let D := k - 1
  let b := 52435875175126190479447740508185965837690552500527637822603658699938581184513
  let lower := 3 * q^2 * (h * (2 * v - q) - v^2) + 7 * q^4 / 8
  let first := 3 * q * (h * (2 * v - q) - v^2) + q^3
  let constant := 2 * h * v - v^2
  let u := k * n
  let curve := 2 * u + A
  let surface := 3 * u^2 + A * curve
  let singular := 4 * u^3 + A * surface
  let exc := (5 * h + 4 * lam * p * k^3) * A^3 + (p + lower) * singular +
    first * A * surface + constant * A^2 * curve
  decide (24 ≤ k ∧ k < A ∧ A ≤ n ∧ n - A + 1 = endpoint ∧ endpoint ≤ floor * k ∧
    floor ≤ h ∧ q ≤ v ∧ v ≤ h ∧ 2 < q ∧ q % 6 = 0 ∧
    H ≤ lam * h ∧ V ≤ lam * v ∧ W ≤ lam * q ∧
    v * D < m₀ * A ∧ V * D < m * A ∧ m₀ ≤ m ∧ m * A < b ∧
    D * J₀ + n * R₀ < m₀ * A * C₀ ∧ D * J + n * R + maxLoss < m * A * C ∧
    216 * p + 330 * h * q^4 = 360 * (2 * h * v - v^2) * q^3 + 85 * q^5 ∧
    7 * q^4 % 8 = 0 ∧
    boundary floor room (dw * coefficient k ww) dw = hw ∧
    exc + room * A^3 ≤ (b / 2^128) * A^3)

/-- The eighth-rate budget fits, given the computed moments and maximum loss. -/
theorem eighth : check 8 325200000 6 748541825 2028 118 48 69303582720 15
    49 600 570 1453 30000 644861954 44394926592 4020660507
    182139646794008 154704833717529312 13073634346671976
    119029266033306761367089327785478412186 732360876762469862024457 191 8 5 = true := by
  decide +kernel

/-- The sixteenth-rate budget fits, given the computed moments and maximum loss. -/
theorem sixteenth : check 16 217000000 13 856741825 3794 173 60 386991000000 23
    54 1200 1308 3880 48000 3514135120 347921054790 16605504168
    9410706685639666 20824842288677659464 935615086017604582
    84985277296114960582354878982951066111 47172431896912092870751091 203 15 7 = true := by
  decide +kernel

#print axioms boundary_le
#print axioms cut_or_count
#print axioms eighth
#print axioms sixteenth

end ProximityGap.McaThirdBudget
