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

/-- The eighth-rate arithmetic with the exact two-flag layer ranks. -/
theorem eighth_flags : check 8 324550000 6 749191825 2061 118 48 70471434240 15
    49 600 570 1450 30000 655720802 45147084702 4068342835
    181690896254216 154053247944230400 13010888107791742
    118285236930185853917777901238791369964 728559531826476097552452 190 8 5 = true := by
  decide +kernel

/-- The sixteenth-rate arithmetic with the exact two-flag layer ranks. -/
theorem sixteenth_flags : check 16 216150000 13 857591825 2756 179 66 378008126100 22
    56 1200 1308 3865 48000 3409938664 351530771526 16469907958
    9369229723339186 20664202031233146744 928012563350170325
    86523728977940028918633869048074725569 46510366337545866987727398 207 15 7 = true := by
  decide +kernel

/-- The lower bound on the product degree shortens each quotient strip. -/
theorem strip_cutoff {M D δ γ t i : ℕ} (hd : 4 * D ≤ δ)
    (h : D * t + (i + 1) * δ + i * γ < M) :
    D * t + (i + 1) * (4 * D) + i * γ < M :=
  Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _) _) h

/-- Check a rank surplus against a supplied bound on the quotient loss. -/
def fitsQuarter (m C J R loss : ℕ) : Prop :=
  (2^28 - 1) * J + 2^30 * R + loss < m * 487250000 * C

/-- Interpolation arithmetic for the four profiles, conditional on the rank
moments and the finite strip sums computed by the external verifier. -/
theorem quarter_profiles :
    fitsQuarter 53 322203056 18238266522 3189639579 0 ∧
    fitsQuarter 140 37841228058 5707795923820 953832033557 24189601307248843720 ∧
    fitsQuarter 1200 673316344002047 862539737785364920 146766374655220142
      4510203776895666985717615 ∧
    fitsQuarter 1200 24132951317376047 31289316684299384920 5094854427561604142
      239082312992539423690115595 := by
  unfold fitsQuarter
  decide +kernel

/-- Degree budget for two successive auxiliary sizes, using the original
singular-locus estimate and the smaller embedding after the first round. -/
theorem quarter_budget :
    let n := 2^30
    let k := 2^28
    let A := 487250000
    let h := 1853
    let v := 96
    let q := 42
    let p := 34035533280
    let r := 62375040
    let room := 112008278060755008763499638089067262911
    let b := 52435875175126190479447740508185965837690552500527637822603658699938581184513
    let u := k*n
    let lower := 3*q^2*(h*(2*v-q)-v^2) + 7*q^4/8
    let first := 3*q*(h*(2*v-q)-v^2) + q^3
    let curve := 2*u + A
    let surface := 3*u^2 + A*curve
    let sing := 4*u^3 + A*surface
    let exc := (5*h+4*(3*p+1000*r)*k^3)*A^3 +
      (p+lower)*sing + first*A*surface + (2*h*v-v^2)*A^2*curve
    n-A+1 = 586491825 ∧ n-A+1 ≤ 3*k ∧ 1200*A < b ∧
    (k-1)*v < 53*A ∧ (k-1)*254 < 140*A ∧ (k-1)*2178 < 1200*A ∧
    4600 ≤ 3*h ∧ 254 ≤ 3*v ∧ 111 ≤ 3*q ∧
    600000 ≤ 1000*600 ∧ 2178 ≤ 1000*24 ∧ 936 ≤ 1000*12 ∧
    216*p + 330*h*q^4 = 360*(2*h*v-v^2)*q^3 + 85*q^5 ∧
    216*r + 330*600*12^4 = 360*(2*600*24-24^2)*12^3 + 85*12^5 ∧
    exc + room*A^3 ≤ (b / 2^128)*A^3 := by
  decide +kernel

#print axioms eighth_flags
#print axioms sixteenth_flags
#print axioms strip_cutoff
#print axioms quarter_profiles
#print axioms quarter_budget
#print axioms boundary_le
#print axioms cut_or_count
#print axioms eighth
#print axioms sixteenth

end ProximityGap.McaThirdBudget
