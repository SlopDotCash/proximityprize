/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CoordinateChartAndHeightSum
import ArkLib.Research.ProximityGap.Frontier.LogarithmicComponentCap
import ArkLib.Research.ProximityGap.Frontier.VeroneseCheapRowPolarCap
import ArkLib.Research.ProximityGap.Frontier.TwoSurfaceFactorAccounting

/-! # Unconditional polar nonlinear component caps (Tier 2)

Wires Packet L1 (`CoordinateChartAndHeightSum`, `LogarithmicComponentCap`) directly into
Packet L2 (`GeometricIrreducibilitySmoothPoint`, `PlanePolarCap`, `VeroneseCheapRowPolarCap`)
to prove unconditional algebraic polar nonlinear component caps matching
`docs/research/proximity-gap/tangent-polar-windows.md` and `TangentPolarWindows.lean`:

1. `irreducible_mapBiv_fractionRing`: an irreducible surface `F : K[X][X][X]` of positive
   value degree remains irreducible as a plane curve `f : (FractionRing K[X])[X][X]`.
2. `coordinate_chart_polar_data`: Johnson-free chart, logarithmic denominator height,
   pointwise lost-agreement budget, tangent-line orthogonality, and smooth rational points
   for all retained sections `S_ret ⊆ S`.
3. `polar_component_cap_of_totalDegree_gt`: Veronese polar cap for any `(s, a)` with
   `s * (s - 1) < m₀` (works both inside and beyond the Johnson bound).
4. `conic_five_column_component_cap` and `beyond_johnson_polar_component_cap`: unconditional
   beyond-Johnson nonlinear component caps. The conic cap assumes `n + 6 * d < 5 * t` and total
   degree at most `2`; the general cap covers every `2 ≤ b` and assumes both
   `n + 6 * d < 5 * t` and `n + 8 * d < 6 * t` (neither implies the other in general; both hold
   for the numerals of `TangentPolarWindows.beyond_johnson` at `696,254,464` errors).
5. `polar_logarithmic_component_cap`: unconditional Tier-2 nonlinear component cap matching
   `TangentPolarWindows.price` across all total degrees `m` and polar parameters `(s, a)`.

## Scope

Every cap here bounds the number of scalars `z` whose witness `q z` lies on one *supplied*
irreducible nonlinear surface `F` over an infinite field `K` (characteristic zero or larger than
the stated bounds) and agrees with the received line `u₀ + z * u₁` on at least `t` sites.
"Unconditional" means that the tangent, height, loss and geometric-irreducibility inputs of
`VeroneseCheapRowPolarCap` are derived here instead of assumed.

These are not bounds on `epsMCA`, and no module consumes them yet.
`TwoSurfaceFactorAccounting.NonlinearComponentCap` and the assemblies built on it use the Tier-1
price `logDerivPrice`; the theorems below carry the extra hypotheses `a ≤ s`, the Veronese gap and
the characteristic range `m * (m - 1)`, so turning the `TangentPolarWindows` windows into
kernel-checked safe error counts still needs a polar assembly module.

The beyond-Johnson caps (`n + 6 * d < 5 * t`, `n + 8 * d < 6 * t`) concern witnesses on that
single component only. At such radii the full MCA event already admits affine-head attacks
(see `docs/research/proximity-gap/tangent-polar-windows.md`), so they give no MCA safety beyond
the Johnson radius. `polarComponentPrice_le_loose` compares `polarComponentPrice` with the looser
closed form used by `TangentPolarWindows.component`; the production numerals are checked in that
module, not here.
-/

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped BigOperators
open ArkLib.ProximityGap.NormalizedSectionSpecialization
open ArkLib.ProximityGap.RepeatedSectionSpecialization
open ArkLib.ProximityGap.Frontier.DiscriminantFactorSplit
open ArkLib.ProximityGap.Frontier.PlaneBranchRegularity
open ArkLib.ProximityGap.Frontier.SecondPrimeMobiusSections
open ArkLib.ProximityGap.Frontier.SecondPrimeMobiusIrreducible
open ArkLib.ProximityGap.Frontier.SecondPrimeCoordinateWeight
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.CoordinateChartAndHeightSum
open ArkLib.ProximityGap.Frontier.LogarithmicComponentCap
open ArkLib.ProximityGap.Frontier.GeometricIrreducibilitySmoothPoint
open ArkLib.ProximityGap.Frontier.PlaneCurveReflexivity
open ArkLib.ProximityGap.Frontier.PlanePolarCap
open ArkLib.ProximityGap.Frontier.VeroneseCheapRowPolarCap

namespace ArkLib.ProximityGap.Frontier.PolarNonlinearComponentCap

/-! ## Section 1: Polar price definitions -/

/-- Pure Veronese polar cap (no Johnson assumption needed; requires `s * (s - 1) < m₀` and
positive determinant gap `a * C(s+2, 2) * t > C(a+2, 3) * n + s(s+1)(s+2)/3 * d`). -/
def polarExtraPrice (s a n d t W m b : ℕ) : ℕ :=
  let A := (2 * b - 2) * W - b * (b - 1) * d
  let G := (2 * b - 2) * m - b * (b - 1)
  let C0 := 2 * A * G + 2 * W * m
  let loss := (G + m) * n
  let h := (s + 2).choose 2
  let gap := a * h * t - (a + 2).choose 3 * n - (s * (s + 1) * (s + 2) / 3) * d
  G + 2 * b * m + s * (m * (m - 1) - (m - b) * (m - b - 1)) +
    h * (a * loss + s * C0) / gap

/-- Combined ordinary-tangent and Veronese-polar component cap (matching
`TangentPolarWindows.component b m W t d s a true`, sharpened with
`m * (m - 1) - (m - b) * (m - b - 1) ≤ m * (m - 1)`). -/
def polarComponentPrice (s a n d t W m b : ℕ) : ℕ :=
  let A := (2 * b - 2) * W - b * (b - 1) * d
  let G := (2 * b - 2) * m - b * (b - 1)
  let C0 := 2 * A * G + 2 * W * m
  let loss := (G + m) * n
  let ordinary := (2 * t * loss + n * (2 * C0 + m * n)) / (t ^ 2 - n * d)
  let h := (s + 2).choose 2
  let gap := a * h * t - (a + 2).choose 3 * n - (s * (s + 1) * (s + 2) / 3) * d
  let extra := s * (m * (m - 1) - (m - b) * (m - b - 1)) + h * (a * loss + s * C0) / gap
  G + 2 * b * m + min ordinary extra

/-- Unconditional Tier-2 nonlinear component price matching `TangentPolarWindows.price` for
every irreducible surface with `TotalDegreeLe F m` (handling both `m₀ > s * (s - 1)` via
Veronese polar duality and `m₀ ≤ s * (s - 1)` via `logDerivPrice` at `z = s * (s - 1)`). -/
def polarLogDerivPrice (s a n d t W m b : ℕ) : ℕ :=
  let z := s * (s - 1)
  if s = 0 ∨ m ≤ z then
    logDerivPrice n d t W m b
  else
    max (polarComponentPrice s a n d t W m b)
      (if b ≤ z then logDerivPrice n d t W z b else 0)

/-- Beyond-Johnson conic 5-column price (`m = b = 2`, matching `TangentPolarWindows.beyond_johnson`
at `696,254,464` errors). -/
def conicFiveColumnPrice (n d t W : ℕ) : ℕ :=
  let A := 2 * W - 2 * d
  let G := 2
  G + 8 + 4 + 5 * ((G + 2) * n + 2 * (2 * A * G + 4 * W)) / (5 * t - n - 6 * d)

/-- `polarComponentPrice` is at most the looser `TangentPolarWindows.component` formula with
`s * m * (m - 1)`. -/
theorem polarComponentPrice_le_loose (s a n d t W m b : ℕ) :
    let A := (2 * b - 2) * W - b * (b - 1) * d
    let G := (2 * b - 2) * m - b * (b - 1)
    let C0 := 2 * A * G + 2 * W * m
    let loss := (G + m) * n
    let ordinary := (2 * t * loss + n * (2 * C0 + m * n)) / (t ^ 2 - n * d)
    let h := (s + 2).choose 2
    let gap := a * h * t - (a + 2).choose 3 * n - (s * (s + 1) * (s + 2) / 3) * d
    let extraLoose := s * m * (m - 1) + h * (a * loss + s * C0) / gap
    polarComponentPrice s a n d t W m b ≤ G + 2 * b * m + min ordinary extraLoose := by
  dsimp only [polarComponentPrice]
  apply Nat.add_le_add_left
  apply min_le_min le_rfl
  apply Nat.add_le_add_right
  calc s * (m * (m - 1) - (m - b) * (m - b - 1))
      ≤ s * (m * (m - 1)) := Nat.mul_le_mul_left s (Nat.sub_le _ _)
    _ = s * m * (m - 1) := (Nat.mul_assoc s m (m - 1)).symm

/-- Monotonicity of `m₀ * (m₀ - 1) - (m₀ - b) * (m₀ - b - 1)` for `b ≤ m₀ ≤ m`. -/
theorem polar_bezout_mono {b m₀ m : ℕ} (hbm₀ : b ≤ m₀) (hm₀m : m₀ ≤ m) :
    m₀ * (m₀ - 1) - (m₀ - b) * (m₀ - b - 1) ≤ m * (m - 1) - (m - b) * (m - b - 1) := by
  have hid : ∀ k : ℕ, b ≤ k → k * (k - 1) - (k - b) * (k - b - 1) = b * (2 * k - b - 1) := by
    intro k hbk
    rcases eq_or_lt_of_le hbk with rfl | hlt
    · have : 2 * b - b = b := by omega
      rw [this]; simp
    · zify [Nat.le_sub_of_add_le (by omega : 1 + b ≤ k),
        Nat.le_sub_of_add_le (by omega : b + 1 ≤ 2 * k),
        show 1 ≤ k by omega, show b ≤ k by omega,
        show 1 ≤ k - b by omega, show b ≤ 2 * k by omega,
        show 1 ≤ 2 * k - b by omega,
        show (k - b) * (k - b - 1) ≤ k * (k - 1) by
          exact Nat.mul_le_mul (Nat.sub_le k b) (Nat.sub_le_sub_right (Nat.sub_le k b) 1)]
      ring
  rw [hid m₀ hbm₀, hid m (hbm₀.trans hm₀m)]
  exact Nat.mul_le_mul_left b (by omega)

/-! ## Section 2: `mapBiv` irreducibility, total degree, and partial derivative bridges -/

section MapBivBridges

variable {K : Type} [Field K]

private lemma mapBiv_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) :
    Function.Injective (mapBiv φ) :=
  Polynomial.map_injective _ (Polynomial.map_injective _ hφ)

private lemma clear_denom_biv (A : (FractionRing K[X])[X][X]) :
    ∃ (d : nonZeroDivisors K[X]) (A₀ : K[X][X][X]),
      mapBiv (algebraMap K[X] (FractionRing K[X])) A₀ =
        C (C (algebraMap K[X] (FractionRing K[X]) d)) * A := by
  classical
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  let coeffs : Finset L := A.support.biUnion fun j => (A.coeff j).support.image (A.coeff j).coeff
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) coeffs
  let A₀ : K[X][X][X] := ∑ j ∈ A.support,
    if hj : j ∈ A.support then
      monomial j (∑ i ∈ (A.coeff j).support,
        if hi : i ∈ (A.coeff j).support then
          monomial i (Classical.choose (hd ((A.coeff j).coeff i)
            (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hi⟩)))
        else 0)
    else 0
  refine ⟨d, A₀, ?_⟩
  apply Polynomial.ext; intro j
  apply Polynomial.ext; intro i
  rw [coeff_coeff_mapBiv, coeff_C_mul, coeff_C_mul]
  by_cases hj : j ∈ A.support
  · have hAj : A₀.coeff j = ∑ k ∈ (A.coeff j).support,
        if hk : k ∈ (A.coeff j).support then
          monomial k (Classical.choose (hd ((A.coeff j).coeff k)
            (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hk⟩)))
        else 0 := by
      simp only [A₀, finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro j' hj' hne; simp only [hj', ↓reduceDIte, coeff_monomial_apply, hne, ↓reduceIte]
      · intro hnot; exact absurd hj hnot
    rw [hAj]
    by_cases hi : i ∈ (A.coeff j).support
    · have hspec := Classical.choose_spec (hd ((A.coeff j).coeff i)
        (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp only [hi, ↓reduceDIte, coeff_monomial_apply, ↓reduceIte]
        simpa only [Algebra.smul_def] using hspec
      · intro i' hi' hne; simp only [hi', ↓reduceDIte, coeff_monomial_apply, hne, ↓reduceIte]
      · intro hnot; exact absurd hi hnot
    · have h0 : (A.coeff j).coeff i = 0 := notMem_support_iff.mp hi
      rw [h0, mul_zero, finsetSum_coeff, Finset.sum_eq_zero, map_zero]
      intro i' hi'
      have hne : i' ≠ i := fun heq => hi (heq ▸ hi')
      simp only [hi', ↓reduceDIte, coeff_monomial_apply, hne, ↓reduceIte]
  · have h0 : A.coeff j = 0 := notMem_support_iff.mp hj
    rw [h0, coeff_zero, mul_zero]
    have hA₀j : A₀.coeff j = 0 := by
      simp only [A₀, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j' hj'
      have hne : j' ≠ j := fun heq => hj (heq ▸ hj')
      simp only [hj', ↓reduceDIte, coeff_monomial_apply, hne, ↓reduceIte]
    rw [hA₀j, coeff_zero, map_zero]

/-- An irreducible polynomial `F : K[X][X][X]` of positive outer degree remains irreducible
over `FractionRing K[X]` after mapping the innermost coordinate `K[X] → FractionRing K[X]`. -/
theorem irreducible_mapBiv_fractionRing (F : K[X][X][X])
    (hFirr : Irreducible F) (hpos : 0 < F.natDegree) :
    Irreducible (mapBiv (algebraMap K[X] (FractionRing K[X])) F) := by
  classical
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  have hmap_inj : Function.Injective (mapBiv ι) := mapBiv_injective ι hι
  have hdeg : (mapBiv ι F).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective _ hι) F
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu
    change (mapBiv ι F).natDegree = 0 at h0
    omega
  · obtain ⟨dA, A₀, hA₀⟩ := clear_denom_biv A
    obtain ⟨dB, B₀, hB₀⟩ := clear_denom_biv B
    change mapBiv ι F = A * B at hAB
    change mapBiv ι A₀ = C (C (ι dA.1)) * A at hA₀
    change mapBiv ι B₀ = C (C (ι dB.1)) * B at hB₀
    have hmul : C (C (dA.1 * dB.1)) * F = A₀ * B₀ := by
      apply hmap_inj
      rw [map_mul (mapBiv ι) (C (C (dA.1 * dB.1))) F, map_mul (mapBiv ι) A₀ B₀, hA₀, hB₀, hAB]
      have hCC : mapBiv ι (C (C (dA.1 * dB.1))) = C (C (ι dA.1)) * C (C (ι dB.1)) := by
        simp [mapBiv]
      rw [hCC]
      ring
    have hd_ne : dA.1 * dB.1 ≠ 0 :=
      mul_ne_zero (nonZeroDivisors.ne_zero dA.2) (nonZeroDivisors.ne_zero dB.2)
    have hstep : ∀ (n : ℕ) (c : K[X]) (P Q : K[X][X][X]),
        c ≠ 0 → (UniqueFactorizationMonoid.normalizedFactors c).card = n →
        C (C c) * F = P * Q →
        ∃ (c₁ c₂ : K[X]) (P₁ Q₁ : K[X][X][X]),
          c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ P = C (C c₁) * P₁ ∧ Q = C (C c₂) * Q₁ ∧
          (IsUnit P₁ ∨ IsUnit Q₁) := by
      intro n
      induction n with
      | zero =>
        intro c P Q hc0 hcard heq
        have hcu : IsUnit c := by
          by_contra hnu
          obtain ⟨p, hpirr, hpc⟩ := WfDvdMonoid.exists_irreducible_factor hnu hc0
          obtain ⟨q', hq'm, _⟩ :=
            UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hc0 hpirr hpc
          have hpos' : 0 < (UniqueFactorizationMonoid.normalizedFactors c).card :=
            Multiset.card_pos.mpr (fun hz => by simp [hz] at hq'm)
          omega
        obtain ⟨u, rfl⟩ := hcu
        have hFfac : F = (C (C (↑u⁻¹ : K[X])) * P) * Q := by
          calc F = C (C (↑u⁻¹ : K[X])) * (C (C (u : K[X])) * F) := by
                  rw [← mul_assoc, ← C_mul, ← C_mul, Units.inv_mul, C_1, C_1, one_mul]
            _ = C (C (↑u⁻¹ : K[X])) * (P * Q) := by rw [heq]
            _ = (C (C (↑u⁻¹ : K[X])) * P) * Q := (mul_assoc _ _ _).symm
        rcases hFirr.isUnit_or_isUnit hFfac with hPu | hQu
        · have hPunit : IsUnit P := by
            have hu' : IsUnit (C (C (u : K[X])) : K[X][X][X]) :=
              isUnit_C.mpr (isUnit_C.mpr u.isUnit)
            have hmul' := hu'.mul hPu
            rwa [← mul_assoc, ← C_mul, ← C_mul, Units.mul_inv, C_1, C_1, one_mul] at hmul'
          exact ⟨1, 1, P, Q, one_ne_zero, one_ne_zero, by simp, by simp, Or.inl hPunit⟩
        · exact ⟨1, 1, P, Q, one_ne_zero, one_ne_zero, by simp, by simp, Or.inr hQu⟩
      | succ n ih =>
        intro c P Q hc0 hcard heq
        have hne_empty : UniqueFactorizationMonoid.normalizedFactors c ≠ 0 := by
          intro hz; rw [hz, Multiset.card_zero] at hcard; omega
        obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hne_empty
        have hpirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_mem
        have hp_dvd : p ∣ c := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp_mem
        obtain ⟨c', rfl⟩ := hp_dvd
        have hc'0 : c' ≠ 0 := right_ne_zero_of_mul hc0
        have hp0 : p ≠ 0 := hpirr.ne_zero
        have hcard' : (UniqueFactorizationMonoid.normalizedFactors c').card = n := by
          have hmul_nf := UniqueFactorizationMonoid.normalizedFactors_mul hp0 hc'0
          have hcard_eq := congrArg Multiset.card hmul_nf
          rw [Multiset.card_add, UniqueFactorizationMonoid.normalizedFactors_irreducible hpirr,
            Multiset.card_singleton] at hcard_eq
          omega
        have hp_prime : Prime (C (C p) : K[X][X][X]) :=
          Polynomial.prime_C_iff.mpr (Polynomial.prime_C_iff.mpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr))
        have hdvd_PQ : C (C p) ∣ P * Q := ⟨C (C c') * F, by
          rw [← heq, C_mul, C_mul]; ring⟩
        have hCCp_ne : (C (C p) : K[X][X][X]) ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr hp0)
        rcases hp_prime.dvd_or_dvd hdvd_PQ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
        · have heq' : C (C c') * F = P' * Q := by
            apply mul_left_cancel₀ hCCp_ne
            calc C (C p) * (C (C c') * F) = C (C (p * c')) * F := by rw [← mul_assoc, ← C_mul, ← C_mul]
              _ = C (C p) * P' * Q := heq
              _ = C (C p) * (P' * Q) := mul_assoc _ _ _
          obtain ⟨c₁, c₂, P₁, Q₁, hc₁, hc₂, hP', hQ', hU⟩ := ih c' P' Q hc'0 hcard' heq'
          refine ⟨p * c₁, c₂, P₁, Q₁, mul_ne_zero hp0 hc₁, hc₂, ?_, hQ', hU⟩
          rw [hP', C_mul, C_mul, mul_assoc]
        · have heq' : C (C c') * F = P * Q' := by
            apply mul_left_cancel₀ hCCp_ne
            calc C (C p) * (C (C c') * F) = C (C (p * c')) * F := by rw [← mul_assoc, ← C_mul, ← C_mul]
              _ = P * (C (C p) * Q') := heq
              _ = C (C p) * (P * Q') := by ring
          obtain ⟨c₁, c₂, P₁, Q₁, hc₁, hc₂, hP', hQ', hU⟩ := ih c' P Q' hc'0 hcard' heq'
          refine ⟨c₁, p * c₂, P₁, Q₁, hc₁, mul_ne_zero hp0 hc₂, hP', ?_, hU⟩
          rw [hQ', C_mul, C_mul, mul_assoc]
    obtain ⟨c₁, c₂, P₁, Q₁, hc₁, hc₂, hA₀eq, hB₀eq, hU⟩ :=
      hstep (UniqueFactorizationMonoid.normalizedFactors (dA.1 * dB.1)).card
        (dA.1 * dB.1) A₀ B₀ hd_ne rfl hmul
    rcases hU with hP₁u | hQ₁u
    · left
      have hA_eq : A = C (C ((ι dA.1)⁻¹ * ι c₁)) * mapBiv ι P₁ := by
        have hdA0 : ι dA.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero dA.2)
        have h1 := congrArg (fun p : L[X][X] => C (C (ι dA.1)⁻¹) * p) hA₀
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdA0, C_1, one_mul] at h1
        rw [← h1, hA₀eq, map_mul]
        have hCC : mapBiv ι (C (C c₁)) = C (C (ι c₁)) := by simp [mapBiv]
        rw [hCC, ← mul_assoc, ← C_mul, ← C_mul]
      rw [hA_eq]
      have hcu : IsUnit ((ι dA.1)⁻¹ * ι c₁) :=
        isUnit_iff_ne_zero.mpr (mul_ne_zero
          (inv_ne_zero ((map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero dA.2)))
          ((map_ne_zero_iff ι hι).mpr hc₁))
      exact (isUnit_C.mpr (isUnit_C.mpr hcu)).mul (hP₁u.map (mapBiv ι))
    · right
      have hB_eq : B = C (C ((ι dB.1)⁻¹ * ι c₂)) * mapBiv ι Q₁ := by
        have hdB0 : ι dB.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero dB.2)
        have h1 := congrArg (fun p : L[X][X] => C (C (ι dB.1)⁻¹) * p) hB₀
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdB0, C_1, one_mul] at h1
        rw [← h1, hB₀eq, map_mul]
        have hCC : mapBiv ι (C (C c₂)) = C (C (ι c₂)) := by simp [mapBiv]
        rw [hCC, ← mul_assoc, ← C_mul, ← C_mul]
      rw [hB_eq]
      have hcu : IsUnit ((ι dB.1)⁻¹ * ι c₂) :=
        isUnit_iff_ne_zero.mpr (mul_ne_zero
          (inv_ne_zero ((map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero dB.2)))
          ((map_ne_zero_iff ι hι).mpr hc₂))
      exact (isUnit_C.mpr (isUnit_C.mpr hcu)).mul (hQ₁u.map (mapBiv ι))

private lemma coeff_coeffDeriv_scalar {R : Type*} [CommRing R] (P : R[X][X]) (j : ℕ) :
    (coefficientDerivative (scalarDerivative R) P).coeff j = (P.coeff j).derivative := rfl

private lemma eval_pderiv_zero_mv2EquivBiv {L : Type*} [Field L]
    (g : MvPolynomial (Fin 2) L) (z₀ y₀ : L) :
    MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 0 g) =
      ((coefficientDerivative (scalarDerivative L) (mv2EquivBiv g)).map (evalRingHom z₀)).eval y₀ := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h0 : coefficientDerivative (scalarDerivative L) (C (C c)) = 0 := by
      apply Polynomial.ext; intro j
      rw [coeff_coeffDeriv_scalar, coeff_C, coeff_zero]
      split_ifs <;> simp
    rw [MvPolynomial.pderiv_C, map_zero, mv2EquivBiv_C, h0, Polynomial.map_zero, eval_zero]
  | add p q hp hq =>
    have hadd : coefficientDerivative (scalarDerivative L) (mv2EquivBiv p + mv2EquivBiv q) =
        coefficientDerivative (scalarDerivative L) (mv2EquivBiv p) +
          coefficientDerivative (scalarDerivative L) (mv2EquivBiv q) := by
      apply Polynomial.ext; intro j
      simp only [coeff_coeffDeriv_scalar, coeff_add, derivative_add]
    rw [map_add, map_add, map_add, hadd, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have hmul : coefficientDerivative (scalarDerivative L) (mv2EquivBiv p * C Polynomial.X) =
          coefficientDerivative (scalarDerivative L) (mv2EquivBiv p) * C Polynomial.X +
            mv2EquivBiv p := by
        apply Polynomial.ext; intro j
        rw [coeff_coeffDeriv_scalar, coeff_add, coeff_mul_C, coeff_mul_C, coeff_coeffDeriv_scalar,
          derivative_mul, derivative_X, mul_one]
      rw [mv2EquivBiv_X0, hmul, Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul,
        eval_C, MvPolynomial.pderiv_X_self, map_one, mul_one]
      exact congrArg₂ (· + ·) (congrArg _ (by simp)) (by rw [eval_mv2EquivBiv_K])
    · have hmul : coefficientDerivative (scalarDerivative L) (mv2EquivBiv p * Polynomial.X) =
          coefficientDerivative (scalarDerivative L) (mv2EquivBiv p) * Polynomial.X := by
        apply Polynomial.ext; intro j
        cases j with
        | zero => simp [coeff_coeffDeriv_scalar]
        | succ k => simp [coeff_coeffDeriv_scalar]
      rw [mv2EquivBiv_X1, hmul, Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, mul_zero, add_zero]
      exact congrArg _ (by simp)

private lemma eval_pderiv_one_mv2EquivBiv {L : Type*} [Field L]
    (g : MvPolynomial (Fin 2) L) (z₀ y₀ : L) :
    MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 1 g) =
      ((mv2EquivBiv g).derivative.map (evalRingHom z₀)).eval y₀ := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero, mv2EquivBiv_C, derivative_C, Polynomial.map_zero, eval_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, derivative_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, derivative_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [mv2EquivBiv_X0, derivative_C, mul_zero, add_zero, Polynomial.map_mul, map_C, eval_mul,
        eval_C, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, mul_zero,
        add_zero]
      exact congrArg _ (by simp)
    · rw [mv2EquivBiv_X1, derivative_X, mul_one, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X, eval_add, eval_mul, eval_X, MvPolynomial.pderiv_X_self, map_one, mul_one]
      exact congrArg₂ (· + ·) (congrArg _ (by simp)) (by rw [eval_mv2EquivBiv_K])

private lemma mapBiv_eval_comm (F : K[X][X][X]) (z : K) (q : K[X]) :
    let ι := algebraMap K[X] (FractionRing K[X])
    ((mapBiv ι F).map (evalRingHom (ι (C z)))).eval (ι q) =
      ι ((F.map (evalRingHom (C z))).eval q) := by
  intro ι
  have hcomm : (evalRingHom (ι (C z))).comp (mapRingHom ι) = ι.comp (evalRingHom (C z)) := by
    ext <;> simp
  rw [show mapBiv ι F = F.map (mapRingHom ι) from rfl, Polynomial.map_map, hcomm,
    ← Polynomial.map_map, eval_map]
  simp

private lemma mapBiv_deriv_comm (F : K[X][X][X]) (z : K) (q : K[X]) :
    let ι := algebraMap K[X] (FractionRing K[X])
    ((mapBiv ι F).derivative.map (evalRingHom (ι (C z)))).eval (ι q) =
      ι ((F.derivative.map (evalRingHom (C z))).eval q) := by
  intro ι
  rw [show (mapBiv ι F).derivative = mapBiv ι F.derivative from derivative_map F (mapRingHom ι)]
  exact mapBiv_eval_comm F.derivative z q

private lemma mapBiv_coeffDeriv_comm (F : K[X][X][X]) (z : K) (q : K[X]) :
    let ι := algebraMap K[X] (FractionRing K[X])
    ((coefficientDerivative (scalarDerivative (FractionRing K[X])) (mapBiv ι F)).map
      (evalRingHom (ι (C z)))).eval (ι q) =
      ι (((coefficientDerivative (scalarDerivative K[X]) F).map (evalRingHom (C z))).eval q) := by
  intro ι
  have hcd : coefficientDerivative (scalarDerivative (FractionRing K[X])) (mapBiv ι F) =
      mapBiv ι (coefficientDerivative (scalarDerivative K[X]) F) := by
    apply Polynomial.ext; intro j
    have h1 : (coefficientDerivative (scalarDerivative (FractionRing K[X])) (mapBiv ι F)).coeff j =
        ((F.coeff j).map ι).derivative := by
      rw [coeff_coeffDeriv_scalar]
      exact congrArg Polynomial.derivative (coeff_map _ _)
    have h2 : (mapBiv ι (coefficientDerivative (scalarDerivative K[X]) F)).coeff j =
        (F.coeff j).derivative.map ι := by
      rw [show (mapBiv ι (coefficientDerivative (scalarDerivative K[X]) F)).coeff j =
          ((coefficientDerivative (scalarDerivative K[X]) F).coeff j).map ι from coeff_map _ _]
      rfl
    rw [h1, h2, derivative_map]
  exact (congrArg (fun P => (P.map (evalRingHom (ι (C z)))).eval (ι q)) hcd).trans
    (mapBiv_eval_comm (coefficientDerivative (scalarDerivative K[X]) F) z q)

end MapBivBridges

/-! ## Section 3: Johnson-free chart, height, pointwise loss, and smooth polar data -/

section PolarChartPackage

variable {K : Type} [Field K]

private lemma polar_pointwise_loss_package
    {I : Type} [Infinite K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (dom' : I ↪ K) (u₀' u₁' : I → K)
    {t m : ℕ} (F' : K[X][X][X])
    (hF'irr : Irreducible F') (hb' : 2 ≤ F'.natDegree)
    (hF'Tot : TotalDegreeLe F' m)
    (hF'Tot_c : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hchar_b : ∀ r : ℕ, 0 < r → r ≤ F'.natDegree → (r : K) ≠ 0)
    (S_ret : Finset K) (q' : K → K[X])
    (hF'0 : ∀ z ∈ S_ret, (F'.map (evalRingHom (C z))).eval (q' z) = 0)
    (hF'lead : ∀ z ∈ S_ret, F'.leadingCoeff.eval (C z) ≠ 0)
    (hF'discr_S : ∀ z ∈ S_ret, F'.discr.eval (C z) ≠ 0)
    (hF'der_ne : ∀ z ∈ S_ret, (F'.derivative.map (evalRingHom (C z))).eval (q' z) ≠ 0)
    (hAgree' : ∀ z ∈ S_ret, t ≤ (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x).card) :
    let L := FractionRing K[X]
    let b := F'.natDegree
    let G := (2 * b - 2) * m - b * (b - 1)
    let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
    let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
    let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
    ∃ (loss_tan : K → ℕ) (J' : K → Finset I),
      (∀ z ∈ S_ret, ∀ x ∈ J' z,
        (R_tan z).eval (dom' x) = u₀' x * (H_tan z).eval (dom' x) ∧
        (V_tan z).eval (dom' x) = u₁' x * (H_tan z).eval (dom' x)) ∧
      (∀ z ∈ S_ret, t ≤ (J' z).card + loss_tan z) ∧
      (∑ z ∈ S_ret, loss_tan z ≤ (G + m) * Fintype.card I) := by
  classical
  let L := FractionRing K[X]
  set b := F'.natDegree
  set G := (2 * b - 2) * m - b * (b - 1)
  let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
  let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
  let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
  have hF'discr_ne : F'.discr ≠ 0 := discr_ne_zero F' hF'irr hb' (hchar_b b (by omega) le_rfl)
  obtain ⟨V, U, H_fac, hV0, hU0, hH0, _, hdvd_all, hsplit, hVZ_le, _, _, hHx_all, _⟩ :=
    factor_split F'.discr hF'discr_ne
  have hVdvd : V.map C ∣ F'.discr := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd_all)
  have : Fact (Irreducible (F'.map (genericCoeffs (R := K[X]) (L := L)))) :=
    ⟨irreducible_map_genericCoeffs F' hF'irr (by omega)⟩
  obtain ⟨D₁, hδ₁, hD₁⟩ := exists_regular_logDerivZ (L := L) F' hF'irr hb' hchar_b hU0 hsplit
  have hF'x_ne : ∀ x : I, F'.map (mapRingHom (evalRingHom (dom' x))) ≠ 0 := by
    intro x hx
    have hprim : F'.IsPrimitive := hF'irr.isPrimitive (by omega)
    have hdvd_all_x : ∀ j, C (Polynomial.X - C (dom' x)) ∣ F'.coeff j := by
      intro j
      have h0 := congrArg (fun g : K[X][X] => g.coeff j) hx
      rw [coeff_map, coeff_zero] at h0
      refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
      have h1 := congrArg (fun g : K[X] => g.coeff i) h0
      simpa [coe_mapRingHom, coeff_map, coe_evalRingHom] using h1
    have hu := hprim (C (Polynomial.X - C (dom' x))) ((C_dvd_iff_dvd_coeff _ _).mpr hdvd_all_x)
    have hux : IsUnit (Polynomial.X - C (dom' x) : K[X]) := isUnit_C.mp hu
    exact (by simp : (Polynomial.X - C (dom' x) : K[X]).natDegree ≠ 0)
      (natDegree_eq_zero_of_isUnit hux)
  have hHx_ne : ∀ x : I, H_fac.map (evalRingHom (dom' x)) ≠ 0 := fun x => hHx_all (dom' x)
  let L_line : I → K[X] := fun x => C (u₀' x) + C (u₁' x) * Polynomial.X
  have hL_deg : ∀ x : I, (L_line x).natDegree ≤ 1 := fun x =>
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le 1)
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X])))
  have hfac_site : ∀ x : I,
      ∃ (j : ℕ) (B : K[X][X]),
        j ≤ b ∧ B ≠ 0 ∧ B.eval (L_line x) ≠ 0 ∧ (B.eval (L_line x)).natDegree ≤ m ∧
        F'.map (mapRingHom (evalRingHom (dom' x))) = (Polynomial.X - C (L_line x)) ^ j * B := by
    intro x
    let Fx := F'.map (mapRingHom (evalRingHom (dom' x)))
    obtain ⟨j, B, hjle, hB0, hBeval, hfac⟩ := exists_max_linear_factor Fx (hF'x_ne x) (L_line x)
    have hFx_tot : TotalDegreeLe Fx m := by
      intro k hk
      rw [coeff_map] at hk ⊢
      have hk' : F'.coeff k ≠ 0 := fun h0 => hk (by simp [h0])
      exact (Nat.add_le_add_right natDegree_map_le k).trans (hF'Tot k hk')
    have hB_tot : TotalDegreeLe B m := by
      have hgen : ∀ r : ℕ, ∀ P Q : K[X][X], TotalDegreeLe P m →
          P = (Polynomial.X - C (L_line x)) ^ r * Q → TotalDegreeLe Q m := by
        intro r
        induction r with
        | zero => intro P Q hP hPQ; simp at hPQ; exact hPQ ▸ hP
        | succ r ih =>
          intro P Q hP hPQ
          have hstep1 := totalDegreeLe_of_mul_linear (hL_deg x) hP
            (by rw [hPQ, pow_succ', mul_assoc])
          exact ih _ Q (fun k hk => (hstep1 k hk).trans (Nat.sub_le m 1)) rfl
      exact hgen j Fx B hFx_tot hfac
    exact ⟨j, B, hjle.trans natDegree_map_le, hB0, hBeval,
      natDegree_eval_linear_le (hL_deg x) hB_tot, hfac⟩
  let j_site : I → ℕ := fun x => Classical.choose (hfac_site x)
  let B_site : I → K[X][X] := fun x => Classical.choose (Classical.choose_spec (hfac_site x))
  have hsite_spec : ∀ x : I,
      j_site x ≤ b ∧ B_site x ≠ 0 ∧ (B_site x).eval (L_line x) ≠ 0 ∧
      ((B_site x).eval (L_line x)).natDegree ≤ m ∧
      F'.map (mapRingHom (evalRingHom (dom' x))) =
        (Polynomial.X - C (L_line x)) ^ j_site x * B_site x :=
    fun x => Classical.choose_spec (Classical.choose_spec (hfac_site x))
  let badSite : I → Finset K := fun x =>
    S_ret.filter fun z =>
      ((B_site x).eval (L_line x)).eval z = 0 ∨ (H_fac.map (evalRingHom (dom' x))).eval z = 0
  have hbad_card : ∀ x : I, (badSite x).card ≤ G + m := by
    intro x
    have hsub : badSite x ⊆
        (((B_site x).eval (L_line x)).roots.toFinset) ∪
          ((H_fac.map (evalRingHom (dom' x))).roots.toFinset) := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with h1 | h2
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          ((mem_roots (hsite_spec x).2.2.1).mpr h1))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
          ((mem_roots (hHx_ne x)).mpr h2))
    have hc1 : (((B_site x).eval (L_line x)).roots.toFinset).card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hsite_spec x).2.2.2.1)
    have hc2 : ((H_fac.map (evalRingHom (dom' x))).roots.toFinset).card ≤ G := by
      have hH_Z : H_fac.natDegree ≤ G :=
        (Nat.le_add_left _ _).trans (hVZ_le.trans (discr_natDegree_le F' hb' hF'Tot_c))
      exact (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (natDegree_map_le.trans hH_Z))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let J' : K → Finset I := fun z =>
    Finset.univ.filter fun x =>
      (q' z).eval (dom' x) = u₀' x + z * u₁' x ∧ z ∉ badSite x
  let loss_tan : K → ℕ := fun z => (Finset.univ.filter fun x => z ∈ badSite x).card
  refine ⟨loss_tan, J', ?_, ?_, ?_⟩
  · intro z hz x hx
    obtain ⟨_, hqx, hnotbad⟩ := Finset.mem_filter.mp hx
    have hnot_or : ¬ (((B_site x).eval (L_line x)).eval z = 0 ∨
        (H_fac.map (evalRingHom (dom' x))).eval z = 0) :=
      fun h => hnotbad (Finset.mem_filter.mpr ⟨hz, h⟩)
    push Not at hnot_or
    obtain ⟨hBz_ne, hHz_ne⟩ := hnot_or
    have hB_eval : ((B_site x).map (evalRingHom z)).eval ((q' z).eval (dom' x)) ≠ 0 := by
      have hEq : ((B_site x).eval (L_line x)).eval z =
          ((B_site x).map (evalRingHom z)).eval (u₀' x + z * u₁' x) := by
        have h := Polynomial.hom_eval₂ (B_site x) (RingHom.id K[X]) (evalRingHom z) (L_line x)
        simpa [L_line, eval_map, eval₂_id, mul_comm (u₁' x) z] using h
      rwa [hqx, ← hEq]
    have hj_pos : 0 < j_site x := by
      by_contra h0
      have hj0 : j_site x = 0 := by omega
      have hfac := (hsite_spec x).2.2.2.2
      rw [hj0, pow_zero, one_mul] at hfac
      have hFxz0 : ((F'.map (mapRingHom (evalRingHom (dom' x)))).map (evalRingHom z)).eval
          ((q' z).eval (dom' x)) = 0 := by
        have hcomm : (evalRingHom z).comp (mapRingHom (evalRingHom (dom' x))) =
            (evalRingHom (dom' x)).comp (evalRingHom (C z)) := by
          ext <;> simp
        rw [Polynomial.map_map, hcomm, ← Polynomial.map_map, eval_map]
        have h := Polynomial.hom_eval₂ (F'.map (evalRingHom (C z))) (RingHom.id K[X])
          (evalRingHom (dom' x)) (q' z)
        have h0 := congrArg (evalRingHom (dom' x)) (hF'0 z hz)
        simpa [eval₂_id] using h.symm.trans h0
      rw [hfac] at hFxz0
      exact hB_eval hFxz0
    have hfact : ((j_site x).factorial : K) ≠ 0 := by
      have hgen : ∀ n : ℕ, n ≤ b → (n.factorial : K) ≠ 0 := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hle
          rw [Nat.factorial_succ, Nat.cast_mul]
          exact mul_ne_zero (hchar_b (n + 1) (by omega) hle) (ih (by omega))
      exact hgen (j_site x) (hsite_spec x).1
    have hVz : V.eval z ≠ 0 := by
      intro hvz
      obtain ⟨qV, hqV⟩ := hVdvd
      have h0 := congrArg (fun p : K[X][X] => p.eval (C z)) hqV
      have hVC : (V.map C).eval (C z) = C (V.eval z) := by simp [eval_map]
      rw [eval_mul, hVC, hvz, C_0, zero_mul] at h0
      exact hF'discr_S z hz h0
    have hHtilde_ne : ((V.map C * H_fac).eval (C z)).eval (dom' x) ≠ 0 := by
      have hVC : (V.map C).eval (C z) = C (V.eval z) := by simp [eval_map]
      rw [eval_mul, hVC, eval_mul, eval_C]
      have hHev : (H_fac.eval (C z)).eval (dom' x) = (H_fac.map (evalRingHom (dom' x))).eval z := by
        rw [eval_map]
        have h := Polynomial.hom_eval₂ H_fac (RingHom.id K[X]) (evalRingHom (dom' x)) (C z)
        simpa [eval₂_id] using h
      rw [hHev]
      exact mul_ne_zero hVz hHz_ne
    have hcard : (F'.natDegree : Cardinal) < Cardinal.mk K :=
      (Cardinal.natCast_lt_aleph0 (n := F'.natDegree)).trans_le (Cardinal.aleph0_le_mk K)
    have hrt := received_tangent (L := L) F' (dom' x) z (u₀' x) (u₁' x) (q' z)
      (hF'lead z hz) (hF'0 z hz) (hF'der_ne z hz) D₁ hD₁ (V.map C * H_fac) hδ₁
      hHtilde_ne hqx (j_site x) hj_pos hfact hcard (B_site x) hB_eval (hsite_spec x).2.2.2.2
    refine ⟨?_, hrt.2.1⟩
    simp only [eval_sub, eval_mul, eval_C]
    exact hrt.2.2
  · intro z hz
    have hsub : (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x) ⊆
        J' z ∪ (Finset.univ.filter fun x => z ∈ badSite x) := by
      intro x hx
      by_cases hb0 : z ∈ badSite x
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2, hb0⟩)
    exact (hAgree' z hz).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  · have hswap : ∑ z ∈ S_ret, loss_tan z = ∑ x : I, (badSite x).card := by
      simp_rw [loss_tan, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : badSite x ⊆ S_ret := Finset.filter_subset _ _
      rw [← Finset.card_filter, show S_ret.filter (fun z => z ∈ badSite x) = badSite x from by
        ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩]
    rw [hswap]
    calc ∑ x : I, (badSite x).card ≤ ∑ _x : I, (G + m) := Finset.sum_le_sum fun x _ => hbad_card x
      _ = Fintype.card I * (G + m) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (G + m) * Fintype.card I := Nat.mul_comm _ _

/-- **Johnson-Free Chart + Height + Pointwise Loss + Smooth Tangent Package**:
given an irreducible surface `F : K[X][X][X]` of value degree `b ≥ 2`, total degree `≤ m`,
weighted degree `≤ W`, and sections `(z, q z)` for `z ∈ S`, returns a retained subset
`S_ret ⊆ S` (`(S \ S_ret).card ≤ G + 2 * b * m`), transformed coordinates `(dom', u₀', u₁')`,
transformed surface `F'` (with actual total degree `m₀` satisfying `b ≤ m₀ ≤ m` and matching
`F`'s own scalar/value support), transformed sections `q'`, reduced tangent triples `(H, R, V)`,
height degrees `c`, pointwise losses `loss`, and good agreement sets `J'` satisfying every
hypothesis of `VeroneseCheapRowPolarCap.{veronese_polar_cap_p0, conic_five_column_cap}`
(with ZERO Johnson assumption!). -/
theorem coordinate_chart_polar_data
    {I : Type} [Infinite K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    let L := FractionRing K[X]
    let ι := algebraMap K[X] L
    let b := F.natDegree
    let A := (2 * b - 2) * W - b * (b - 1) * d
    let G := (2 * b - 2) * m - b * (b - 1)
    ∃ (S_ret : Finset K) (dom' : I ↪ K) (u₀' u₁' : I → K)
      (F' : K[X][X][X]) (q' H R V : K → K[X]) (c loss : K → ℕ) (J' : K → Finset I),
      let f : L[X][X] := mapBiv ι F'
      let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
      S_ret ⊆ S ∧
      (S \ S_ret).card ≤ G + 2 * b * m ∧
      Irreducible f ∧
      f.natDegree = b ∧
      b ≤ m₀ ∧ m₀ ≤ m ∧
      (∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m₀) ∧
      (∀ z ∈ S_ret, (f.map (evalRingHom (ι (C z)))).eval (ι (q' z)) = 0) ∧
      (∀ z ∈ S_ret, (f.derivative.map (evalRingHom (ι (C z)))).eval (ι (q' z)) ≠ 0) ∧
      (∀ z ∈ S_ret, H z ≠ 0) ∧
      (∀ z ∈ S_ret, (H z).natDegree ≤ c z ∧ (R z).natDegree ≤ d + c z ∧ (V z).natDegree ≤ d + c z) ∧
      (∀ z ∈ S_ret, ∀ x ∈ J' z,
        (R z).eval (dom' x) = u₀' x * (H z).eval (dom' x) ∧
        (V z).eval (dom' x) = u₁' x * (H z).eval (dom' x)) ∧
      (∀ z ∈ S_ret, t ≤ (J' z).card + loss z) ∧
      (∀ z ∈ S_ret,
        ι (H z) * MvPolynomial.eval ![ι (C z), ι (q' z)] (MvPolynomial.pderiv 0 (mv2EquivBiv.symm f)) +
        ι (V z) * MvPolynomial.eval ![ι (C z), ι (q' z)] (MvPolynomial.pderiv 1 (mv2EquivBiv.symm f)) = 0) ∧
      (∀ z ∈ S_ret, ι (R z) = ι (q' z) * ι (H z) - ι (C z) * ι (V z)) ∧
      (∑ z ∈ S_ret, c z ≤ 2 * A * G + 2 * W * m) ∧
      (∑ z ∈ S_ret, loss z ≤ (G + m) * Fintype.card I) := by
  classical
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  set b := F.natDegree
  set A := (2 * b - 2) * W - b * (b - 1) * d
  set G := (2 * b - 2) * m - b * (b - 1)
  have hchar_b : ∀ r : ℕ, 0 < r → r ≤ b → (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr (hle.trans (le_max_right _ _))
  have hTotF : TotalDegreeLe F m := by
    intro j hj
    have hlc := leadingCoeff_ne_zero.mpr hj
    have hlc2 := leadingCoeff_ne_zero.mpr hlc
    have h := hTot j _ _ hlc2
    omega
  set W₀ := SecondPrimeCoordinateWeight.weight d F
  have hW₀_le : W₀ ≤ W := SecondPrimeCoordinateWeight.weight_le_of_coeff d F hWt
  have hbd_le : b * d ≤ W₀ := by
    have hlc : F.coeff b ≠ 0 := leadingCoeff_ne_zero.mpr hFirr.ne_zero
    have hlc2 := leadingCoeff_ne_zero.mpr hlc
    have hlc3 := leadingCoeff_ne_zero.mpr hlc2
    have hw := SecondPrimeCoordinateWeight.coeff_weight_le d F hlc3
    omega
  have hd_le_W₀ : d ≤ W₀ := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ b * d := Nat.mul_le_mul_right d (by omega)
      _ ≤ W₀ := hbd_le
  have hdiscr_ne : F.discr ≠ 0 := discr_ne_zero F hFirr hb (hchar_b b (by omega) le_rfl)
  have hlead_ne : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hFirr.ne_zero
  let S₁ : Finset K := S.filter fun z => (F.leadingCoeff * F.discr).eval (C z) ≠ 0
  have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
  have hS₁_disc : (S \ S₁).card ≤ G + m := by
    have hEq : S \ S₁ = S.filter fun z => (F.leadingCoeff * F.discr).eval (C z) = 0 := by
      ext z
      simp only [S₁, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
      tauto
    rw [hEq]
    have h1 := card_eval_C_eq_zero_le (F.leadingCoeff * F.discr) (mul_ne_zero hlead_ne hdiscr_ne) S
    have h2 : (F.leadingCoeff * F.discr).natDegree ≤ F.leadingCoeff.natDegree + F.discr.natDegree :=
      natDegree_mul_le
    have h3 : F.leadingCoeff.natDegree ≤ m := by
      have := hTotF F.natDegree hlead_ne
      rw [leadingCoeff]
      omega
    have h4 : F.discr.natDegree ≤ G := discr_natDegree_le F hb hTot
    omega
  have hF0_map : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0 := by
    intro z hz; simpa [eval_map] using hF0 z hz
  have hFder_S₁ : ∀ z ∈ S₁, (F.derivative.map (evalRingHom (C z))).eval (q z) ≠ 0 :=
    fun z hz => eval_deriv_ne_zero_of_discr_ne_zero F hb z (q z) (hF0_map z (hS₁_sub hz))
      (Finset.mem_filter.mp hz).2
  obtain ⟨r, hr_dom, hr_der⟩ := SecondPrimeMobiusSections.common_center S₁
    (Finset.univ.image dom) (fun z => (F.derivative.map (evalRingHom (C z))).eval (q z)) hFder_S₁
  have hr_ne : ∀ x : I, dom x ≠ r := fun x hx =>
    hr_dom (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  let F' : K[X][X][X] := surfaceChart r W₀ d F
  have hF'irr : Irreducible F' := irreducible_surfaceChart r d F hFirr (by omega)
  have hF'deg : F'.natDegree = b := surface_value_degree r W₀ d F
  have hF'Tot : TotalDegreeLe F' m := surface_triangle r W₀ d F m hTotF
  have hF'Wt_le : SecondPrimeCoordinateWeight.weight d F' ≤ W₀ := surface_weight_le r d F
  have hF'Tot_c : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m := by
    intro j i a hne
    have hi : (F'.coeff j).coeff i ≠ 0 := fun hz => hne (by simp [hz])
    have hj : F'.coeff j ≠ 0 := fun hz => hi (by simp [hz])
    have h1 := le_natDegree_of_ne_zero hi
    have h2 := hF'Tot j hj
    omega
  have hF'Wt_c : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W₀ := by
    intro j i a hne
    exact (SecondPrimeCoordinateWeight.coeff_weight_le d F' hne).trans hF'Wt_le
  have hF'Wt_W : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W :=
    fun j i a hne => (hF'Wt_c j i a hne).trans hW₀_le
  let f : L[X][X] := mapBiv ι F'
  let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
  have hf_irr : Irreducible f := irreducible_mapBiv_fractionRing F' hF'irr (by omega)
  have hf_deg : f.natDegree = b := by
    rw [show f.natDegree = F'.natDegree from
      natDegree_map_eq_of_injective (Polynomial.map_injective _ hι) F', hF'deg]
  have hm₀_ge : b ≤ m₀ := by
    have hlc : f.coeff b ≠ 0 := by
      rw [← hf_deg]; exact leadingCoeff_ne_zero.mpr hf_irr.ne_zero
    have hlc2 : (f.coeff b).coeff (f.coeff b).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hlc
    have hsupp : Finsupp.single (0 : Fin 2) (f.coeff b).natDegree + Finsupp.single 1 b ∈
        (mv2EquivBiv.symm f).support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_mv2EquivBiv, RingEquiv.apply_symm_apply]
      exact hlc2
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsupp
    have hsum : (Finsupp.single (0 : Fin 2) (f.coeff b).natDegree + Finsupp.single 1 b).sum
        (fun _ e => e) = (f.coeff b).natDegree + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rw [hsum] at hle
    exact (Nat.le_add_left b _).trans hle
  have hm₀_le : m₀ ≤ m := by
    rw [show m₀ = (mv2EquivBiv.symm f).totalDegree from rfl, ← totalDegreeLe_mv2EquivBiv_iff,
      RingEquiv.apply_symm_apply]
    intro j hj
    have hj' : F'.coeff j ≠ 0 := fun h0 => hj (by simp [f, mapBiv, h0])
    have hdeg_eq : (f.coeff j).natDegree = (F'.coeff j).natDegree := by
      rw [show f.coeff j = (F'.coeff j).map ι from coeff_map _ _]
      exact natDegree_map_eq_of_injective hι _
    rw [hdeg_eq]
    exact hF'Tot j hj'
  have hF_tot_m₀ : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m₀ := by
    intro j i a hne
    have h1 : (F.coeff j).coeff i ≠ 0 := fun hz => hne (by simp [hz])
    have h2 : (F'.coeff j).coeff i ≠ 0 := (scalar_value_support r W₀ d F j i).mpr h1
    have h3 : (f.coeff j).coeff i ≠ 0 := by
      rw [coeff_coeff_mapBiv]
      exact (map_ne_zero_iff ι hι).mpr h2
    have hsupp : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ∈ (mv2EquivBiv.symm f).support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_mv2EquivBiv, RingEquiv.apply_symm_apply]
      exact h3
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsupp
    have hsum : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).sum (fun _ e => e) = i + j := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rwa [hsum] at hle
  let dom' : I ↪ K :=
    ⟨fun x => (dom x - r)⁻¹, fun x y hxy => dom.injective (sub_left_inj.mp (inv_injective hxy))⟩
  let u₀' : I → K := fun x => ((dom x - r)⁻¹) ^ d * u₀ x
  let u₁' : I → K := fun x => ((dom x - r)⁻¹) ^ d * u₁ x
  let q' : K → K[X] := fun z => SecondPrimeMobiusSections.chart r d (q z)
  have hF'discr_ne : F'.discr ≠ 0 :=
    discr_ne_zero F' hF'irr (by omega) (hF'deg ▸ hchar_b b (by omega) le_rfl)
  let S_ret : Finset K := S₁.filter fun z => (F'.discr).eval (C z) ≠ 0
  have hS_ret_S₁ : S_ret ⊆ S₁ := Finset.filter_subset _ _
  have hS_ret_S : S_ret ⊆ S := hS_ret_S₁.trans hS₁_sub
  have hS_disc : (S \ S_ret).card ≤ G + 2 * b * m := by
    have hsub : S \ S_ret ⊆ (S \ S₁) ∪ (S₁.filter fun z => (F'.discr).eval (C z) = 0) := by
      intro z hz
      obtain ⟨hzS, hzNot⟩ := Finset.mem_sdiff.mp hz
      by_cases hz1 : z ∈ S₁
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz1, ?_⟩)
        by_contra hne
        exact hzNot (Finset.mem_filter.mpr ⟨hz1, hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzS, hz1⟩)
    have h2 : (S₁.filter fun z => (F'.discr).eval (C z) = 0).card ≤ G := by
      have h := card_eval_C_eq_zero_le F'.discr hF'discr_ne S₁
      have hd := discr_natDegree_le F' (by omega) hF'Tot_c
      rw [hF'deg] at hd
      exact h.trans hd
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hG_le : G ≤ (2 * b - 2) * m := Nat.sub_le _ _
    have hmul : (2 * b - 2) * m + m ≤ 2 * b * m := by
      have hle : 2 * b - 2 + 1 ≤ 2 * b := by omega
      calc (2 * b - 2) * m + m = (2 * b - 2 + 1) * m := by ring
        _ ≤ 2 * b * m := Nat.mul_le_mul_right m hle
    omega
  have hq'_deg : ∀ z ∈ S_ret, (q' z).natDegree ≤ d :=
    fun z hz => chart_degree_le r d (q z) (hq z (hS_ret_S hz))
  have hF'0 : ∀ z ∈ S_ret, (F'.map (evalRingHom (C z))).eval (q' z) = 0 := by
    intro z hz
    rw [surface_fiber, plane_graph r W₀ d _ (q z) (hq z (hS_ret_S hz)) (section_weight d F z),
      hF0_map z (hS_ret_S hz), map_zero]
  have hF'lead : ∀ z ∈ S_ret, F'.leadingCoeff.eval (C z) ≠ 0 := by
    intro z hz
    have hfl : F.leadingCoeff.eval (C z) ≠ 0 := fun h0 =>
      (Finset.mem_filter.mp (hS_ret_S₁ hz)).2 (by rw [eval_mul, h0, zero_mul])
    have hcoeff : F'.leadingCoeff.eval (C z) = ((F'.map (evalRingHom (C z))).coeff b) := by
      rw [coeff_map, leadingCoeff, hF'deg]; rfl
    rw [hcoeff, surface_fiber, plane_coeff, coeff_map]
    change ((F.leadingCoeff.eval (C z)).taylor r).reflect (W₀ - b * d) ≠ 0
    exact fun h => hfl ((taylorEquiv r).injective (by simpa using reflect_eq_zero_iff.mp h))
  have hF'good : ∀ z ∈ S_ret, (F'.leadingCoeff * F'.discr).eval (C z) ≠ 0 := fun z hz => by
    rw [eval_mul]; exact mul_ne_zero (hF'lead z hz) (Finset.mem_filter.mp hz).2
  have hF'der_deg : ∀ z ∈ S_ret,
      ((F'.derivative.map (evalRingHom (C z))).eval (q' z)).natDegree = W₀ - d := by
    intro z hz
    rw [← derivative_map, surface_fiber]
    exact derivative_graph_degree r W₀ d (F.map (evalRingHom (C z))) (q z)
      (hq z (hS_ret_S hz)) (section_weight d F z) (by
        simpa [derivative_map] using hr_der z (hS_ret_S₁ hz))
  have hF'der_ne : ∀ z ∈ S_ret, (F'.derivative.map (evalRingHom (C z))).eval (q' z) ≠ 0 :=
    fun z hz => eval_deriv_ne_zero_of_discr_ne_zero F' (by omega) z (q' z) (hF'0 z hz) (hF'good z hz)
  let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
  let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
  let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
  let c_tan : K → ℕ := fun z => (H_tan z).natDegree
  have hH_ne : ∀ z ∈ S_ret, H_tan z ≠ 0 := fun z _ =>
    nonZeroDivisors.ne_zero (IsFractionRing.den K[X] _).property
  have hrel_tan : ∀ z ∈ S_ret,
      (F'.derivative.map (evalRingHom (C z))).eval (q' z) * V_tan z =
        -(((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)) *
          H_tan z := by
    intro z hz
    let t_z := (F'.derivative.map (evalRingHom (C z))).eval (q' z)
    let w_z := ((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)
    let v := -ι w_z / ι t_z
    apply hι
    change ι (t_z * IsFractionRing.num K[X] v) = ι (-w_z * (IsFractionRing.den K[X] v : K[X]))
    have h := (IsFractionRing.num_mul_den_eq_num_iff_eq (A := K[X]) (x := v) (y := v)).mpr rfl
    have htL : ι t_z ≠ 0 := (map_ne_zero_iff ι hι).mpr (hF'der_ne z hz)
    rw [map_mul, map_mul, map_neg, ← h]
    dsimp only [v]
    rw [← mul_assoc, mul_div_cancel₀ _ htL]
  have hV_deg : ∀ z ∈ S_ret, (V_tan z).natDegree ≤ d + c_tan z := by
    intro z hz
    by_cases h0 : V_tan z = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · let t_z := (F'.derivative.map (evalRingHom (C z))).eval (q' z)
      let w_z := ((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)
      have hrel : t_z * V_tan z = -w_z * H_tan z := hrel_tan z hz
      have hw_deg : w_z.natDegree ≤ W₀ := by
        dsimp [w_z]
        rw [eval_eq_sum, sum_def]
        apply natDegree_sum_le_of_forall_le
        intro j hj
        rw [mem_support_iff, coeff_map] at hj
        rw [coeff_map]
        have hcj : (F'.coeff j).derivative ≠ 0 := fun h0 => hj (by
          change ((F'.coeff j).derivative).eval (C z) = 0
          rw [h0, eval_zero])
        have hj' : F'.coeff j ≠ 0 := fun h0 => hcj (by simp [h0])
        have hdeg_coeff : ((F'.coeff j).derivative.eval (C z)).natDegree + j * d ≤ W₀ := by
          have h1 : ((F'.coeff j).derivative.eval (C z)).natDegree ≤
              Bivariate.degreeX (F'.coeff j).derivative := by
            have hsw : (Bivariate.swap (F'.coeff j).derivative).map (evalRingHom z) =
                (F'.coeff j).derivative.eval (C z) := by
              simpa only [Bivariate.evalY, Bivariate.evalX_eq_map] using
                (Bivariate.evalY_eq_evalX_swap z (F'.coeff j).derivative).symm
            rw [← hsw, ← Bivariate.natDegreeY_swap]
            exact natDegree_map_le
          have h2 : Bivariate.degreeX (F'.coeff j).derivative ≤ Bivariate.degreeX (F'.coeff j) := by
            obtain ⟨i, hi, heq, _⟩ := Bivariate.exists_max_index_degreeX _ hcj
            rw [← heq]
            have h3 : ((F'.coeff j).derivative.coeff i).natDegree ≤
                ((F'.coeff j).coeff (i + 1)).natDegree := by
              rw [coeff_derivative, show (↑i + 1 : K[X]) = C ((i : K) + 1) from by simp, mul_comm]
              exact natDegree_C_mul_le _ _
            exact h3.trans (Bivariate.coeff_natDegree_le_degreeX (F'.coeff j) (i + 1))
          obtain ⟨i₀, hi₀, heq₀, _⟩ := Bivariate.exists_max_index_degreeX (F'.coeff j) hj'
          have h3 := hF'Wt_c j i₀ _ (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi₀))
          rw [heq₀] at h3
          omega
        have hqpow := (natDegree_pow_le (p := q' z) (n := j)).trans
          (Nat.mul_le_mul_left j (hq'_deg z hz))
        change ((F'.coeff j).derivative.eval (C z) * q' z ^ j).natDegree ≤ W₀
        exact natDegree_mul_le.trans (by omega)
      have hw_ne : w_z ≠ 0 := by
        intro hw0
        rw [hw0, neg_zero, zero_mul] at hrel
        exact mul_ne_zero (hF'der_ne z hz) h0 hrel
      have hdeg_eq := congrArg Polynomial.natDegree hrel
      rw [natDegree_mul (hF'der_ne z hz) h0,
        natDegree_mul (neg_ne_zero.mpr hw_ne) (hH_ne z hz), natDegree_neg,
        hF'der_deg z hz] at hdeg_eq
      dsimp only [c_tan]
      omega
  have hR_deg : ∀ z ∈ S_ret, (R_tan z).natDegree ≤ d + c_tan z := by
    intro z hz
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (hq'_deg z hz) le_rfl)
    · exact (natDegree_C_mul_le _ _).trans (hV_deg z hz)
  have hheight : ∑ z ∈ S_ret, c_tan z ≤ 2 * A * G + 2 * W * m := by
    have h := total_denominator_height_le F' hF'irr (by omega) hF'Tot_c hF'Wt_W
      (by rwa [hF'deg]) S_ret q' hF'0 hF'good
    rwa [hF'deg] at h
  have hAgree' : ∀ z ∈ S_ret,
      t ≤ (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x).card := by
    intro z hz
    have hAg_eq : (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x) =
        (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hscale : ((dom x - r)⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero (sub_ne_zero.mpr (hr_ne x)))
      have hev := chart_eval r (dom x) (hr_ne x) d (q z) (hq z (hS_ret_S hz))
      change (q' z).eval (dom' x) = ((dom x - r)⁻¹) ^ d * (q z).eval (dom x) at hev
      rw [hev]
      dsimp only [u₀', u₁']
      rw [show ((dom x - r)⁻¹) ^ d * u₀ x + z * (((dom x - r)⁻¹) ^ d * u₁ x) =
        ((dom x - r)⁻¹) ^ d * (u₀ x + z * u₁ x) by ring]
      exact (mul_right_inj' hscale).symm
    exact (hAgree z (hS_ret_S hz)).trans_eq (congrArg Finset.card hAg_eq)
  obtain ⟨loss_tan, J', hJ'_ag, henough, hloss_sum⟩ :=
    polar_pointwise_loss_package dom' u₀' u₁' F' hF'irr (by omega) hF'Tot hF'Tot_c
      (by rwa [hF'deg]) S_ret q' hF'0 hF'lead (fun z hz => (Finset.mem_filter.mp hz).2)
      hF'der_ne hAgree'
  rw [hF'deg] at hloss_sum
  refine ⟨S_ret, dom', u₀', u₁', F', q', H_tan, R_tan, V_tan, c_tan, loss_tan, J',
    hS_ret_S, hS_disc, hf_irr, hf_deg, hm₀_ge, hm₀_le, hF_tot_m₀, ?_, ?_, hH_ne, ?_,
    hJ'_ag, henough, ?_, ?_, hheight, hloss_sum⟩
  · intro z hz
    rw [mapBiv_eval_comm, hF'0 z hz, map_zero]
  · intro z hz
    rw [mapBiv_deriv_comm]
    exact (map_ne_zero_iff ι hι).mpr (hF'der_ne z hz)
  · intro z hz
    exact ⟨le_rfl, hR_deg z hz, hV_deg z hz⟩
  · intro z hz
    rw [eval_pderiv_zero_mv2EquivBiv, eval_pderiv_one_mv2EquivBiv, RingEquiv.apply_symm_apply,
      mapBiv_coeffDeriv_comm, mapBiv_deriv_comm, ← map_mul, ← map_mul, ← map_add]
    have hzero : H_tan z *
        ((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z) +
        V_tan z * (F'.derivative.map (evalRingHom (C z))).eval (q' z) = 0 := by
      linear_combination hrel_tan z hz
    rw [hzero, map_zero]
  · intro z _
    simp [R_tan, map_sub, map_mul]

end PolarChartPackage

/-! ## Section 4: Unconditional Tier-2 Polar Nonlinear Component Caps -/

section PolarComponentCaps

variable {K I : Type} [Field K] [Infinite K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- **Unconditional Beyond-Johnson Polar Cap (`s * (s - 1) < m₀`)**:
requires NO Johnson inequality `n * d < t ^ 2` — only positive Veronese determinant gap
`a * C(s+2, 2) * t > C(a+2, 3) * n + s(s+1)(s+2)/3 * d`. -/
theorem polar_component_cap_of_totalDegree_gt
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {s a d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (has : a ≤ s)
    (hgap : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d <
      a * (s + 2).choose 2 * t)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree)
        (m * (m - 1)) →
      (r : K) ≠ 0)
    (hm_gt : ∃ j i, (F.coeff j).coeff i ≠ 0 ∧ s * (s - 1) < i + j)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    S.card ≤ polarExtraPrice s a (Fintype.card I) d t W m F.natDegree := by
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  have hchar_log : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr (hle.trans (le_max_left _ _))
  obtain ⟨S_ret, dom', u₀', u₁', F', q', H, R, V, c, loss, J', hsub, hdisc, hf_irr, hf_deg,
      hm₀_ge, hm₀_le, hF_tot_m₀, hpt_on, hpt_sm, hH_ne, hdeg, hag, henough, htan, hR_eq,
      hC₀, hR₀⟩ :=
    coordinate_chart_polar_data dom u₀ u₁ F hFirr hb hTot hWt hchar_log S q hq hF0 hAgree
  let f : L[X][X] := mapBiv ι F'
  let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
  have hsplit : S.card = (S \ S_ret).card + S_ret.card :=
    (Finset.card_sdiff_add_card_eq_card hsub).symm
  rw [hsplit]
  by_cases hempty : S_ret = ∅
  · have h0 : S_ret.card = 0 := by rw [hempty]; rfl
    rw [h0, add_zero]
    unfold polarExtraPrice
    dsimp only
    exact (hdisc.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hf_geom : Irreducible (mapBiv (algebraMap L (AlgebraicClosure L)) f) :=
    irreducible_algebraicClosure_of_smooth_y f hf_irr (ι (C z₀)) (ι (q' z₀))
      (hpt_on z₀ hz₀) (hpt_sm z₀ hz₀)
  have hm₀_gt : s * (s - 1) < m₀ := by
    obtain ⟨j₁, i₁, hne₁, hgt₁⟩ := hm_gt
    have := hF_tot_m₀ j₁ i₁ _ (leadingCoeff_ne_zero.mpr hne₁)
    dsimp only [m₀, f, ι, L]
    omega
  have hm₀_ge' : F.natDegree ≤ m₀ := hm₀_ge
  have hm₀_le' : m₀ ≤ m := hm₀_le
  have hchar_m₀ : ∀ k : ℕ, 0 < k → k ≤ m₀ * (m₀ - 1) → (k : K) ≠ 0 := by
    intro k hk hkle
    have hmul : m₀ * (m₀ - 1) ≤ m * (m - 1) :=
      Nat.mul_le_mul hm₀_le' (Nat.sub_le_sub_right hm₀_le' 1)
    exact hchar k hk ((hkle.trans hmul).trans (le_max_right _ _))
  let D' := a * (s + 2).choose 2 * t - (a + 2).choose 3 * Fintype.card I -
    (s * (s + 1) * (s + 2) / 3) * d
  have hD'_pos : 0 < D' := by dsimp only [D']; omega
  have hgap_le : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d + D' ≤
      a * (s + 2).choose 2 * t := by dsimp only [D']; omega
  have hpt_inj : Set.InjOn (fun z : K => (ι (C z), ι (q' z))) (S_ret : Set K) := by
    intro z₁ _ z₂ _ heq
    exact C_injective (hι (congrArg Prod.fst heq))
  have hret := veronese_polar_cap_p0 has (by omega : 2 ≤ m₀) hm₀_ge' hm₀_gt hchar_m₀
    dom' u₀' u₁' f rfl (le_of_eq hf_deg) hf_geom S_ret (fun z => (ι (C z), ι (q' z)))
    hpt_inj hpt_on H R V c loss J' hH_ne hdeg hag henough htan hR_eq hC₀ hR₀ hD'_pos hgap_le
  have hbez_le : s * (m₀ * (m₀ - 1) - (m₀ - F.natDegree) * (m₀ - F.natDegree - 1)) ≤
      s * (m * (m - 1) - (m - F.natDegree) * (m - F.natDegree - 1)) :=
    Nat.mul_le_mul_left s (polar_bezout_mono hm₀_ge' hm₀_le')
  dsimp only [D'] at hret
  unfold polarExtraPrice
  dsimp only
  omega

/-- **Beyond-Johnson Conic 5-Column Component Cap (`m = 2`)**:
requires NO Johnson inequality — only `n + 6 * d < 5 * t` and characteristic `≠ 2`. Directly
certifies the `m = b = 2` branch (`12,093` labels at `696,254,464` errors) of
`TangentPolarWindows.beyond_johnson`. -/
theorem conic_five_column_component_cap
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {d t W : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ 2)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (hgap : Fintype.card I + 6 * d < 5 * t)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    S.card ≤ conicFiveColumnPrice (Fintype.card I) d t W := by
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  obtain ⟨S_ret, dom', u₀', u₁', F', q', H, R, V, c, loss, J', hsub, hdisc, hf_irr, hf_deg,
      hm₀_ge, hm₀_le, _, hpt_on, hpt_sm, hH_ne, hdeg, hag, henough, htan, hR_eq,
      hC₀, hR₀⟩ :=
    coordinate_chart_polar_data dom u₀ u₁ F hFirr hb hTot hWt hchar S q hq hF0 hAgree
  let f : L[X][X] := mapBiv ι F'
  let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
  have hb2 : F.natDegree = 2 := by omega
  have hm₀2 : m₀ = 2 := by dsimp only [m₀, f, ι, L]; omega
  have hsplit : S.card = (S \ S_ret).card + S_ret.card :=
    (Finset.card_sdiff_add_card_eq_card hsub).symm
  rw [hsplit]
  by_cases hempty : S_ret = ∅
  · have h0 : S_ret.card = 0 := by rw [hempty]; rfl
    rw [h0, add_zero]
    rw [hb2] at hdisc
    unfold conicFiveColumnPrice
    dsimp only
    exact (hdisc.trans (by omega : (2 * 2 - 2) * 2 - 2 * (2 - 1) + 2 * 2 * 2 ≤ 2 + 8 + 4)).trans
      (Nat.le_add_right _ _)
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hf_geom : Irreducible (mapBiv (algebraMap L (AlgebraicClosure L)) f) :=
    irreducible_algebraicClosure_of_smooth_y f hf_irr (ι (C z₀)) (ι (q' z₀))
      (hpt_on z₀ hz₀) (hpt_sm z₀ hz₀)
  have hchar2 : (2 : K) ≠ 0 := hchar 2 (by omega) (hb.trans (le_max_right _ _))
  let D := 5 * t - Fintype.card I - 6 * d
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hgap_le : Fintype.card I + 6 * d + D ≤ 5 * t := by dsimp only [D]; omega
  have hpt_inj : Set.InjOn (fun z : K => (ι (C z), ι (q' z))) (S_ret : Set K) := by
    intro z₁ _ z₂ _ heq
    exact C_injective (hι (congrArg Prod.fst heq))
  have hret := conic_five_column_cap hchar2 dom' u₀' u₁' f hm₀2 hf_geom S_ret
    (fun z => (ι (C z), ι (q' z))) hpt_inj hpt_on H R V c loss J' hH_ne hdeg hag henough
    htan hR_eq hC₀ hR₀ hD_pos hgap_le
  rw [hb2] at hdisc hret
  have hret' : S_ret.card ≤ 4 + 5 * ((2 + 2) * Fintype.card I +
      2 * (2 * (2 * W - 2 * d) * 2 + 4 * W)) / (5 * t - Fintype.card I - 6 * d) := by
    dsimp only [D] at hret
    refine hret.trans_eq (by congr 3; omega)
  unfold conicFiveColumnPrice
  dsimp only
  omega

/-- **Unconditional Beyond-Johnson Nonlinear Component Cap (`s = 2, a = 1`)**:
for ANY irreducible nonlinear surface `F` (`2 ≤ b`, `TotalDegreeLe F m`, `weight ≤ W`) with
both `n + 8 * d < 6 * t` and `n + 6 * d < 5 * t` (works strictly past Johnson, e.g.,
`696,254,464` errors at rate `1/8`!), either `m₀ = 2` (capped by `conicFiveColumnPrice`) or
`3 ≤ m₀ ≤ m` (capped by `polarExtraPrice 2 1`). This counts witnesses on the single component
`F` only; it is not a bound on `epsMCA`. -/
theorem beyond_johnson_polar_component_cap
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (hgap6 : Fintype.card I + 8 * d < 6 * t)
    (hgap5 : Fintype.card I + 6 * d < 5 * t)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree)
        (m * (m - 1)) →
      (r : K) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    S.card ≤ max (conicFiveColumnPrice (Fintype.card I) d t W)
      (polarExtraPrice 2 1 (Fintype.card I) d t W m F.natDegree) := by
  by_cases hdeg2 : ∀ j i, (F.coeff j).coeff i ≠ 0 → i + j ≤ 2
  · have hTot2 : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ 2 := fun j i a' hne =>
      hdeg2 j i (fun h0 => hne (by simp [h0]))
    have hchar_log : ∀ r : ℕ, 0 < r →
        r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
        (r : K) ≠ 0 :=
      fun r hr hle => hchar r hr (hle.trans (le_max_left _ _))
    exact (conic_five_column_component_cap dom u₀ u₁ F hFirr hb hTot2 hWt hgap5 hchar_log
      S q hq hF0 hAgree).trans (le_max_left _ _)
  · push Not at hdeg2
    have hgap21 : (1 + 2).choose 3 * Fintype.card I + (2 * (2 + 1) * (2 + 2) / 3) * d <
        1 * (2 + 2).choose 2 * t := by
      have hc1 : (1 + 2).choose 3 = 1 := by decide
      have hc2 : (2 + 2).choose 2 = 6 := by decide
      have hc3 : 2 * (2 + 1) * (2 + 2) / 3 = 8 := by decide
      rw [hc1, hc2, hc3, one_mul, one_mul]
      exact hgap6
    have hgt : ∃ j i, (F.coeff j).coeff i ≠ 0 ∧ 2 * (2 - 1) < i + j := by
      simpa using hdeg2
    exact (polar_component_cap_of_totalDegree_gt dom u₀ u₁ F hFirr hb hTot hWt (by omega : 1 ≤ 2)
      hgap21 hchar hgt S q hq hF0 hAgree).trans (le_max_right _ _)

/-- **Unconditional Tier-2 Polar Logarithmic Component Cap**:
matches `TangentPolarWindows.price` for EVERY irreducible surface `F : K[X][X][X]` of value
degree `b ≥ 2`, total degree `≤ m`, weighted degree `≤ W`, and polar parameters `(s, a)`! -/
theorem polar_logarithmic_component_cap
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {s a d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (hJ : Fintype.card I * d < t ^ 2)
    (has : a ≤ s)
    (hgap : 0 < s → (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d <
      a * (s + 2).choose 2 * t)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree)
        (m * (m - 1)) →
      (r : K) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    S.card ≤ polarLogDerivPrice s a (Fintype.card I) d t W m F.natDegree := by
  have hchar_log : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr (hle.trans (le_max_left _ _))
  have hord := logarithmic_component_cap dom u₀ u₁ F hFirr hb hTot hWt hJ hchar_log S q hq hF0 hAgree
  unfold polarLogDerivPrice
  dsimp only
  by_cases htriv : s = 0 ∨ m ≤ s * (s - 1)
  · simp only [htriv, ↓reduceIte]; exact hord
  simp only [htriv, ↓reduceIte]
  push Not at htriv
  obtain ⟨hs_ne, hm_gt_z⟩ := htriv
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
  by_cases hlow_deg : ∀ j i, (F.coeff j).coeff i ≠ 0 → i + j ≤ s * (s - 1)
  · have hb_le_z : F.natDegree ≤ s * (s - 1) := by
      have hlc : F.coeff F.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hFirr.ne_zero
      have hlc2 : (F.coeff F.natDegree).coeff (F.coeff F.natDegree).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr hlc
      have := hlow_deg F.natDegree _ hlc2
      omega
    have hTot_z : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ s * (s - 1) :=
      fun j i a' hne => hlow_deg j i (fun h0 => hne (by simp [h0]))
    have hcap_z := logarithmic_component_cap dom u₀ u₁ F hFirr hb hTot_z hWt hJ hchar_log
      S q hq hF0 hAgree
    simp only [hb_le_z, ↓reduceIte]
    exact hcap_z.trans (le_max_right _ _)
  · push Not at hlow_deg
    have hextra := polar_component_cap_of_totalDegree_gt dom u₀ u₁ F hFirr hb hTot hWt
      has (hgap hs_pos) hchar hlow_deg S q hq hF0 hAgree
    have hcomp : S.card ≤ polarComponentPrice s a (Fintype.card I) d t W m F.natDegree := by
      unfold polarComponentPrice
      unfold logDerivPrice at hord
      unfold polarExtraPrice at hextra
      dsimp only at hord hextra ⊢
      have hmin : ∀ p x y : ℕ, p + min x y = min (p + x) (p + y) := fun p x y => by omega
      rw [hmin]
      refine le_min ?_ (by omega)
      simpa only [Nat.mul_assoc] using hord
    exact hcomp.trans (le_max_left _ _)

/-- `DecidableEq`-free variant of `polar_logarithmic_component_cap` taking explicit agreement sets. -/
theorem polar_logarithmic_component_cap_exists_set {K' I' : Type} [Field K'] [Infinite K']
    [Fintype I']
    (dom : I' ↪ K') (u₀ u₁ : I' → K')
    {s a d t W m : ℕ} (F : K'[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (hJ : Fintype.card I' * d < t ^ 2)
    (has : a ≤ s)
    (hgap : 0 < s → (a + 2).choose 3 * Fintype.card I' + (s * (s + 1) * (s + 2) / 3) * d <
      a * (s + 2).choose 2 * t)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree)
        (m * (m - 1)) →
      (r : K') ≠ 0)
    (S : Finset K') (q : K' → K'[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, ∃ J : Finset I', t ≤ J.card ∧
      ∀ x ∈ J, (q z).eval (dom x) = u₀ x + z * u₁ x) :
    S.card ≤ polarLogDerivPrice s a (Fintype.card I') d t W m F.natDegree := by
  classical
  refine polar_logarithmic_component_cap dom u₀ u₁ F hFirr hb hTot hWt hJ has hgap hchar
    S q hq hF0 ?_
  intro z hz
  obtain ⟨J, hJt, hJeq⟩ := hAgree z hz
  exact hJt.trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hJeq x hx⟩)

/-- Direct `max A b` characteristic adapter when `m * (m - 1) ≤ max A b` (true in all
`TangentPolarWindows` production regimes), matching `TwoSurfaceFactorAccounting.NonlinearComponentCap`. -/
theorem polar_logarithmic_component_cap_of_le_max
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {s a d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (hJ : Fintype.card I * d < t ^ 2)
    (has : a ≤ s)
    (hgap : 0 < s → (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d <
      a * (s + 2).choose 2 * t)
    (hm_char : m * (m - 1) ≤
      max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    S.card ≤ polarLogDerivPrice s a (Fintype.card I) d t W m F.natDegree :=
  polar_logarithmic_component_cap dom u₀ u₁ F hFirr hb hTot hWt hJ has hgap
    (fun r hr hle => hchar r hr (hle.trans (max_le le_rfl hm_char))) S q hq hF0 hAgree

end PolarComponentCaps

#print axioms polarComponentPrice_le_loose
#print axioms polar_bezout_mono
#print axioms irreducible_mapBiv_fractionRing
#print axioms coordinate_chart_polar_data
#print axioms polar_component_cap_of_totalDegree_gt
#print axioms conic_five_column_component_cap
#print axioms beyond_johnson_polar_component_cap
#print axioms polar_logarithmic_component_cap
#print axioms polar_logarithmic_component_cap_exists_set
#print axioms polar_logarithmic_component_cap_of_le_max

end ArkLib.ProximityGap.Frontier.PolarNonlinearComponentCap
