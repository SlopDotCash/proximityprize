/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.MobiusSubgroupBound
import ArkLib.Data.CodingTheory.ProximityGap.SubgroupGaussSumSecondMoment
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second
import Mathlib.Data.Finset.Powerset

/-!
# Cyclotomic Orbit-Class Dispersion, Depth-7 (`126871`) Orbit-Class Variance Equivalence,
and Combinatorial Newton–Girard Recurrence

This module advances the analytic CORE along three interconnected fronts using only prebuilt
canonical substrate imports:

1. **Cyclotomic Bose–Mesner Orbit Dispersion, `> 16×` Leakage Above `65,663,244`, and `≥ 342`
   Occupied Cyclotomic Classes (`§1`):**
   `_BGKCyclotomicIntersectionIntegralityAudit` showed that integrality, row mass `n`, and
   Cauchy–Davenport leave the two-cell row `(2^30 - 1, 1)` admissible (`1` leaked unit vs the
   `65,663,244`-unit primitive Wick gap `8264 / 135135`). We prove the exact pointwise orbit
   identity `repCount G t = pairOrbitProfile G n (t^n)` (`t ≠ 0`), establish the unconditional
   production bound `pairOrbitProfile G (2^30) u ≤ 3,143,679` (`p > 2^40`) via
   `MobiusSubgroupBound.production_graph_graded`, and deduce at both `P₁` and `P₂`:
   * `135135 * pairOrbitProfile G (2^30) u < 126871 * 2^30` for **every** nonzero cyclotomic class
     `u ≠ 0` (closing single-class concentration by `> 320×`);
   * off-class leakage `(2^30 - 1) - pairOrbitProfile G (2^30) u ≥ 1,070,598,144 > 16 * 65,663,244`
     out of every class;
   * at least `342` occupied nonzero cyclotomic classes in `1 + G` (`215×` beyond Cauchy–Davenport).
   The general lemma `cyclotomic_leakage_and_classes_of_cap` would give `≥ 1,071,245,921` leaked
   units and `≥ 431` occupied classes from the `2,495,902` cap of
   `CarbonBGKM4ConfluentStepanovAndMoments`, but that instantiation is not carried out here.
   No statement in this module mentions a Reed–Solomon code, an MCA bad-scalar count or a list
   size; the results are about additive statistics of `G = μ_n` only.

2. **Exact Orbit-Class Subset-Sum Variance Identity and Depth-7 (`126871`) Equivalence (`§2`):**
   For any `G = μ_n` (`|G| = n > 0`) and any subset size `r`, grouping `r`-subsets by the
   cyclotomic invariant `u = (∑_{x ∈ S} x)^n` (`subsetOrbitMass G n r u`) proves:
   * `G.card ∣ subsetOrbitMass G n r u` for every `u ≠ 0` (free `G`-action on nonzero sums);
   * the quotient-free orbit-class Parseval identity
     `n * ∑_y a_y^2 = n * S_0^2 + ∑_{u ≠ 0} S_u^2`;
   * the exact equivalence of the depth-7 `126871` ordered-injective variance target
     `∑_{b ≠ 0} ‖7! * subsetFourier ψ G 7 b‖^2 ≤ 126871 * |F| * |G|^7`
     with the orbit-class quadratic inequality on `(S_0, (S_u)_{u ≠ 0})`.

3. **Combinatorial Telescoping Proof of Character-Space Newton–Girard (`§3`):**
   Proves directly on `subsetFourier ψ G r b` and `eta ψ G (k * b)`—via an elementary
   insert/erase telescoping bijection with zero polynomial or symmetric-function overhead—that for
   every finite set `G ⊆ F` and every `r ≥ 1`,
   `r * subsetFourier ψ G r b` equals
   `∑_{j < r} (-1)^j * eta ψ G ((j + 1) * b) * subsetFourier ψ G (r - 1 - j) b`,
   and consequently for `injectivePeriod ψ G r b = r! * e_r(b)`,
   `injectivePeriod ψ G r b` equals
   `(r - 1)! * ∑_{j < r} (-1)^j * eta ψ G ((j + 1) * b) * subsetFourier ψ G (r - 1 - j) b`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.CarbonBGKM5DepthSevenOrbitAndNewton

open Finset AddChar
open ProximityGap.MobiusSubgroupBound (production_graph_graded)
open ArkLib.ProximityGap.SubgroupGaussSumSecondMoment (eta)

/-! ## §1. Cyclotomic Bose–Mesner orbit dispersion, leakage `> 16 × 65,663,244`, and `≥ 342`
occupied cyclotomic classes -/

/-- Ordered additive representation count `repCount G t = #{x ∈ G : t - x ∈ G}`. -/
def repCount {F : Type*} [Sub F] [DecidableEq F] (G : Finset F) (t : F) : ℕ :=
  (G.filter (fun x => t - x ∈ G)).card

/-- Depth-2 cyclotomic orbit profile `k_u = #{s ∈ G : (1 + s)^n = u}`. -/
def pairOrbitProfile {F : Type*} [CommRing F] [DecidableEq F]
    (G : Finset F) (n : ℕ) (u : F) : ℕ :=
  (G.filter (fun s => (1 + s) ^ n = u)).card

/-- Set of occupied nonzero cyclotomic classes in `1 + G`. -/
def occupiedPairOrbits {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (G : Finset F) (n : ℕ) : Finset F :=
  ((Finset.univ : Finset F).erase 0).filter (fun u => 0 < pairOrbitProfile G n u)

/-- **Pointwise orbit-invariance identity:** for every `t ≠ 0`, `repCount G t` depends only on the
cyclotomic class `t^n` and equals `pairOrbitProfile G n (t^n)`. -/
theorem repCount_eq_pairOrbitProfile {F : Type*} [Field F] [DecidableEq F]
    {G : Finset F} {n : ℕ} (hn : 0 < n) (hG : ∀ x, x ∈ G ↔ x ^ n = 1)
    {t : F} (ht : t ≠ 0) :
    repCount G t = pairOrbitProfile G n (t ^ n) := by
  unfold repCount pairOrbitProfile
  refine Finset.card_nbij' (fun x => (t - x) / x) (fun s => t / (1 + s)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxG, htxG⟩ := Finset.mem_filter.mp hx
    have hx1 : x ^ n = 1 := (hG x).mp hxG
    have htx1 : (t - x) ^ n = 1 := (hG (t - x)).mp htxG
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hx1
      exact zero_ne_one hx1
    refine Finset.mem_filter.mpr ⟨(hG _).mpr ?_, ?_⟩
    · rw [div_pow, htx1, hx1, div_one]
    · have h1s : 1 + (t - x) / x = t / x := by
        field_simp [hx0]
        ring
      rw [h1s, div_pow, hx1, div_one]
  · intro s hs
    obtain ⟨hsG, hsu⟩ := Finset.mem_filter.mp hs
    have hs1 : s ^ n = 1 := (hG s).mp hsG
    have h1s0 : 1 + s ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn.ne'] at hsu
      exact pow_ne_zero n ht hsu.symm
    refine Finset.mem_filter.mpr ⟨(hG _).mpr ?_, (hG _).mpr ?_⟩
    · rw [div_pow, hsu, div_self (pow_ne_zero n ht)]
    · have htx : t - t / (1 + s) = s * (t / (1 + s)) := by
        field_simp [h1s0]
        ring
      rw [htx, mul_pow, hs1, one_mul, div_pow, hsu, div_self (pow_ne_zero n ht)]
  · intro x hx
    dsimp only
    have hx1 : x ^ n = 1 := (hG x).mp (Finset.mem_filter.mp hx).1
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hx1
      exact zero_ne_one hx1
    have h1s : 1 + (t - x) / x = t / x := by
      field_simp [hx0]
      ring
    rw [h1s, div_div_cancel₀ ht]
  · intro s hs
    dsimp only
    have hsu := (Finset.mem_filter.mp hs).2
    have h1s0 : 1 + s ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn.ne'] at hsu
      exact pow_ne_zero n ht hsu.symm
    have hx0 : t / (1 + s) ≠ 0 := div_ne_zero ht h1s0
    have htx : t - t / (1 + s) = s * (t / (1 + s)) := by
      field_simp [h1s0]
      ring
    rw [htx, mul_div_cancel_right₀ s hx0]

/-- Total nonzero cyclotomic orbit mass equals `|G| - 1` (`s = -1` is the unique `u = 0` root). -/
theorem sum_erase_zero_pairOrbitProfile {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {G : Finset F} {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hG : ∀ x, x ∈ G ↔ x ^ n = 1) :
    ∑ u ∈ (Finset.univ : Finset F).erase 0, pairOrbitProfile G n u = G.card - 1 := by
  have htot : ∑ u : F, pairOrbitProfile G n u = G.card :=
    (Finset.card_eq_sum_card_fiberwise
      (f := fun s : F => (1 + s) ^ n) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hm1 : (-1 : F) ∈ G := (hG (-1)).mpr ((heven.neg_pow 1).trans (one_pow n))
  have hz0 : pairOrbitProfile G n 0 = 1 := by
    have hfilt : G.filter (fun s => (1 + s) ^ n = 0) = {-1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton, pow_eq_zero_iff hn.ne']
      constructor
      · rintro ⟨_, hs0⟩
        linear_combination hs0
      · rintro rfl
        exact ⟨hm1, by ring⟩
    unfold pairOrbitProfile
    rw [hfilt, Finset.card_singleton]
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset F)
    (fun u => pairOrbitProfile G n u) (Finset.mem_univ 0)).symm
  rw [htot, hz0] at hsplit
  omega

/-- **General cyclotomic leakage and occupied-class lower bound from any per-class cap `M`.** -/
theorem cyclotomic_leakage_and_classes_of_cap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {G : Finset F} {n M : ℕ} (hn : 0 < n) (heven : Even n)
    (hG : ∀ x, x ∈ G ↔ x ^ n = 1)
    (hcap : ∀ u : F, u ≠ 0 → pairOrbitProfile G n u ≤ M) :
    (∀ u : F, u ≠ 0 → G.card - 1 - M ≤ (G.card - 1) - pairOrbitProfile G n u) ∧
      G.card - 1 ≤ M * (occupiedPairOrbits G n).card := by
  refine ⟨fun u hu => ?_, ?_⟩
  · have h := hcap u hu
    omega
  · rw [← sum_erase_zero_pairOrbitProfile hn heven hG]
    have hsupp : ∑ u ∈ (Finset.univ : Finset F).erase 0, pairOrbitProfile G n u =
        ∑ u ∈ occupiedPairOrbits G n, pairOrbitProfile G n u := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) (fun u hu hnot => ?_)).symm
      have hle : pairOrbitProfile G n u ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hnot (Finset.mem_filter.mpr ⟨hu, hpos⟩)
      exact Nat.eq_zero_of_le_zero hle
    rw [hsupp]
    calc ∑ u ∈ occupiedPairOrbits G n, pairOrbitProfile G n u
        ≤ ∑ _u ∈ occupiedPairOrbits G n, M := Finset.sum_le_sum (fun u hu =>
          hcap u (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1)
      _ = M * (occupiedPairOrbits G n).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Unconditional `3,143,679` cyclotomic orbit cap at `n = 2^30` (`p > 2^40`).** -/
theorem production_pairOrbitProfile_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [CharP F p] (hp : p.Prime) (hbig : 2 ^ 40 < p)
    {G : Finset F} (hG : ∀ x, x ∈ G ↔ x ^ (2 ^ 30 : ℕ) = 1)
    {u : F} (hu : u ≠ 0) :
    pairOrbitProfile G (2 ^ 30) u ≤ 3143679 := by
  set Su := G.filter (fun s => (1 + s) ^ (2 ^ 30 : ℕ) = u)
  change Su.card ≤ 3143679
  by_cases hne : Su.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀u : (1 + s₀) ^ (2 ^ 30 : ℕ) = u := (Finset.mem_filter.mp hs₀).2
    set c : F := 1 + s₀
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : (2 ^ 30 : ℕ) ≠ 0)] at hs₀u
      exact hu hs₀u.symm
    have hcap := production_graph_graded hp hbig
      (I := Su) (x := fun i => i.val) (y := fun i => (1 + i.val) / c)
      Subtype.val_injective
      (fun i => (hG i.val).mp (Finset.mem_filter.mp i.property).1)
      (fun i => by
        rw [div_pow, (Finset.mem_filter.mp i.property).2]
        dsimp only [c]
        rw [hs₀u, div_self hu])
      (a := 1) (b := 1) (c := 0) (d := c)
      (by simp [hc0]) (Or.inl one_ne_zero) (Or.inl one_ne_zero)
      (fun i => by
        rw [zero_mul, zero_add, one_mul, div_mul_cancel₀ _ hc0, add_comm])
    simpa only [Fintype.card_coe] using hcap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    decide

/-- **Unconditional resolution of `_BGKCyclotomicIntersectionIntegralityAudit`'s single-class
concentration model at `n = 2^30` (`p > 2^40`, including both `P₁` and `P₂`):**
* Every nonzero cyclotomic class `u ≠ 0` satisfies
  `135135 * pairOrbitProfile G (2^30) u < 126871 * 2^30` (`320×` below the primitive ceiling);
* Every class leaks at least `1,070,598,144 > 16 * 65,663,244` units outside itself;
* At least `342` distinct nonzero cyclotomic classes are occupied in `1 + G`. -/
theorem production_cyclotomic_dispersion_unconditional {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p : ℕ} [CharP F p] (hp : p.Prime) (hbig : 2 ^ 40 < p)
    {G : Finset F} (hcard : G.card = 2 ^ 30)
    (hG : ∀ x, x ∈ G ↔ x ^ (2 ^ 30 : ℕ) = 1) :
    (∀ u : F, u ≠ 0 → 135135 * pairOrbitProfile G (2 ^ 30) u < 126871 * 2 ^ 30) ∧
      (∀ u : F, u ≠ 0 →
        1070598144 ≤ (2 ^ 30 - 1) - pairOrbitProfile G (2 ^ 30) u ∧
          16 * 65663244 < (2 ^ 30 - 1) - pairOrbitProfile G (2 ^ 30) u) ∧
      342 ≤ (occupiedPairOrbits G (2 ^ 30)).card := by
  have hn : 0 < (2 ^ 30 : ℕ) := by decide
  have heven : Even (2 ^ 30 : ℕ) := by decide
  have hcap : ∀ u : F, u ≠ 0 → pairOrbitProfile G (2 ^ 30) u ≤ 3143679 :=
    fun u hu => production_pairOrbitProfile_le hp hbig hG hu
  obtain ⟨hleak, hocc⟩ := cyclotomic_leakage_and_classes_of_cap hn heven hG hcap
  rw [hcard] at hleak hocc
  refine ⟨fun u hu => ?_, fun u hu => ?_, by omega⟩
  · have h := hcap u hu
    omega
  · have h := hcap u hu
    exact ⟨by omega, by omega⟩

private theorem roots_card_eq_of_orderOf {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 0 < n) {g : F} (hord : orderOf g = n) :
    (Finset.univ.filter (fun x : F => x ^ n = 1)).card = n := by
  set G := Finset.univ.filter (fun x : F => x ^ n = 1)
  have hge : n ≤ G.card := by
    let S := (Finset.range n).image (fun k => g ^ k)
    have hinj : Set.InjOn (fun k : ℕ => g ^ k) (Finset.range n : Set ℕ) := by
      intro i hi j hj heq
      have hi' : i ∈ Set.Iio (orderOf g) := by
        rw [hord]; exact Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' : j ∈ Set.Iio (orderOf g) := by
        rw [hord]; exact Finset.mem_range.mp (Finset.mem_coe.mp hj)
      exact pow_injOn_Iio_orderOf hi' hj' heq
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hSsub : S ⊆ G := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    rw [← hScard]
    exact Finset.card_le_card hSsub
  have hle : G.card ≤ n := by
    set P : Polynomial F := Polynomial.X ^ n - 1
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
    have hPdeg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C _
    by_contra hgt
    push Not at hgt
    refine hP0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P G ?_ (hPdeg ▸ hgt))
    intro x hx
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      (Finset.mem_filter.mp hx).2, sub_self]
  exact le_antisymm hle hge

local instance : Fact ArkLib.ProximityGap.PrizeShapePrimeP30.P.Prime :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30.prime_P⟩

local instance : Fact ArkLib.ProximityGap.PrizeShapePrimeP30Second.P.Prime :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30Second.prime_P⟩

/-- **Concrete instantiation at both certified production primes `P₁` and `P₂`.** -/
theorem designatedPrimes_cyclotomic_dispersion :
    let P₁ := ArkLib.ProximityGap.PrizeShapePrimeP30.P
    let P₂ := ArkLib.ProximityGap.PrizeShapePrimeP30Second.P
    let G₁ := (Finset.univ : Finset (ZMod P₁)).filter (fun x => x ^ (2 ^ 30 : ℕ) = 1)
    let G₂ := (Finset.univ : Finset (ZMod P₂)).filter (fun x => x ^ (2 ^ 30 : ℕ) = 1)
    342 ≤ (occupiedPairOrbits G₁ (2 ^ 30)).card ∧
      342 ≤ (occupiedPairOrbits G₂ (2 ^ 30)).card := by
  dsimp only
  have hc1 := roots_card_eq_of_orderOf (by decide) ArkLib.ProximityGap.PrizeShapePrimeP30.orderOf_g
  have hc2 := roots_card_eq_of_orderOf (by decide)
    ArkLib.ProximityGap.PrizeShapePrimeP30Second.orderOf_g
  refine ⟨?_, ?_⟩
  · exact (production_cyclotomic_dispersion_unconditional
      ArkLib.ProximityGap.PrizeShapePrimeP30.prime_P
      (by unfold ArkLib.ProximityGap.PrizeShapePrimeP30.P; decide)
      hc1 (fun x => by simp)).2.2
  · exact (production_cyclotomic_dispersion_unconditional
      ArkLib.ProximityGap.PrizeShapePrimeP30Second.prime_P
      (by unfold ArkLib.ProximityGap.PrizeShapePrimeP30Second.P; decide)
      hc2 (fun x => by simp)).2.2

/-! ## §2. Exact orbit-class subset-sum variance identity and depth-7 (`126871`) equivalence -/

/-- Number of `r`-subsets of `G` summing to `y`. -/
def subsetSumCount {F : Type*} [AddCommMonoid F] [DecidableEq F]
    (G : Finset F) (r : ℕ) (y : F) : ℕ :=
  ((G.powersetCard r).filter (fun S => ∑ x ∈ S, x = y)).card

/-- Orbit-class mass `S_u`: number of `r`-subsets `S ⊆ G` with `(∑_{x ∈ S} x)^n = u`. -/
def subsetOrbitMass {F : Type*} [CommRing F] [DecidableEq F]
    (G : Finset F) (n r : ℕ) (u : F) : ℕ :=
  ((G.powersetCard r).filter (fun S => (∑ x ∈ S, x) ^ n = u)).card

/-- Fourier transform of the `r`-subset sum distribution of `G` at frequency `b`. -/
noncomputable def subsetFourier {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (G : Finset F) (r : ℕ) (b : F) : ℂ :=
  ∑ S ∈ G.powersetCard r, ψ (b * ∑ x ∈ S, x)

/-- Ordered-injective depth-`r` Fourier transform `r! * subsetFourier ψ G r b`
(`= injectiveD7` at `r = 7`). -/
noncomputable def injectivePeriod {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (G : Finset F) (r : ℕ) (b : F) : ℂ :=
  (r.factorial : ℂ) * subsetFourier ψ G r b

private theorem subsetSumCount_mul_unit {F : Type*} [Field F] [DecidableEq F]
    {G : Finset F} {n : ℕ} (hn : 0 < n) (hG : ∀ x, x ∈ G ↔ x ^ n = 1)
    (r : ℕ) {c : F} (hcG : c ∈ G) (y : F) :
    subsetSumCount G r (c * y) = subsetSumCount G r y := by
  have hc1 : c ^ n = 1 := (hG c).mp hcG
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hc1
    exact zero_ne_one hc1
  have hcinvG : c⁻¹ ∈ G := (hG c⁻¹).mpr (by rw [inv_pow, hc1, inv_one])
  have hcinv0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hmulG : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G := fun a ha b hb =>
    (hG (a * b)).mpr (by rw [mul_pow, (hG a).mp ha, (hG b).mp hb, one_mul])
  unfold subsetSumCount
  refine Finset.card_nbij' (fun S => S.image (fun x => c⁻¹ * x))
    (fun S => S.image (fun x => c * x)) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSpow, hSsum⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSG, hScard⟩ := Finset.mem_powersetCard.mp hSpow
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
      exact hmulG c⁻¹ hcinvG x (hSG hxS)
    · rw [Finset.card_image_of_injective S (fun _ _ h => mul_left_cancel₀ hcinv0 h), hScard]
    · rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hcinv0 h), ← Finset.mul_sum,
        hSsum, inv_mul_cancel_left₀ hc0]
  · intro S hS
    obtain ⟨hSpow, hSsum⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSG, hScard⟩ := Finset.mem_powersetCard.mp hSpow
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
      exact hmulG c hcG x (hSG hxS)
    · rw [Finset.card_image_of_injective S (fun _ _ h => mul_left_cancel₀ hc0 h), hScard]
    · rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hc0 h), ← Finset.mul_sum, hSsum]
  · intro S _
    dsimp only
    rw [Finset.image_image]
    ext x
    simp only [Finset.mem_image, Function.comp_apply, mul_inv_cancel_left₀ hc0, exists_eq_right]
  · intro S _
    dsimp only
    rw [Finset.image_image]
    ext x
    simp only [Finset.mem_image, Function.comp_apply, inv_mul_cancel_left₀ hc0, exists_eq_right]

/-- **Quotient-free orbit-class subset-sum square identity
(`n * ∑_y a_y^2 = n * S_0^2 + ∑_{u ≠ 0} S_u^2`), together with exact divisibility `|G| ∣ S_u`
for every nonzero orbit `u ≠ 0`.** -/
theorem card_mul_sum_subsetSumCount_sq_eq_orbitMass {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {G : Finset F} {n : ℕ} (hn : 0 < n)
    (hG : ∀ x, x ∈ G ↔ x ^ n = 1) (r : ℕ) :
    (∀ u : F, u ≠ 0 → G.card ∣ subsetOrbitMass G n r u) ∧
      G.card * ∑ y : F, (subsetSumCount G r y) ^ 2 =
        G.card * (subsetOrbitMass G n r 0) ^ 2 +
          ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n r u) ^ 2 := by
  have hz0_eq : subsetOrbitMass G n r 0 = subsetSumCount G r 0 := by
    unfold subsetOrbitMass subsetSumCount
    congr 1
    refine Finset.filter_congr (fun S _ => pow_eq_zero_iff hn.ne')
  have hfiber : ∀ u : F, u ≠ 0 →
      (G.card ∣ subsetOrbitMass G n r u) ∧
        G.card * ∑ y ∈ ((Finset.univ : Finset F).erase 0).filter (fun y => y ^ n = u),
            (subsetSumCount G r y) ^ 2 =
          (subsetOrbitMass G n r u) ^ 2 := by
    intro u hu0
    set Fu := ((Finset.univ : Finset F).erase 0).filter (fun y => y ^ n = u)
    have hmass_Fu : subsetOrbitMass G n r u = ∑ y ∈ Fu, subsetSumCount G r y := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (G.powersetCard r).filter (fun S => (∑ x ∈ S, x) ^ n = u))
        (f := fun S : Finset F => ∑ x ∈ S, x) (t := Fu)
        (fun S hS => by
          have hpow := (Finset.mem_filter.mp hS).2
          have hnz : ∑ x ∈ S, x ≠ 0 := by
            intro hz
            rw [hz, zero_pow hn.ne'] at hpow
            exact hu0 hpow.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩, hpow⟩)
      unfold subsetOrbitMass
      rw [hpart]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hyu : y ^ n = u := (Finset.mem_filter.mp hy).2
      unfold subsetSumCount
      congr 1
      ext S
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hyu⟩, h.2⟩⟩
    by_cases hex : ∃ y₀ ∈ Fu, 0 < subsetSumCount G r y₀
    · obtain ⟨y₀, hy₀Fu, _⟩ := hex
      obtain ⟨hy₀E, hy₀u⟩ := Finset.mem_filter.mp hy₀Fu
      have hy₀0 : y₀ ≠ 0 := (Finset.mem_erase.mp hy₀E).1
      have hFu_eq : Fu = G.image (fun c => c * y₀) := by
        ext y
        simp only [Fu, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_image]
        constructor
        · rintro ⟨_, hyu⟩
          refine ⟨y / y₀, (hG _).mpr ?_, div_mul_cancel₀ y hy₀0⟩
          rw [div_pow, hyu, ← hy₀u, div_self (pow_ne_zero n hy₀0)]
        · rintro ⟨c, hcG, rfl⟩
          have hc1 := (hG c).mp hcG
          have hc0 : c ≠ 0 := by
            rintro rfl
            rw [zero_pow hn.ne'] at hc1
            exact zero_ne_one hc1
          exact ⟨mul_ne_zero hc0 hy₀0, by rw [mul_pow, hc1, one_mul, hy₀u]⟩
      have hFu_card : Fu.card = G.card := by
        rw [hFu_eq, Finset.card_image_of_injective G (fun _ _ h => mul_right_cancel₀ hy₀0 h)]
      have hconst : ∀ y ∈ Fu, subsetSumCount G r y = subsetSumCount G r y₀ := by
        intro y hy
        rw [hFu_eq] at hy
        obtain ⟨c, hcG, rfl⟩ := Finset.mem_image.mp hy
        exact subsetSumCount_mul_unit hn hG r hcG y₀
      have hconst_sq : ∀ y ∈ Fu, (subsetSumCount G r y) ^ 2 = (subsetSumCount G r y₀) ^ 2 :=
        fun y hy => by rw [hconst y hy]
      have hm_eq : subsetOrbitMass G n r u = G.card * subsetSumCount G r y₀ := by
        rw [hmass_Fu, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hFu_card]
      refine ⟨⟨subsetSumCount G r y₀, hm_eq⟩, ?_⟩
      rw [hm_eq, Finset.sum_congr rfl hconst_sq, Finset.sum_const, smul_eq_mul, hFu_card]
      ring
    · push Not at hex
      have hzero : ∀ y ∈ Fu, subsetSumCount G r y = 0 :=
        fun y hy => Nat.eq_zero_of_le_zero (hex y hy)
      have hm0 : subsetOrbitMass G n r u = 0 := by
        rw [hmass_Fu]
        exact Finset.sum_eq_zero hzero
      refine ⟨⟨0, by rw [hm0, mul_zero]⟩, ?_⟩
      have hsq0 : ∑ y ∈ Fu, (subsetSumCount G r y) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun y hy => by rw [hzero y hy, zero_pow two_ne_zero])
      rw [hm0, hsq0, mul_zero, zero_pow two_ne_zero]
  refine ⟨fun u hu => (hfiber u hu).1, ?_⟩
  rw [← Finset.add_sum_erase (Finset.univ : Finset F)
    (fun y => (subsetSumCount G r y) ^ 2) (Finset.mem_univ 0),
    Nat.mul_add, hz0_eq]
  congr 1
  have hpart_y := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset F).erase 0) (t := (Finset.univ : Finset F).erase 0)
    (g := fun y : F => y ^ n)
    (f := fun y : F => (subsetSumCount G r y) ^ 2)
    (fun y hy => Finset.mem_erase.mpr
      ⟨pow_ne_zero n (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩)).symm
  rw [hpart_y, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u hu => (hfiber u (Finset.mem_erase.mp hu).1).2)

/-- **Exact DC-subtracted Parseval identity for `injectivePeriod ψ G r` in orbit-class
coordinates `(S_0, (S_u)_{u ≠ 0})`.** -/
theorem card_mul_nonzero_injectivePeriod_eq_orbitMass {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {G : Finset F} {n : ℕ} (hn : 0 < n) (hG : ∀ x, x ∈ G ↔ x ^ n = 1) (r : ℕ) :
    (G.card : ℝ) * ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖injectivePeriod ψ G r b‖ ^ 2 =
      (r.factorial : ℝ) ^ 2 *
        ((Fintype.card F : ℝ) *
          ((G.card : ℝ) * (subsetOrbitMass G n r 0 : ℝ) ^ 2 +
            ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n r u : ℝ) ^ 2) -
          (G.card : ℝ) * (G.card.choose r : ℝ) ^ 2) := by
  classical
  have hchar : 0 < ringChar F := by
    have := ringChar.charP F
    exact Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite F (ringChar F))
  have hconj : ∀ a : F, (starRingEnd ℂ) (ψ a) = ψ (-a) := by
    intro a
    rw [AddChar.starComp_apply hchar, AddChar.inv_apply]
  have hcoll : ∑ y : F, (subsetSumCount G r y) ^ 2 =
      ∑ S ∈ G.powersetCard r, ∑ T ∈ G.powersetCard r,
        if ∑ x ∈ S, x = ∑ x ∈ T, x then 1 else 0 := by
    have hfib : ∀ S ∈ G.powersetCard r,
        (∑ T ∈ G.powersetCard r, if ∑ x ∈ S, x = ∑ x ∈ T, x then 1 else 0) =
          subsetSumCount G r (∑ x ∈ S, x) := by
      intro S _
      unfold subsetSumCount
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      by_cases h : ∑ x ∈ S, x = ∑ x ∈ T, x
      · simp only [h, ↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte]
    rw [Finset.sum_congr rfl hfib,
      ← Finset.sum_fiberwise' (G.powersetCard r) (fun S => ∑ x ∈ S, x)
        (fun y => subsetSumCount G r y)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [subsetSumCount, Finset.sum_const, smul_eq_mul, sq]
  have hcomplex : (∑ b : F, subsetFourier ψ G r b * (starRingEnd ℂ) (subsetFourier ψ G r b)) =
      (Fintype.card F : ℂ) * ∑ y : F, (subsetSumCount G r y : ℂ) ^ 2 := by
    calc ∑ b : F, subsetFourier ψ G r b * (starRingEnd ℂ) (subsetFourier ψ G r b)
        = ∑ b : F, ∑ S ∈ G.powersetCard r, ∑ T ∈ G.powersetCard r,
            ψ (b * (∑ x ∈ S, x - ∑ x ∈ T, x)) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          unfold subsetFourier
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun T _ => ?_))
          rw [hconj, ← AddChar.map_add_eq_mul]
          congr 1
          ring
      _ = ∑ S ∈ G.powersetCard r, ∑ T ∈ G.powersetCard r,
            ∑ b : F, ψ (b * (∑ x ∈ S, x - ∑ x ∈ T, x)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ S ∈ G.powersetCard r, ∑ T ∈ G.powersetCard r,
            (if ∑ x ∈ S, x = ∑ x ∈ T, x then (Fintype.card F : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun T _ => ?_))
          rw [AddChar.sum_mulShift (∑ x ∈ S, x - ∑ x ∈ T, x) hψ]
          by_cases h : ∑ x ∈ S, x = ∑ x ∈ T, x <;> simp [h, sub_eq_zero]
      _ = (Fintype.card F : ℂ) *
            ((∑ S ∈ G.powersetCard r, ∑ T ∈ G.powersetCard r,
              if ∑ x ∈ S, x = ∑ x ∈ T, x then 1 else 0 : ℕ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun T _ => ?_)
          by_cases h : ∑ x ∈ S, x = ∑ x ∈ T, x <;> simp [h]
      _ = (Fintype.card F : ℂ) * ∑ y : F, (subsetSumCount G r y : ℂ) ^ 2 := by
          rw [← hcoll]
          push_cast
          rfl
  have hnorm_each : ∀ b : F, ((‖subsetFourier ψ G r b‖ ^ 2 : ℝ) : ℂ) =
      subsetFourier ψ G r b * (starRingEnd ℂ) (subsetFourier ψ G r b) := by
    intro b
    rw [RCLike.mul_conj]
    norm_cast
  have hfull_C : ((∑ b : F, ‖subsetFourier ψ G r b‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card F : ℝ) * ∑ y : F, (subsetSumCount G r y : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun b _ => hnorm_each b), hcomplex]
    push_cast
    ring
  have hfull : ∑ b : F, ‖subsetFourier ψ G r b‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ y : F, (subsetSumCount G r y : ℝ) ^ 2 := by
    exact_mod_cast hfull_C
  have hdc : ‖subsetFourier ψ G r 0‖ ^ 2 = (G.card.choose r : ℝ) ^ 2 := by
    have hz0 : subsetFourier ψ G r 0 = (G.card.choose r : ℂ) := by
      unfold subsetFourier
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_powersetCard,
        nsmul_eq_mul, mul_one]
    rw [hz0, show (G.card.choose r : ℂ) = (((G.card.choose r : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset F)
    (fun b => ‖subsetFourier ψ G r b‖ ^ 2) (Finset.mem_univ 0)).symm
  have hsub : ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖subsetFourier ψ G r b‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ y : F, (subsetSumCount G r y : ℝ) ^ 2 -
        (G.card.choose r : ℝ) ^ 2 := by linarith
  have hinj : ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖injectivePeriod ψ G r b‖ ^ 2 =
      (r.factorial : ℝ) ^ 2 *
        ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖subsetFourier ψ G r b‖ ^ 2 := by
    unfold injectivePeriod
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [norm_mul, mul_pow, Complex.norm_natCast]
  have horbR : (G.card : ℝ) * ∑ y : F, (subsetSumCount G r y : ℝ) ^ 2 =
      (G.card : ℝ) * (subsetOrbitMass G n r 0 : ℝ) ^ 2 +
        ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n r u : ℝ) ^ 2 := by
    have horb := (card_mul_sum_subsetSumCount_sq_eq_orbitMass hn hG r).2
    have horb' : ((G.card * ∑ y : F, (subsetSumCount G r y) ^ 2 : ℕ) : ℝ) =
        ((G.card * (subsetOrbitMass G n r 0) ^ 2 +
          ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n r u) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast horb
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_add] using horb'
  rw [hinj, hsub]
  calc (G.card : ℝ) * ((r.factorial : ℝ) ^ 2 *
          ((Fintype.card F : ℝ) * ∑ y : F, (subsetSumCount G r y : ℝ) ^ 2 -
            (G.card.choose r : ℝ) ^ 2))
      = (r.factorial : ℝ) ^ 2 *
          ((Fintype.card F : ℝ) * ((G.card : ℝ) * ∑ y : F, (subsetSumCount G r y : ℝ) ^ 2) -
            (G.card : ℝ) * (G.card.choose r : ℝ) ^ 2) := by ring
    _ = (r.factorial : ℝ) ^ 2 *
          ((Fintype.card F : ℝ) *
            ((G.card : ℝ) * (subsetOrbitMass G n r 0 : ℝ) ^ 2 +
              ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n r u : ℝ) ^ 2) -
            (G.card : ℝ) * (G.card.choose r : ℝ) ^ 2) := by rw [horbR]

/-- **Exact equivalence of the depth-7 `126871` injective Fourier target with the cyclotomic
orbit-class quadratic inequality on `(S_0, (S_u)_{u ≠ 0})`.** -/
theorem depthSeven_126871_iff_orbitMass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {G : Finset F} {n : ℕ}
    (hn : 0 < n) (hne : G.Nonempty) (hG : ∀ x, x ∈ G ↔ x ^ n = 1) :
    (∑ b ∈ (Finset.univ : Finset F).erase 0, ‖injectivePeriod ψ G 7 b‖ ^ 2 ≤
        126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 7) ↔
      (Nat.factorial 7 : ℝ) ^ 2 *
          ((Fintype.card F : ℝ) *
            ((G.card : ℝ) * (subsetOrbitMass G n 7 0 : ℝ) ^ 2 +
              ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n 7 u : ℝ) ^ 2) -
            (G.card : ℝ) * (G.card.choose 7 : ℝ) ^ 2) ≤
        126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 8 := by
  have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hid := card_mul_nonzero_injectivePeriod_eq_orbitMass hψ hn hG 7
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hGpos.le
    rw [hid] at hmul
    calc (Nat.factorial 7 : ℝ) ^ 2 *
            ((Fintype.card F : ℝ) *
              ((G.card : ℝ) * (subsetOrbitMass G n 7 0 : ℝ) ^ 2 +
                ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n 7 u : ℝ) ^ 2) -
              (G.card : ℝ) * (G.card.choose 7 : ℝ) ^ 2)
        ≤ (G.card : ℝ) * (126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 7) := hmul
      _ = 126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 8 := by ring
  · intro h
    have hmul : (G.card : ℝ) *
        ∑ b ∈ (Finset.univ : Finset F).erase 0, ‖injectivePeriod ψ G 7 b‖ ^ 2 ≤
        (G.card : ℝ) * (126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 7) := by
      rw [hid]
      calc (Nat.factorial 7 : ℝ) ^ 2 *
              ((Fintype.card F : ℝ) *
                ((G.card : ℝ) * (subsetOrbitMass G n 7 0 : ℝ) ^ 2 +
                  ∑ u ∈ (Finset.univ : Finset F).erase 0, (subsetOrbitMass G n 7 u : ℝ) ^ 2) -
                (G.card : ℝ) * (G.card.choose 7 : ℝ) ^ 2)
          ≤ 126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 8 := h
        _ = (G.card : ℝ) * (126871 * (Fintype.card F : ℝ) * (G.card : ℝ) ^ 7) := by ring
    exact le_of_mul_le_mul_left hmul hGpos

/-! ## §3. Combinatorial telescoping proof of character-space Newton–Girard -/

private theorem sum_range_telescope {G : Type*} [AddCommGroup G] (f : ℕ → G) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- **Character-space Newton–Girard identity for `subsetFourier` (elementary telescoping proof):**
For every finite set `G ⊆ F`, every `r ≥ 1`, and every frequency `b ∈ F`,
`r * subsetFourier ψ G r b` equals
`∑_{j < r} (-1)^j * eta ψ G ((j + 1) * b) * subsetFourier ψ G (r - 1 - j) b`. -/
theorem subsetFourier_newton_girard {F : Type*} [Field F] [DecidableEq F]
    (ψ : AddChar F ℂ) (G : Finset F) {r : ℕ} (hr : 1 ≤ r) (b : F) :
    (r : ℂ) * subsetFourier ψ G r b =
      ∑ j ∈ Finset.range r,
        (-1 : ℂ) ^ j * eta ψ G (((j + 1 : ℕ) : F) * b) *
          subsetFourier ψ G (r - 1 - j) b := by
  let fresh (j : ℕ) : ℂ :=
    ∑ x ∈ G, ∑ T ∈ (G.powersetCard (r - 1 - j)).filter (fun T => x ∉ T),
      ψ (b * (((j + 1 : ℕ) : F) * x + ∑ y ∈ T, y))
  let memJ (j : ℕ) : ℂ :=
    ∑ x ∈ G, ∑ T ∈ (G.powersetCard (r - 1 - j)).filter (fun T => x ∈ T),
      ψ (b * (((j + 1 : ℕ) : F) * x + ∑ y ∈ T, y))
  have hsplit_prod : ∀ j : ℕ,
      eta ψ G (((j + 1 : ℕ) : F) * b) * subsetFourier ψ G (r - 1 - j) b =
        fresh j + memJ j := by
    intro j
    unfold ArkLib.ProximityGap.SubgroupGaussSumSecondMoment.eta subsetFourier
    rw [Finset.sum_mul_sum]
    have hpt : ∀ x ∈ G,
        (∑ T ∈ G.powersetCard (r - 1 - j),
          ψ ((((j + 1 : ℕ) : F) * b) * x) * ψ (b * ∑ y ∈ T, y)) =
        (∑ T ∈ (G.powersetCard (r - 1 - j)).filter (fun T => x ∉ T),
          ψ (b * (((j + 1 : ℕ) : F) * x + ∑ y ∈ T, y))) +
        (∑ T ∈ (G.powersetCard (r - 1 - j)).filter (fun T => x ∈ T),
          ψ (b * (((j + 1 : ℕ) : F) * x + ∑ y ∈ T, y))) := by
      intro x _
      have hterm : ∀ T ∈ G.powersetCard (r - 1 - j),
          ψ ((((j + 1 : ℕ) : F) * b) * x) * ψ (b * ∑ y ∈ T, y) =
            ψ (b * (((j + 1 : ℕ) : F) * x + ∑ y ∈ T, y)) := by
        intro T _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_add_sum_filter_not
        (G.powersetCard (r - 1 - j)) (fun T => x ∈ T)
        (fun T => ψ (b * (((j + 1 : ℕ) : F) * x + ∑ y ∈ T, y)))]
      exact add_comm _ _
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have hmem_succ : ∀ j : ℕ, j + 1 < r → memJ j = fresh (j + 1) := by
    intro j hj
    dsimp only [memJ, fresh]
    refine Finset.sum_congr rfl (fun x hxG => ?_)
    refine Finset.sum_nbij' (fun T => T.erase x) (fun U => insert x U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTpow, hxT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTG, hTcard⟩ := Finset.mem_powersetCard.mp hTpow
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.notMem_erase x T⟩
      · exact (Finset.erase_subset x T).trans hTG
      · rw [Finset.card_erase_of_mem hxT]
        omega
    · intro U hU
      obtain ⟨hUpow, hxU⟩ := Finset.mem_filter.mp hU
      obtain ⟨hUG, hUcard⟩ := Finset.mem_powersetCard.mp hUpow
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hxG, hUG⟩, ?_⟩,
          Finset.mem_insert_self x U⟩
      rw [Finset.card_insert_of_notMem hxU]
      omega
    · intro T hT
      exact Finset.insert_erase (Finset.mem_filter.mp hT).2
    · intro U hU
      exact Finset.erase_insert (Finset.mem_filter.mp hU).2
    · intro T hT
      have hxT := (Finset.mem_filter.mp hT).2
      congr 1
      rw [← Finset.add_sum_erase T (fun y => y) hxT]
      push_cast
      ring
  have hmem_last : memJ (r - 1) = 0 := by
    dsimp only [memJ]
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun T hT => ?_))
    obtain ⟨hTpow, hxT⟩ := Finset.mem_filter.mp hT
    have hcard0 : T.card = 0 := by
      have := (Finset.mem_powersetCard.mp hTpow).2
      omega
    rw [Finset.card_eq_zero.mp hcard0] at hxT
    exact absurd hxT (Finset.notMem_empty x)
  have hfresh_zero : fresh 0 = (r : ℂ) * subsetFourier ψ G r b := by
    dsimp only [fresh]
    have hbij_S : ∀ x ∈ G,
        (∑ U ∈ (G.powersetCard (r - 1 - 0)).filter (fun U => x ∉ U),
          ψ (b * (((0 + 1 : ℕ) : F) * x + ∑ y ∈ U, y))) =
        ∑ S ∈ (G.powersetCard r).filter (fun S => x ∈ S),
          ψ (b * ∑ y ∈ S, y) := by
      intro x hxG
      refine Finset.sum_nbij' (fun U => insert x U) (fun S => S.erase x) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        obtain ⟨hUpow, hxU⟩ := Finset.mem_filter.mp hU
        obtain ⟨hUG, hUcard⟩ := Finset.mem_powersetCard.mp hUpow
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hxG, hUG⟩, ?_⟩,
            Finset.mem_insert_self x U⟩
        rw [Finset.card_insert_of_notMem hxU]
        omega
      · intro S hS
        obtain ⟨hSpow, hxS⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSG, hScard⟩ := Finset.mem_powersetCard.mp hSpow
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset x S).trans hSG, ?_⟩,
            Finset.notMem_erase x S⟩
        rw [Finset.card_erase_of_mem hxS]
        omega
      · intro U hU
        exact Finset.erase_insert (Finset.mem_filter.mp hU).2
      · intro S hS
        exact Finset.insert_erase (Finset.mem_filter.mp hS).2
      · intro U hU
        have hxU := (Finset.mem_filter.mp hU).2
        congr 1
        rw [Finset.sum_insert hxU]
        push_cast
        ring
    rw [Finset.sum_congr rfl hbij_S]
    calc ∑ x ∈ G, ∑ S ∈ (G.powersetCard r).filter (fun S => x ∈ S), ψ (b * ∑ y ∈ S, y)
        = ∑ x ∈ G, ∑ S ∈ G.powersetCard r,
            if x ∈ S then ψ (b * ∑ y ∈ S, y) else 0 :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_filter _ _)
      _ = ∑ S ∈ G.powersetCard r, ∑ x ∈ G,
            if x ∈ S then ψ (b * ∑ y ∈ S, y) else 0 := Finset.sum_comm
      _ = ∑ S ∈ G.powersetCard r, (r : ℂ) * ψ (b * ∑ y ∈ S, y) := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          obtain ⟨hSG, hScard⟩ := Finset.mem_powersetCard.mp hS
          have hfilt_eq : G.filter (fun x => x ∈ S) = S := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hSG h, h⟩⟩
          rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, hScard, nsmul_eq_mul]
      _ = (r : ℂ) * subsetFourier ψ G r b := by
          unfold subsetFourier
          rw [Finset.mul_sum]
  let g (k : ℕ) : ℂ := (-1 : ℂ) ^ k * fresh k
  have hr_eq : r = (r - 1) + 1 := by omega
  conv_rhs => rw [show Finset.range r = Finset.range ((r - 1) + 1) from
    congrArg Finset.range hr_eq, Finset.sum_range_succ]
  have hstep : ∀ j ∈ Finset.range (r - 1),
      (-1 : ℂ) ^ j * eta ψ G (((j + 1 : ℕ) : F) * b) * subsetFourier ψ G (r - 1 - j) b =
        g j - g (j + 1) := by
    intro j hj
    have hj_lt : j + 1 < r := by have := Finset.mem_range.mp hj; omega
    rw [mul_assoc, hsplit_prod j, hmem_succ j hj_lt]
    dsimp only [g]
    rw [pow_succ]
    ring
  have hlast : (-1 : ℂ) ^ (r - 1) * eta ψ G (((r - 1 + 1 : ℕ) : F) * b) *
      subsetFourier ψ G (r - 1 - (r - 1)) b = g (r - 1) := by
    rw [mul_assoc, hsplit_prod (r - 1), hmem_last, add_zero]
  rw [Finset.sum_congr rfl hstep, sum_range_telescope g (r - 1), hlast, sub_add_cancel]
  dsimp only [g]
  rw [pow_zero, one_mul, hfresh_zero]

/-- **Ordered-injective Newton–Girard decomposition:**
`injectivePeriod ψ G r b` equals
`(r - 1)! * ∑_{j < r} (-1)^j * eta ψ G ((j + 1) * b) * subsetFourier ψ G (r - 1 - j) b`. -/
theorem injectivePeriod_newton_girard {F : Type*} [Field F] [DecidableEq F]
    (ψ : AddChar F ℂ) (G : Finset F) {r : ℕ} (hr : 1 ≤ r) (b : F) :
    injectivePeriod ψ G r b =
      ((r - 1).factorial : ℂ) *
        ∑ j ∈ Finset.range r,
          (-1 : ℂ) ^ j * eta ψ G (((j + 1 : ℕ) : F) * b) *
            subsetFourier ψ G (r - 1 - j) b := by
  unfold injectivePeriod
  have hfac : r.factorial = (r - 1).factorial * r := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]
  rw [hfac, Nat.cast_mul, mul_assoc, subsetFourier_newton_girard ψ G hr b]

-- Axiom audit (expected: propext, Classical.choice, Quot.sound only)
#print axioms repCount_eq_pairOrbitProfile
#print axioms sum_erase_zero_pairOrbitProfile
#print axioms cyclotomic_leakage_and_classes_of_cap
#print axioms production_pairOrbitProfile_le
#print axioms production_cyclotomic_dispersion_unconditional
#print axioms designatedPrimes_cyclotomic_dispersion
#print axioms card_mul_sum_subsetSumCount_sq_eq_orbitMass
#print axioms card_mul_nonzero_injectivePeriod_eq_orbitMass
#print axioms depthSeven_126871_iff_orbitMass
#print axioms subsetFourier_newton_girard
#print axioms injectivePeriod_newton_girard

end ArkLib.ProximityGap.Frontier.CarbonBGKM5DepthSevenOrbitAndNewton
