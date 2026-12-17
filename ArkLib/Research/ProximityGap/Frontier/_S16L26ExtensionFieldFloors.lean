/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FieldSizeProjection
import ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverMca
import ArkLib.Research.ProximityGap.Frontier.SponsorPaddedDeepMca
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction
import ArkLib.Research.ProximityGap.Support.BinaryPower

/-! # MCA floors and brackets on finite fields that need not be prime

`SponsorRegimeBracket.mca_floor_of_safe` turns a safe radius into a lower endpoint of the
finite support-rank answer `RankReview.mcaAnswer`, but it is stated over `ZMod p`. Its proof
uses nothing about `ZMod p`: `RankReview.mcaAnswer` and `RankReview.mcaAnswer_correct` are
already stated for an arbitrary finite field. This file states the floor step for any finite
field (`mca_floor_of_safe_field`, `mca_le_of_fail_field`) and recovers the `ZMod p` versions
as instances (`mca_floor_of_safe_zmod`, `mca_le_of_fail_zmod`).

Combined with `FieldSizeProjection.binary_bound` at `b = 128` (the `PositiveJetCoverMca`
exceptional-set count, valid on every finite field of characteristic at least the code
dimension) and the field-generic ceilings `McaPoleFailure.production_all` (rate `1/2`) and
`SponsorPaddedDeepMca.production` (rates `1/4, 1/8, 1/16`), this gives:

* `field_floor`: for every finite field `F` with `limit · 2^128 ≤ |F|` and characteristic at
  least the dimension, and every injective domain `D : Fin (2^30) ↪ F`, any first failing
  MCA error count is at least `PositiveJetCoverMca.safe j + 1`, i.e.
  `334,447,657 / 576,430,942 / 739,320,307 / 847,967,371` in rate order `1/2, 1/4, 1/8, 1/16`.
* `field_bracket`: if moreover `|F| < 2^256` and `D` is smooth, the answer exists and lies in
  `[safe j + 1, PositiveJetCoverMca.ceiling j]`, the ceilings being
  `520,093,680 / 792,723,457 / 926,941,185 / 1,000,341,505`.
* `goldilocks4_bracket`: the instance `F = GaloisField goldilocks 4`,
  `goldilocks = 2^64 - 2^32 + 1`, for every smooth length-`2^30` domain, with `goldilocks4_smooth_domain` showing such a domain
  exists. This is the first MCA bracket above the Johnson count for a field that is not prime.

Field class. The field-size window `limit · 2^128 ≤ |F| < 2^256` is
`[2^254.858…, 2^256)`. No `𝔽_{(3·2^30+1)^e}`, `M31^e`, BabyBear or KoalaBear extension lies in
it (`p0_pow_eight_lt`); Goldilocks⁴ does. Nothing here is a statement about prime fields
beyond what `PositiveJetCoverMca.production` already proves.
-/

set_option autoImplicit false

namespace ProximityGap.S16L26ExtensionFieldFloors

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket McaProjectionProduction
open scoped NNReal ENNReal

/-! ### Task 1: the floor step on an arbitrary finite field -/

section General

variable {F : Type} [Field F] [Fintype F]

/-- A line-MCA error within the tolerance `ε` at `a` errors puts the first failing MCA count
above `a`. The field is any finite field. -/
theorem mca_floor_of_safe_field {I : Type} [Fintype I] [Nonempty I] [SampleableType F]
    (D : I ↪ F) (ε : ℝ≥0) {k a : ℕ} (ha : a ≤ Fintype.card I)
    (hsafe : mcaError (AffineLineGenerator F) (ReedSolomon.code D k)
        ((gridPt (ι := I) a : ℝ≥0) : ℝ) ≤ (ε : ℝ≥0∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.mcaAnswer D ε k = some e) :
    a + 1 ≤ e.val := by
  let z : ℝ≥0 := (a : ℝ≥0) / (Fintype.card I : ℝ≥0)
  have hnr : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  have hz1 : z ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) hnr.le
  have hc := RankReview.mcaAnswer_correct D ε k
  have hpass : z < (e.val : ℝ≥0) / (Fintype.card I : ℝ≥0) := by
    have hcorr := (hc z hz1).mp hsafe
    rwa [he] at hcorr
  have hlt : a < e.val := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hnr).mp hpass
  exact Nat.succ_le_of_lt hlt

/-- A failing line-MCA test at `c` errors makes the MCA answer `some e` with `e ≤ c`, on any
finite field and for any tolerance. -/
theorem mca_le_of_fail_field {I : Type} [Fintype I] [Nonempty I] [SampleableType F]
    (D : I ↪ F) (ε : ℝ≥0) {k c : ℕ} (hc : c ≤ Fintype.card I)
    (hfail : (ε : ℝ≥0∞) <
      mcaError (AffineLineGenerator F) (ReedSolomon.code D k) ((gridPt (ι := I) c : ℝ≥0) : ℝ)) :
    ∃ e : Fin (Fintype.card I + 1), RankReview.mcaAnswer D ε k = some e ∧ e.val ≤ c := by
  let z : ℝ≥0 := (c : ℝ≥0) / (Fintype.card I : ℝ≥0)
  have hnr : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  have hz1 : z ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hc) hnr.le
  have hcorr := RankReview.mcaAnswer_correct D ε k z hz1
  cases ans : RankReview.mcaAnswer D ε k with
  | none =>
    rw [ans] at hcorr
    exact (hfail.not_ge (hcorr.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at hcorr
    have hle : (e.val : ℝ≥0) / (Fintype.card I : ℝ≥0) ≤ z :=
      le_of_not_gt fun h => hfail.not_ge (hcorr.mpr h)
    exact_mod_cast (div_le_div_iff_of_pos_right hnr).mp hle

/-- The floor step in `epsMCA` form, with no sampling instance in the statement. -/
theorem mca_floor_of_eps_field {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ F) (ε : ℝ≥0) {k a : ℕ} (ha : a ≤ Fintype.card I)
    (hsafe : epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) (gridPt (ι := I) a) ≤
      (ε : ℝ≥0∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.mcaAnswer D ε k = some e) :
    a + 1 ≤ e.val := by
  classical
  let : SampleableType F := SampleableType.ofFintype _
  rw [epsMCA_eq_mcaError] at hsafe
  exact mca_floor_of_safe_field D ε ha hsafe he

/-- The failure step in `epsMCA` form, with no sampling instance in the statement. -/
theorem mca_le_of_eps_fail_field {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ F) (ε : ℝ≥0) {k c : ℕ} (hc : c ≤ Fintype.card I)
    (hfail : (ε : ℝ≥0∞) <
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) (gridPt (ι := I) c)) :
    ∃ e : Fin (Fintype.card I + 1), RankReview.mcaAnswer D ε k = some e ∧ e.val ≤ c := by
  classical
  let : SampleableType F := SampleableType.ofFintype _
  rw [epsMCA_eq_mcaError] at hfail
  exact mca_le_of_fail_field D ε hc hfail

end General

/-- The existing `ZMod p` statement is the instance `F = ZMod p`, `ε = 2^-128`. -/
theorem mca_floor_of_safe_zmod {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [Nonempty I]
    [SampleableType (ZMod p)] (D : I ↪ ZMod p) {k a : ℕ} (ha : a ≤ Fintype.card I)
    (hsafe : mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code D k)
        ((gridPt (ι := I) a : ℝ≥0) : ℝ) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e) :
    a + 1 ≤ e.val :=
  mca_floor_of_safe_field D _ ha hsafe he

/-- The general statement and the in-tree `ZMod p` statement have the same conclusion. -/
theorem mca_floor_of_safe_zmod_agrees {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    [Nonempty I] [SampleableType (ZMod p)] (D : I ↪ ZMod p) {k a : ℕ}
    (ha : a ≤ Fintype.card I)
    (hsafe : mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code D k)
        ((gridPt (ι := I) a : ℝ≥0) : ℝ) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e) :
    mca_floor_of_safe_zmod D ha hsafe he = SponsorRegimeBracket.mca_floor_of_safe D ha hsafe he :=
  rfl

/-- The existing `ZMod p` failure step is the instance `F = ZMod p`, `ε = 2^-128`. -/
theorem mca_le_of_fail_zmod {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [Nonempty I]
    [SampleableType (ZMod p)] (D : I ↪ ZMod p) {k c : ℕ} (hc : c ≤ Fintype.card I)
    (hfail : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code D k)
        ((gridPt (ι := I) c : ℝ≥0) : ℝ)) :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e ∧ e.val ≤ c :=
  mca_le_of_fail_field D _ hc hfail

/-! ### Task 2: floors and brackets on every large finite field -/

/-- The floors, in rate order `1/2, 1/4, 1/8, 1/16`. -/
theorem floor_values : (fun j : Fin 4 => PositiveJetCoverMca.safe j + 1) =
    ![334447657, 576430942, 739320307, 847967371] := by
  funext j
  fin_cases j <;> rfl

/-- The ceilings, in rate order `1/2, 1/4, 1/8, 1/16`. -/
theorem ceiling_values : PositiveJetCoverMca.ceiling =
    ![520093680, 792723457, 926941185, 1000341505] := rfl

/-- Every floor lies beyond the Johnson count at length `n = 2^30`: the Johnson agreement
condition `(n - e)^2 > n (k - 1)` fails at the last safe count `e`. -/
theorem floor_beyond_johnson (j : Fin 4) :
    (2 ^ 30 - PositiveJetCoverMca.safe j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) := by
  fin_cases j <;> decide

set_option maxRecDepth 100000 in
/-- The lower field-size bound `limit · 2^128` is at most the BLS12-381 scalar prime and lies
between `2^254.85` and `2^254.86`. -/
theorem limit_window :
    FieldSizeProjection.limit * 2 ^ 128 ≤ BlsScalarSubgroup.P ∧
      2 ^ 5097 ≤ (FieldSizeProjection.limit * 2 ^ 128) ^ 20 ∧
      (FieldSizeProjection.limit * 2 ^ 128) ^ 100 < 2 ^ 25486 := by
  refine ⟨by decide, by decide, by decide⟩

variable {F : Type} [Field F] [Fintype F]

/-- The tolerance bound at the floor radius on any finite field in the window. -/
theorem eps_safe (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : FieldSizeProjection.limit * 2 ^ 128 ≤ Fintype.card F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (PositiveJetCoverMca.safe j)) ≤
        ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  rw [threshold_eq]
  exact FieldSizeProjection.binary_bound D j hchar hlo

/-- The same tolerance bound at every positive interleaving width. -/
theorem eps_safe_width (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : FieldSizeProjection.limit * 2 ^ 128 ≤ Fintype.card F)
    (width : ℕ) [NeZero width] :
    epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (PositiveJetCoverMca.safe j)) ≤
        ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [epsMCA_interleaved_eq]
  exact eps_safe D j hchar hlo

/-- **Floor on every large finite field.** Any first failing MCA count of `RS[F, D, k_j]`
exceeds `PositiveJetCoverMca.safe j`. The domain need only be injective. -/
theorem field_floor (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : FieldSizeProjection.limit * 2 ^ 128 ≤ Fintype.card F)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) = some e) :
    PositiveJetCoverMca.safe j + 1 ≤ e.val :=
  mca_floor_of_eps_field D _ (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (eps_safe D j hchar hlo) he

variable [DecidableEq F]

/-- **Bracket on every finite field with `limit · 2^128 ≤ |F| < 2^256`** of characteristic at
least the dimension, for every smooth domain of length `2^30`. -/
theorem field_bracket (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D] (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : FieldSizeProjection.limit * 2 ^ 128 ≤ Fintype.card F)
    (hhi : Fintype.card F < 2 ^ 256) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      PositiveJetCoverMca.safe j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
  have hfail : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (PositiveJetCoverMca.ceiling j)) := by
    by_cases hj : j = 0
    · subst hj
      have h := McaPoleFailure.production_all D (by simp) hhi 1
      rwa [epsMCA_interleaved_eq] at h
    · have h := SponsorPaddedDeepMca.production D hhi j 1
      rw [epsMCA_interleaved_eq] at h
      have hc : SponsorPaddedDeepMca.ceiling j = PositiveJetCoverMca.ceiling j := by
        fin_cases j
        · exact absurd rfl hj
        all_goals rfl
      rwa [hc] at h
  obtain ⟨e, he, hle⟩ := mca_le_of_eps_fail_field D _
    (by rw [Fintype.card_fin]; fin_cases j <;> decide) hfail
  exact ⟨e, he, field_floor D j hchar hlo he, hle⟩

omit [Fintype F] [DecidableEq F] in
/-- The characteristic hypothesis holds at every rate as soon as `2^29 ≤ ringChar F`. -/
theorem char_of_two_pow (hchar : 2 ^ 29 ≤ ringChar F) (j : Fin 4) :
    prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F := by
  refine le_trans ?_ hchar
  rw [prizeDimension, Fintype.card_fin]
  fin_cases j <;> decide

/-! ### Smooth domains exist whenever `2^30 ∣ |F| - 1` -/

/-- A subgroup of order `2^30` of the unit group, when `2^30` divides `|F| - 1`. -/
theorem exists_subgroup (hdvd : 2 ^ 30 ∣ Fintype.card F - 1) :
    ∃ H : Subgroup Fˣ, Nat.card H = 2 ^ 30 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hcard : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  set m := (Fintype.card F - 1) / 2 ^ 30
  have hm : Fintype.card F - 1 = 2 ^ 30 * m := (Nat.mul_div_cancel' hdvd).symm
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    omega
  refine ⟨Subgroup.zpowers (g ^ m), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hm0 (by rw [hg, hcard, hm]; exact dvd_mul_left _ _),
    hg, hcard, hm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]

/-- **Smooth domain from a dyadic subgroup.** Every finite field with `2^30 ∣ |F| - 1` has a
smooth evaluation domain of length `2^30`: its subgroup of order `2^30`. -/
theorem exists_smooth_domain (hdvd : 2 ^ 30 ∣ Fintype.card F - 1) :
    ∃ D : Fin (2 ^ 30) ↪ F, Nonempty (ReedSolomon.Smooth D) := by
  classical
  obtain ⟨H, hH⟩ := exists_subgroup hdvd
  let _ : Fintype H := Fintype.ofFinite _
  have hcardH : Fintype.card H = 2 ^ 30 := by rw [← Nat.card_eq_fintype_card, hH]
  let D : Fin (2 ^ 30) ↪ F :=
    (Fintype.equivFinOfCardEq hcardH).symm.toEmbedding.trans (FourRateList128.domain H)
  refine ⟨D, ⟨{ H := H, a := 1, h_card_pow2 := ⟨30, Fintype.card_fin _⟩, h_coset := ?_ }⟩⟩
  have himg : Finset.image D Finset.univ =
      Finset.image (FourRateList128.domain H) Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(Fintype.equivFinOfCardEq hcardH).symm i, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨Fintype.equivFinOfCardEq hcardH h, by simp [D]⟩
  rw [himg]
  exact (FourRateList128.smooth_of_two_pow H hcardH).h_coset

/-- **Closed bracket on a large field.** Under the window hypotheses and `2^30 ∣ |F| - 1`, some
smooth domain carries the bracket at all four rates. -/
theorem field_bracket_exists (hchar : 2 ^ 29 ≤ ringChar F)
    (hlo : FieldSizeProjection.limit * 2 ^ 128 ≤ Fintype.card F)
    (hhi : Fintype.card F < 2 ^ 256) (hdvd : 2 ^ 30 ∣ Fintype.card F - 1) :
    ∃ D : Fin (2 ^ 30) ↪ F, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        PositiveJetCoverMca.safe j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
  obtain ⟨D, ⟨hs⟩⟩ := exists_smooth_domain hdvd
  exact ⟨D, ⟨hs⟩, fun j => field_bracket D j (char_of_two_pow hchar j) hlo hhi⟩

end ProximityGap.S16L26ExtensionFieldFloors

/-! ### Named fields -/

namespace ProximityGap.S16L26ExtensionFieldFloors.Goldilocks4

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-- The Goldilocks prime `2^64 - 2^32 + 1`. -/
abbrev goldilocks : ℕ := 18446744069414584321

theorem goldilocks_eq : goldilocks = 2 ^ 64 - 2 ^ 32 + 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Lucas certificate with witness `7`; `goldilocks - 1 = 2^32 · 3 · 5 · 17 · 257 · 65537`. -/
theorem goldilocks_prime : Nat.Prime goldilocks := by
  refine lucas_primality goldilocks 7 ?_ ?_
  · rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide
  · intro q hq hdiv
    rw [show goldilocks - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) by decide] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with h|h|h|h|h|h
    · have := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h
      subst q; rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide
    all_goals
      have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
      subst q; rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide

instance : Fact goldilocks.Prime := ⟨goldilocks_prime⟩

/-- The quartic extension of the Goldilocks field, `𝔽_{p^4}` with `p = 2^64 - 2^32 + 1`. -/
abbrev Field4 : Type := GaloisField goldilocks 4

noncomputable instance : Fintype Field4 := Fintype.ofFinite _

noncomputable instance : DecidableEq Field4 := Classical.decEq _

theorem card_field4 : Fintype.card Field4 = goldilocks ^ 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card goldilocks 4 (by decide)]

theorem ringChar_field4 : ringChar Field4 = goldilocks := ringChar.eq Field4 goldilocks

/-- Field-size window: `limit · 2^128 ≤ p^4 < 2^256`, and `2^30 ∣ p^4 - 1`. -/
theorem window :
    FieldSizeProjection.limit * 2 ^ 128 ≤ goldilocks ^ 4 ∧ goldilocks ^ 4 < 2 ^ 256 ∧
      2 ^ 30 ∣ goldilocks ^ 4 - 1 ∧ 2 ^ 29 ≤ goldilocks := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  exact Nat.dvd_of_mod_eq_zero (by decide)

/-- **Goldilocks⁴ bracket (extension field, not a prime field).** For every smooth length-`2^30`
domain `D` of `𝔽_{p^4}`, `p = 2^64 - 2^32 + 1`, the first failing MCA error count at tolerance
`2^-128` exists and lies in `[334447657, 520093680]`, `[576430942, 792723457]`,
`[739320307, 926941185]`, `[847967371, 1000341505]` at rates `1/2, 1/4, 1/8, 1/16`. -/
theorem goldilocks4_bracket (D : Fin (2 ^ 30) ↪ Field4) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![334447657, 576430942, 739320307, 847967371] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  obtain ⟨hlo, hhi, -, hp⟩ := window
  obtain ⟨e, he, hfl, hce⟩ := field_bracket D j
    (char_of_two_pow (by rw [ringChar_field4]; exact hp) j)
    (by rw [card_field4]; exact hlo) (by rw [card_field4]; exact hhi)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floor_values]; exact hfl
  · rw [← ceiling_values]; exact hce

/-- **Non-vacuity.** `𝔽_{p^4}` has a smooth length-`2^30` domain (its subgroup of order `2^30`,
which lies in the base field `𝔽_p`), and on it the bracket holds at all four rates. -/
theorem goldilocks4_smooth_domain :
    ∃ D : Fin (2 ^ 30) ↪ Field4, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        PositiveJetCoverMca.safe j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
  obtain ⟨hlo, hhi, hdvd, hp⟩ := window
  exact field_bracket_exists (by rw [ringChar_field4]; exact hp) (by rw [card_field4]; exact hlo)
    (by rw [card_field4]; exact hhi) (by rw [card_field4]; exact hdvd)

end ProximityGap.S16L26ExtensionFieldFloors.Goldilocks4

namespace ProximityGap.S16L26ExtensionFieldFloors

/-- The named small-base extension fields all fall below the window: `(3·2^30+1)^8`,
`M31^8 = (2^31-1)^8`, BabyBear⁸ and KoalaBear⁸ are below `limit · 2^128`. -/
theorem p0_pow_eight_lt :
    (3 * 2 ^ 30 + 1) ^ 8 < FieldSizeProjection.limit * 2 ^ 128 ∧
      (2 ^ 31 - 1) ^ 8 < FieldSizeProjection.limit * 2 ^ 128 ∧
      (15 * 2 ^ 27 + 1) ^ 8 < FieldSizeProjection.limit * 2 ^ 128 ∧
      (2 ^ 31 - 2 ^ 24 + 1) ^ 8 < FieldSizeProjection.limit * 2 ^ 128 ∧
      (2 ^ 127 - 1) ^ 2 < FieldSizeProjection.limit * 2 ^ 128 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end ProximityGap.S16L26ExtensionFieldFloors

#print axioms ProximityGap.S16L26ExtensionFieldFloors.mca_floor_of_safe_field
#print axioms ProximityGap.S16L26ExtensionFieldFloors.mca_le_of_fail_field
#print axioms ProximityGap.S16L26ExtensionFieldFloors.mca_floor_of_safe_zmod_agrees
#print axioms ProximityGap.S16L26ExtensionFieldFloors.field_floor
#print axioms ProximityGap.S16L26ExtensionFieldFloors.field_bracket
#print axioms ProximityGap.S16L26ExtensionFieldFloors.eps_safe_width
#print axioms ProximityGap.S16L26ExtensionFieldFloors.exists_smooth_domain
#print axioms ProximityGap.S16L26ExtensionFieldFloors.field_bracket_exists
#print axioms ProximityGap.S16L26ExtensionFieldFloors.floor_beyond_johnson
#print axioms ProximityGap.S16L26ExtensionFieldFloors.limit_window
#print axioms ProximityGap.S16L26ExtensionFieldFloors.p0_pow_eight_lt
#print axioms ProximityGap.S16L26ExtensionFieldFloors.Goldilocks4.goldilocks_prime
#print axioms ProximityGap.S16L26ExtensionFieldFloors.Goldilocks4.goldilocks4_bracket
#print axioms ProximityGap.S16L26ExtensionFieldFloors.Goldilocks4.goldilocks4_smooth_domain
