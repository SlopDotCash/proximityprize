/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier._S16L26ExtensionFieldFloors

/-! # Re-budgeted positive-jet cover profiles for fields below `P_BLS`

`PositiveJetCoverMca.recover` bounds the exceptional scalars of a line by
`limit = ⌊P_BLS / 2^128⌋ ≈ 2^126.86`, so the resulting floors need `|F| ≥ limit · 2^128`.
Every named small-base extension field lies below that (`p0_pow_eight_lt`).

Here the four profiles are regenerated for the smaller count
`budget8 = ⌊p0^8 / 2^128⌋ ≈ 2^124.68`, `p0 = 3·2^30 + 1`, keeping every cover-shape parameter of
`PositiveJetCoverMca` (multiplicity, weight, first-jet shapes, degree caps, the `topCut` cover
table) and moving only the agreement `A`, the incidence cut `L`, the height `H` and the
derived charges. The generic step `recover_gen` is `PositiveJetCoverMca.recover` with the
profile and the count as parameters.

* `absolute_error8`, `binary_bound8`: on every finite field with `k_j ≤ ringChar F`,
  `epsMCA ≤ budget8 / |F|` at `safe8 j` errors, hence `≤ 2^-128` when `budget8 · 2^128 ≤ |F|`.
* `field_floor8`, `field_bracket8`: floors `329,762,982 / 570,487,854 / 734,333,780 /
  843,351,463` on every such field (any injective domain), with the field-generic ceilings
  `520,093,680 / 792,723,457 / 926,941,185 / 1,000,341,505` for smooth domains and `|F| < 2^256`.
* `p0Eight_bracket`: `𝔽_{p0^8}` (`GaloisField p0 8`, domain in the base field).
  `m127Sq_bracket`: `𝔽_{(2^127-1)^2}`, whose length-`2^30` smooth domains lie in no proper
  subfield (`2^30 ∤ 2^127 - 2`).

The field-size window `budget8 · 2^128 ≤ |F|` is `|F| ≥ 2^252.68…`; it also contains prime
fields `p < P_BLS`, which `PositiveJetCoverMca.production` does not reach. All floors lie
beyond the Johnson count (`floor8_beyond_johnson`). The probe
`scripts/probes/s16_l26_rebudget_profiles.py` finds these profiles; Lean replays every count.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ProximityGap.S16L26RebudgetedJetCover

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private lowClosed lowClosed_eq slots_eq cap_antitone from
  ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverMca
open StratifiedSecondOrderProduction SharpMixedChain
open PositiveJetCoverMca (top shape cap topCut cut)

/-- The sponsor length. -/
abbrev length30 : ℕ := 1073741824

abbrev Profile := ColumnBudgetMca.Profile

/-! ### The generic recovery step -/

set_option maxHeartbeats 2000000 in
open Classical in
/-- `PositiveJetCoverMca.recover` with the profile `c` and the exceptional count `B` as
parameters: exact correlated agreement outside at most `B` scalars, on any field whose
characteristic exceeds `max (k - 1) v`. -/
theorem recover_gen {F : Type} [Field F] (i : Fin 4) (c : Profile) (B : ℕ)
    (hk : 3 ≤ c.k) (hv : cap i 0 ≤ c.v)
    (hshape : ∀ b ≤ top i, shape i b + 2 * b ≤ c.W)
    (hcap : ∀ b ≤ top i, (c.k - 1) * cap i b ≤ c.m * c.A) (hpos : 0 < c.m * c.A)
    (hcounts : length30 * PositiveJetCoverCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H (cut i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i))
    (hkL : c.k ≤ c.L) (hLA : c.L ≤ c.A)
    (hunits : coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
      coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
      ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B)
    (hpay : c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (top i) 0 (cap i) ≤ B)
    (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (c.k - 1) c.v < ringChar F) :
    ∃ E : Finset F, E.card ≤ B ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  obtain ⟨cert, he, hsupp⟩ := PositiveJetCoverSlots.certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := top i) (shape i) (cap i) (cut i)
    (by omega) (show c.k ≤ c.k - 1 + 1 by omega)
    hshape (cap_antitone i) hv hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hpos hcounts
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := B) dom u w cert (by omega) hkL hLA hchar
  intro stages term chain
  have hsum := ClassCapMixedChain.chain_bound chain (by omega : 0 < c.k)
    (le_refl c.H) hunits.1 hunits.2.1 hunits.2.2
    (cap i) c.v (top i) 0 cert.jetTotalDegree_le he hsupp
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast hpay

/-- The graded row count as a balanced sum, for any profile with small `v`, `W + m`. -/
theorem rows_eq_gen (i : Fin 4) (c : Profile) (hv : c.v + 1 ≤ 2 ^ 8)
    (hz : c.W + c.m ≤ 2 ^ 8) :
    PositiveJetCoverCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H (cut i) =
      SecondOrderPrimeFieldCuts.balanced (fun t =>
        SecondOrderPrimeFieldCuts.balanced (fun z =>
          PositiveJetCoverRank.highCount t (c.W-(z+t)) (c.W+c.m-(z+t)) 0 (topCut i t z) +
            lowClosed i t (c.W-z) (c.W+1) (topCut i t z))
          0 (c.W+c.m) 8 * (c.H+1-t)) 0 (c.v+1) 8 := by
  rw [PositiveJetCoverCertificate.rowSlots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [PositiveJetCoverRank.gradeBudget, ← balanced_cost _ _ hz]
  refine sum_congr rfl fun z _ => ?_
  simp only [cut, Nat.not_lt_zero, false_or, lowClosed_eq]

/-! ### Profiles for the count `⌊p0^8 / 2^128⌋` -/

/-- The exceptional-scalar count `⌊(3·2^30+1)^8 / 2^128⌋ ≈ 2^124.68`. -/
def budget8 : ℕ := (3 * 2 ^ 30 + 1) ^ 8 / 2 ^ 128

/-- Re-budgeted profiles: `A, k, m, W, v, H, L, r, N, C₃, C₂, B`. Only `A, H, L, N` and the
charges differ from `PositiveJetCoverMca.profile`. -/
def profile8 : Fin 4 → Profile
  | 0 => ⟨743978843, 536870912, 44, 18, 60, 262, 552085747, 66036, 72216577690209,
    4786, 16066293439393, 6405638590368513454132⟩
  | 1 => ⟨503253971, 268435456, 42, 26, 77, 311, 287311723, 100008, 111177044279925,
    13322, 22886516980868, 3376723996381286713866⟩
  | 2 => ⟨339408045, 134217728, 40, 33, 98, 439, 152265874, 111434, 124845329217672,
    45319, 38992658759405, 2152458516092245245004⟩
  | 3 => ⟨230390362, 67108864, 39, 39, 129, 523, 83314617, 137477, 156281433205887,
    133861, 57720676469761, 1181690451835617761500⟩

/-- The shape parameters are those of `PositiveJetCoverMca.profile`. -/
theorem shape_unchanged (i : Fin 4) :
    (profile8 i).k = (PositiveJetCoverMca.profile i).k ∧
      (profile8 i).m = (PositiveJetCoverMca.profile i).m ∧
      (profile8 i).W = (PositiveJetCoverMca.profile i).W ∧
      (profile8 i).v = (PositiveJetCoverMca.profile i).v := by
  fin_cases i <;> decide

/-- Safe error counts at the count `budget8`, in rate order. -/
def safe8 : Fin 4 → ℕ := ![329762981, 570487853, 734333779, 843351462]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the exact-location source count.
theorem counts8 (i : Fin 4) : let c := profile8 i
    length30 * PositiveJetCoverCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H (cut i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i) := by
  dsimp only
  rw [rows_eq_gen i _ (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      have h1 : cap i b ≤ cap i 0 := cap_antitone i (Nat.zero_le b)
      have h2 : cap i 0 + 1 ≤ 2 ^ 8 := by fin_cases i <;> decide
      omega)]
  fin_cases i <;> decide +kernel

theorem units8 (i : Fin 4) : let c := profile8 i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profile8, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · fin_cases i <;> norm_num [profile8, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile8, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]

set_option maxRecDepth 10000 in
theorem payment8 (i : Fin 4) : let c := profile8 i
    c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (top i) 0 (cap i) ≤ budget8 := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

open Classical in
/-- Exact correlated agreement outside at most `budget8` scalars. -/
theorem recover8 {F : Type} [Field F] (i : Fin 4) (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile8 i).k - 1) (profile8 i).v < ringChar F) :
    ∃ E : Finset F, E.card ≤ budget8 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (profile8 i).k →
      (profile8 i).A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (profile8 i).k z P := by
  have hshape : ∀ b ≤ top i, shape i b + 2 * b ≤ (profile8 i).W := by
    have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤ (profile8 i).W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩
  have hcap : ∀ b ≤ top i, ((profile8 i).k - 1) * cap i b ≤ (profile8 i).m * (profile8 i).A := by
    intro b _
    have h1 : cap i b ≤ cap i 0 := cap_antitone i (Nat.zero_le b)
    have h2 : ((profile8 i).k - 1) * cap i 0 ≤ (profile8 i).m * (profile8 i).A := by
      fin_cases i <;> decide
    exact (Nat.mul_le_mul_left _ h1).trans h2
  exact recover_gen i (profile8 i) budget8 (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) hshape hcap (by fin_cases i <;> decide) (counts8 i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (units8 i) (payment8 i)
    dom u w hchar

#print axioms counts8
#print axioms recover8

/-! ### Safety, floors and brackets on every field with `budget8 · 2^128 ≤ |F|` -/

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Fintype F]

/-- The exceptional count at `safe8 j` errors, on any finite field of characteristic at least
the dimension. -/
theorem absolute_error8 (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (safe8 j)) ≤
        (budget8 : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  let c := profile8 j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : c.A + safe8 j = 2 ^ 30 := by fin_cases j <;> decide
  rw [hk] at hp ⊢
  have hchar : ringChar F = 0 ∨ max (c.k - 1) c.v < ringChar F :=
    Or.inr (lt_of_lt_of_le (by fin_cases j <;> decide) hp)
  exact SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover8 j D u w hchar)

/-- `2^-128` at `safe8 j` errors whenever `budget8 · 2^128 ≤ |F|`. -/
theorem binary_bound8 (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : budget8 * 2 ^ 128 ≤ Fintype.card F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (safe8 j)) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  rw [threshold_eq]
  apply (absolute_error8 D j hp).trans
  exact (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by positivity)).mpr
    ((Nat.le_div_iff_mul_le (by positivity)).mpr hq)

/-- The floors, in rate order. -/
theorem floor8_values : (fun j : Fin 4 => safe8 j + 1) =
    ![329762982, 570487854, 734333780, 843351463] := by
  funext j
  fin_cases j <;> rfl

/-- Every re-budgeted floor lies beyond the Johnson count at length `2^30`. -/
theorem floor8_beyond_johnson (j : Fin 4) :
    (2 ^ 30 - safe8 j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) := by
  fin_cases j <;> decide

/-- The radius lost against the `P_BLS` count, in errors. -/
theorem loss8 (j : Fin 4) :
    PositiveJetCoverMca.safe j = safe8 j + ![4684675, 5943088, 4986527, 4615908] j := by
  fin_cases j <;> decide

/-- The field-size window: `budget8 · 2^128` is `p0^8` rounded down to a multiple of `2^128`,
so it lies between `2^252.67` and `2^252.69`. -/
theorem budget8_window :
    budget8 * 2 ^ 128 ≤ (3 * 2 ^ 30 + 1) ^ 8 ∧
      2 ^ 25267 ≤ (budget8 * 2 ^ 128) ^ 100 ∧ (budget8 * 2 ^ 128) ^ 100 < 2 ^ 25269 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Floor on every field with `budget8 · 2^128 ≤ |F|`.** Any injective domain. -/
theorem field_floor8 (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : budget8 * 2 ^ 128 ≤ Fintype.card F)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) = some e) :
    safe8 j + 1 ≤ e.val :=
  S16L26ExtensionFieldFloors.mca_floor_of_eps_field D _
    (by rw [Fintype.card_fin]; fin_cases j <;> decide) (binary_bound8 D j hchar hlo) he

variable [DecidableEq F]

/-- **Bracket on every field with `budget8 · 2^128 ≤ |F| < 2^256`** of characteristic at least
the dimension, for every smooth domain of length `2^30`. -/
theorem field_bracket8 (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D] (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : budget8 * 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 256) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe8 j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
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
  obtain ⟨e, he, hle⟩ := S16L26ExtensionFieldFloors.mca_le_of_eps_fail_field D _
    (by rw [Fintype.card_fin]; fin_cases j <;> decide) hfail
  exact ⟨e, he, field_floor8 D j hchar hlo he, hle⟩

/-- Some smooth domain carries the bracket at all four rates when `2^30 ∣ |F| - 1`. -/
theorem field_bracket8_exists (hchar : 2 ^ 29 ≤ ringChar F)
    (hlo : budget8 * 2 ^ 128 ≤ Fintype.card F)
    (hhi : Fintype.card F < 2 ^ 256) (hdvd : 2 ^ 30 ∣ Fintype.card F - 1) :
    ∃ D : Fin (2 ^ 30) ↪ F, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        safe8 j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
  obtain ⟨D, ⟨hs⟩⟩ := S16L26ExtensionFieldFloors.exists_smooth_domain hdvd
  exact ⟨D, ⟨hs⟩, fun j => field_bracket8 D j
    (S16L26ExtensionFieldFloors.char_of_two_pow hchar j) hlo hhi⟩

end ProximityGap.S16L26RebudgetedJetCover

/-! ### Named fields: `𝔽_{p0^8}` and `𝔽_{(2^127-1)^2}` -/

namespace ProximityGap.S16L26RebudgetedJetCover.Named

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-- `p0 = 3·2^30 + 1`, the smallest prime base with `2^30 ∣ p0 - 1`. -/
abbrev p0 : ℕ := 3221225473

theorem p0_eq : p0 = 3 * 2 ^ 30 + 1 := by decide

set_option maxHeartbeats 1000000 in
/-- Lucas certificate with witness `5`; `p0 - 1 = 2^30 · 3`. -/
theorem p0_prime : Nat.Prime p0 := by
  refine lucas_primality p0 5 ?_ ?_
  · rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide
  · intro q hq hdiv
    rw [show p0 - 1 = 2 ^ 30 * 3 by decide] at hdiv
    rcases (Nat.Prime.dvd_mul hq).mp hdiv with h | h
    · have := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h
      subst q; rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h
      subst q; rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide

instance : Fact p0.Prime := ⟨p0_prime⟩

/-- `𝔽_{p0^8}`, order `2^252.68`. -/
abbrev P0Eight : Type := GaloisField p0 8

noncomputable instance : Fintype P0Eight := Fintype.ofFinite _

noncomputable instance : DecidableEq P0Eight := Classical.decEq _

theorem card_p0Eight : Fintype.card P0Eight = p0 ^ 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card p0 8 (by decide)]

theorem ringChar_p0Eight : ringChar P0Eight = p0 := ringChar.eq P0Eight p0

/-- **`𝔽_{p0^8}` bracket (extension field with base `𝔽_{3·2^30+1}`, not a prime field).**
Every smooth length-`2^30` domain: `[329762982, 520093680]`, `[570487854, 792723457]`,
`[734333780, 926941185]`, `[843351463, 1000341505]` at rates `1/2, 1/4, 1/8, 1/16`. -/
theorem p0Eight_bracket (D : Fin (2 ^ 30) ↪ P0Eight) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![329762982, 570487854, 734333780, 843351463] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  obtain ⟨e, he, hfl, hce⟩ := field_bracket8 D j
    (S16L26ExtensionFieldFloors.char_of_two_pow
      (by rw [ringChar_p0Eight]; decide) j)
    (by rw [card_p0Eight]; decide) (by rw [card_p0Eight]; decide)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floor8_values]; exact hfl
  · rw [← S16L26ExtensionFieldFloors.ceiling_values]; exact hce

/-- **Non-vacuity for `𝔽_{p0^8}`.** -/
theorem p0Eight_smooth_domain :
    ∃ D : Fin (2 ^ 30) ↪ P0Eight, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        safe8 j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j :=
  field_bracket8_exists (by rw [ringChar_p0Eight]; decide) (by rw [card_p0Eight]; decide)
    (by rw [card_p0Eight]; decide)
    (by rw [card_p0Eight]; exact Nat.dvd_of_mod_eq_zero (by decide))

/-- The Mersenne prime `2^127 - 1`. -/
abbrev m127 : ℕ := 2 ^ 127 - 1

theorem m127_prime : Nat.Prime m127 :=
  lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)

instance : Fact m127.Prime := ⟨m127_prime⟩

/-- `𝔽_{(2^127-1)^2}`, order `2^254`. -/
abbrev M127Sq : Type := GaloisField m127 2

noncomputable instance : Fintype M127Sq := Fintype.ofFinite _

noncomputable instance : DecidableEq M127Sq := Classical.decEq _

theorem card_m127Sq : Fintype.card M127Sq = m127 ^ 2 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card m127 2 (by decide)]

theorem ringChar_m127Sq : ringChar M127Sq = m127 := ringChar.eq M127Sq m127

/-- The length-`2^30` smooth domains of `𝔽_{m127^2}` are not in the prime field:
`2^30 ∣ m127^2 - 1` but `2^30 ∤ m127 - 1`. -/
theorem m127_domain_class : 2 ^ 30 ∣ m127 ^ 2 - 1 ∧ ¬ 2 ^ 30 ∣ m127 - 1 := by
  refine ⟨Nat.dvd_of_mod_eq_zero (by decide), fun h => ?_⟩
  have := Nat.mod_eq_zero_of_dvd h
  revert this
  decide

/-- **`𝔽_{(2^127-1)^2}` bracket (quadratic extension; smooth domains in no proper subfield).**
Every smooth length-`2^30` domain: same endpoints as `p0Eight_bracket`. -/
theorem m127Sq_bracket (D : Fin (2 ^ 30) ↪ M127Sq) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![329762982, 570487854, 734333780, 843351463] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  obtain ⟨e, he, hfl, hce⟩ := field_bracket8 D j
    (S16L26ExtensionFieldFloors.char_of_two_pow
      (by rw [ringChar_m127Sq]; decide) j)
    (by rw [card_m127Sq]; decide) (by rw [card_m127Sq]; decide)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floor8_values]; exact hfl
  · rw [← S16L26ExtensionFieldFloors.ceiling_values]; exact hce

/-- **Non-vacuity for `𝔽_{(2^127-1)^2}`.** -/
theorem m127Sq_smooth_domain :
    ∃ D : Fin (2 ^ 30) ↪ M127Sq, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        safe8 j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j :=
  field_bracket8_exists (by rw [ringChar_m127Sq]; decide) (by rw [card_m127Sq]; decide)
    (by rw [card_m127Sq]; decide) (by rw [card_m127Sq]; exact m127_domain_class.1)

end ProximityGap.S16L26RebudgetedJetCover.Named

#print axioms ProximityGap.S16L26RebudgetedJetCover.recover_gen
#print axioms ProximityGap.S16L26RebudgetedJetCover.payment8
#print axioms ProximityGap.S16L26RebudgetedJetCover.units8
#print axioms ProximityGap.S16L26RebudgetedJetCover.absolute_error8
#print axioms ProximityGap.S16L26RebudgetedJetCover.binary_bound8
#print axioms ProximityGap.S16L26RebudgetedJetCover.field_floor8
#print axioms ProximityGap.S16L26RebudgetedJetCover.field_bracket8
#print axioms ProximityGap.S16L26RebudgetedJetCover.field_bracket8_exists
#print axioms ProximityGap.S16L26RebudgetedJetCover.floor8_beyond_johnson
#print axioms ProximityGap.S16L26RebudgetedJetCover.budget8_window
#print axioms ProximityGap.S16L26RebudgetedJetCover.Named.p0_prime
#print axioms ProximityGap.S16L26RebudgetedJetCover.Named.m127_prime
#print axioms ProximityGap.S16L26RebudgetedJetCover.Named.p0Eight_bracket
#print axioms ProximityGap.S16L26RebudgetedJetCover.Named.p0Eight_smooth_domain
#print axioms ProximityGap.S16L26RebudgetedJetCover.Named.m127Sq_bracket
#print axioms ProximityGap.S16L26RebudgetedJetCover.Named.m127Sq_smooth_domain
