/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier._S16L26RebudgetedJetCover

/-! # Larger exceptional counts: every field of order at least `2^255`, and Goldilocks⁴

`PositiveJetCoverMca` uses the count `limit = ⌊P_BLS / 2^128⌋ ≈ 2^126.86` for every field it
covers, including the upper half `2^255 ≤ |F| < 2^256` of the sponsor range, whose own count is
at least `2^127`. Here the in-tree cover shapes are re-budgeted upward (only `A`, `L`, `H` and
the charges move, as in `_S16L26RebudgetedJetCover`).

* `field_floor255`, `field_bracket255`: on **every finite field with `2^255 ≤ |F|`** (prime
  fields included) of characteristic at least the dimension, MCA floors
  `334,564,990 / 576,578,227 / 739,444,613 / 848,082,460`. These exceed the
  `PositiveJetCoverMca` floors by `117,333 / 147,285 / 124,306 / 115,089` errors.
* `prime_bracket255`: the prime-field statement, every prime `2^255 ≤ p < 2^256` and every
  smooth domain of `ZMod p` (class (a)).
* `goldilocks4_bracket_own`: at Goldilocks⁴'s own count `⌊p^4 / 2^128⌋`, floors
  `335,124,177 / 577,274,455 / 740,032,180 / 848,624,028` (class (b)).

`floor_of_recover` and `bracket_of_recover` take any four recovery statements with a common
count and package the floor and bracket steps once.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ProximityGap.S16L26UpwardRebudget

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq cap_antitone from
  ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverMca
open StratifiedSecondOrderProduction SharpMixedChain
open PositiveJetCoverMca (top shape cap topCut cut)
open S16L26RebudgetedJetCover (length30 recover_gen rows_eq_gen)

/-! ### Packaging: from four recovery statements to floors and brackets -/

section Package

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

open Classical in
/-- Four exact-recovery statements with exceptional count `B` at agreements `(c j).A`. -/
def Recovers (c : Fin 4 → ColumnBudgetMca.Profile) (B : ℕ) : Prop :=
  ∀ (i : Fin 4) {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F),
    (ringChar F = 0 ∨ max ((c i).k - 1) (c i).v < ringChar F) →
    ∃ E : Finset F, E.card ≤ B ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (c i).k →
      (c i).A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (c i).k z P

variable {F : Type} [Field F] [Fintype F]

/-- The tolerance bound at `safe j` errors from a recovery family. -/
theorem eps_of_recover (c : Fin 4 → ColumnBudgetMca.Profile) (B : ℕ)
    (safe : Fin 4 → ℕ)
    (hrec : Recovers c B)
    (hk : ∀ j, prizeDimension (ι := Fin (2 ^ 30)) j = (c j).k)
    (ha : ∀ j, (c j).A + safe j = 2 ^ 30)
    (hv : ∀ j, max ((c j).k - 1) (c j).v < (c j).k)
    (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : B * 2 ^ 128 ≤ Fintype.card F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  rw [threshold_eq, hk j]
  rw [hk j] at hp
  have hchar : ringChar F = 0 ∨ max ((c j).k - 1) (c j).v < ringChar F :=
    Or.inr (lt_of_lt_of_le (hv j) hp)
  refine (SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold (ha j))
    (fun u w => hrec j D u w hchar)).trans ?_
  exact (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by positivity)).mpr
    ((Nat.le_div_iff_mul_le (by positivity)).mpr hq)

/-- Floor from a recovery family, any injective domain. -/
theorem floor_of_recover (c : Fin 4 → ColumnBudgetMca.Profile) (B : ℕ)
    (safe : Fin 4 → ℕ)
    (hrec : Recovers c B)
    (hk : ∀ j, prizeDimension (ι := Fin (2 ^ 30)) j = (c j).k)
    (ha : ∀ j, (c j).A + safe j = 2 ^ 30)
    (hv : ∀ j, max ((c j).k - 1) (c j).v < (c j).k)
    (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : B * 2 ^ 128 ≤ Fintype.card F)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) = some e) :
    safe j + 1 ≤ e.val :=
  S16L26ExtensionFieldFloors.mca_floor_of_eps_field D _
    (by rw [Fintype.card_fin]; have := ha j; omega)
    (eps_of_recover c B safe hrec hk ha hv D j hp hq) he

/-- Bracket from a recovery family, every smooth domain, `|F| < 2^256`. -/
theorem bracket_of_recover [DecidableEq F] (c : Fin 4 → ColumnBudgetMca.Profile) (B : ℕ)
    (safe : Fin 4 → ℕ)
    (hrec : Recovers c B)
    (hk : ∀ j, prizeDimension (ι := Fin (2 ^ 30)) j = (c j).k)
    (ha : ∀ j, (c j).A + safe j = 2 ^ 30)
    (hv : ∀ j, max ((c j).k - 1) (c j).v < (c j).k)
    (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D] (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : B * 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 256) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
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
  exact ⟨e, he, floor_of_recover c B safe hrec hk ha hv D j hp hq he, hle⟩

end Package

/-! ### Count `2^127`: every field of order at least `2^255` -/

/-- `⌊2^255 / 2^128⌋`. -/
def budget255 : ℕ := 2 ^ 127

/-- Profiles at count `2^127`; only `A, H, L, N` and the charges differ from
`PositiveJetCoverMca.profile`. -/
def profile255 : Fin 4 → ColumnBudgetMca.Profile
  | 0 => ⟨739176835, 536870912, 44, 18, 60, 1259, 545423257, 66036, 71150205377665,
    24177, 79960060128274, 31546026960579955067146⟩
  | 1 => ⟨497163598, 268435456, 42, 26, 77, 1503, 280149558, 100008, 108078079786335,
    68133, 113484999030986, 16762185813551521960581⟩
  | 2 => ⟨334297212, 134217728, 40, 33, 98, 2140, 145825208, 111434, 120607426494072,
    232320, 193168008160471, 10715197272290043092781⟩
  | 3 => ⟨225659365, 67108864, 39, 39, 129, 2534, 76751883, 137477, 149201827365177,
    683893, 286235966988493, 5835341566436505789034⟩

def safe255 : Fin 4 → ℕ := ![334564989, 576578226, 739444612, 848082459]

/-- Count `⌊(2^64 - 2^32 + 1)^4 / 2^128⌋`. -/
def budgetG4 : ℕ := 18446744069414584321 ^ 4 / 2 ^ 128

def profileG4 : Fin 4 → ColumnBudgetMca.Profile
  | 0 => ⟨738617648, 536870912, 44, 18, 60, 2523, 544273257, 66036, 71026027838949,
    48676, 159580479693483, 63307144294534055923151⟩
  | 1 => ⟨496467370, 268435456, 42, 26, 77, 3019, 278124558, 100008, 107723818093095,
    137202, 226474921858304, 33628975633537784152927⟩
  | 2 => ⟨333709645, 134217728, 40, 33, 98, 4306, 143375208, 111434, 120120215937672,
    466849, 385749148619525, 21454252442369399487710⟩
  | 3 => ⟨225117797, 67108864, 39, 39, 129, 5103, 74751883, 137477, 148391408762937,
    1375994, 571377037350331, 11690264920759960296391⟩

def safeG4 : Fin 4 → ℕ := ![335124176, 577274454, 740032179, 848624027]

set_option maxHeartbeats 50000000 in
theorem counts255 (i : Fin 4) : let c := profile255 i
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

set_option maxHeartbeats 50000000 in
theorem countsG4 (i : Fin 4) : let c := profileG4 i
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

theorem units255 (i : Fin 4) : let c := profile255 i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profile255, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · fin_cases i <;> norm_num [profile255, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile255, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]

theorem unitsG4 (i : Fin 4) : let c := profileG4 i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profileG4, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · fin_cases i <;> norm_num [profileG4, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profileG4, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]

theorem payment255 (i : Fin 4) : let c := profile255 i
    c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (top i) 0 (cap i) ≤ budget255 := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

theorem paymentG4 (i : Fin 4) : let c := profileG4 i
    c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (top i) 0 (cap i) ≤ budgetG4 := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

/-- Shared side conditions of the in-tree shapes against a profile with the in-tree `k, m, W, v`
and a larger agreement. -/
theorem side (c : Fin 4 → ColumnBudgetMca.Profile) (i : Fin 4)
    (hW : (c i).W = (PositiveJetCoverMca.profile i).W)
    (hcapA : ((c i).k - 1) * cap i 0 ≤ (c i).m * (c i).A) :
    (∀ b ≤ top i, shape i b + 2 * b ≤ (c i).W) ∧
      (∀ b ≤ top i, ((c i).k - 1) * cap i b ≤ (c i).m * (c i).A) := by
  refine ⟨?_, ?_⟩
  · have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤
        (PositiveJetCoverMca.profile i).W := by
      fin_cases i <;> decide
    intro b hb
    rw [hW]
    exact hh ⟨b, by omega⟩
  · intro b _
    exact (Nat.mul_le_mul_left _ (cap_antitone i (Nat.zero_le b))).trans hcapA

open Classical in
theorem recovers255 : Recovers profile255 budget255 := by
  unfold Recovers
  intro i F _ dom u w hchar
  obtain ⟨hshape, hcap⟩ := side profile255 i (by fin_cases i <;> rfl)
    (by fin_cases i <;> decide)
  exact recover_gen i (profile255 i) budget255 (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) hshape hcap (by fin_cases i <;> decide) (counts255 i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (units255 i) (payment255 i)
    dom u w hchar

open Classical in
theorem recoversG4 : Recovers profileG4 budgetG4 := by
  unfold Recovers
  intro i F _ dom u w hchar
  obtain ⟨hshape, hcap⟩ := side profileG4 i (by fin_cases i <;> rfl)
    (by fin_cases i <;> decide)
  exact recover_gen i (profileG4 i) budgetG4 (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) hshape hcap (by fin_cases i <;> decide) (countsG4 i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (unitsG4 i) (paymentG4 i)
    dom u w hchar

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

theorem hk255 (j : Fin 4) : prizeDimension (ι := Fin (2 ^ 30)) j = (profile255 j).k := by
  rw [prizeDimension, Fintype.card_fin]; fin_cases j <;> decide

theorem hkG4 (j : Fin 4) : prizeDimension (ι := Fin (2 ^ 30)) j = (profileG4 j).k := by
  rw [prizeDimension, Fintype.card_fin]; fin_cases j <;> decide

/-- Gains over `PositiveJetCoverMca.safe`. -/
theorem gain255 (j : Fin 4) :
    safe255 j = PositiveJetCoverMca.safe j + ![117333, 147285, 124306, 115089] j := by
  fin_cases j <;> decide

theorem gainG4 (j : Fin 4) :
    safeG4 j = PositiveJetCoverMca.safe j + ![676520, 843513, 711873, 656657] j := by
  fin_cases j <;> decide

/-- Floors at count `2^127`, in rate order. -/
theorem floor255_values : (fun j : Fin 4 => safe255 j + 1) =
    ![334564990, 576578227, 739444613, 848082460] := by
  funext j; fin_cases j <;> rfl

theorem floorG4_values : (fun j : Fin 4 => safeG4 j + 1) =
    ![335124177, 577274455, 740032180, 848624028] := by
  funext j; fin_cases j <;> rfl

variable {F : Type} [Field F] [Fintype F]

/-- **Floor on every finite field of order at least `2^255`**, any injective domain. -/
theorem field_floor255 (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : 2 ^ 255 ≤ Fintype.card F)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) = some e) :
    safe255 j + 1 ≤ e.val :=
  floor_of_recover profile255 budget255 safe255 recovers255 hk255
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide) D j hchar
    (by rw [budget255, ← pow_add]; exact hlo) he

/-- **Bracket on every finite field with `2^255 ≤ |F| < 2^256`**, every smooth domain. -/
theorem field_bracket255 [DecidableEq F] (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D]
    (j : Fin 4) (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : 2 ^ 255 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 256) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe255 j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j :=
  bracket_of_recover profile255 budget255 safe255 recovers255 hk255
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide) D j hchar
    (by rw [budget255, ← pow_add]; exact hlo) hhi

/-- **Prime fields `2^255 ≤ p < 2^256` (class (a)).** Every smooth domain of `ZMod p`:
`[334564990, 520093680]`, `[576578227, 792723457]`, `[739444613, 926941185]`,
`[848082460, 1000341505]`. -/
theorem prime_bracket255 {p : ℕ} [Fact p.Prime] (hlo : 2 ^ 255 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![334564990, 576578227, 739444613, 848082460] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  have hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar (ZMod p) :=
    S16L26ExtensionFieldFloors.char_of_two_pow (by
      rw [ZMod.ringChar_zmod_n]
      exact (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ 29 ≤ 2 ^ 255).trans hlo) j
  obtain ⟨e, he, hfl, hce⟩ := field_bracket255 D j hchar (by rwa [ZMod.card])
    (by rwa [ZMod.card])
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floor255_values]; exact hfl
  · rw [← S16L26ExtensionFieldFloors.ceiling_values]; exact hce

open S16L26ExtensionFieldFloors.Goldilocks4 in
/-- **Goldilocks⁴ at its own count (extension field, class (b)).** Every smooth domain:
`[335124177, 520093680]`, `[577274455, 792723457]`, `[740032180, 926941185]`,
`[848624028, 1000341505]`. -/
theorem goldilocks4_bracket_own (D : Fin (2 ^ 30) ↪ Field4) [ReedSolomon.Smooth D]
    (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![335124177, 577274455, 740032180, 848624028] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  obtain ⟨-, hhi, -, hp⟩ := window
  obtain ⟨e, he, hfl, hce⟩ := bracket_of_recover profileG4 budgetG4 safeG4 recoversG4 hkG4
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide) D j
    (S16L26ExtensionFieldFloors.char_of_two_pow (by rw [ringChar_field4]; exact hp) j)
    (by rw [card_field4, budgetG4]; exact Nat.div_mul_le_self _ _)
    (by rw [card_field4]; exact hhi)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floorG4_values]; exact hfl
  · rw [← S16L26ExtensionFieldFloors.ceiling_values]; exact hce

end ProximityGap.S16L26UpwardRebudget

#print axioms ProximityGap.S16L26UpwardRebudget.counts255
#print axioms ProximityGap.S16L26UpwardRebudget.countsG4
#print axioms ProximityGap.S16L26UpwardRebudget.recovers255
#print axioms ProximityGap.S16L26UpwardRebudget.recoversG4
#print axioms ProximityGap.S16L26UpwardRebudget.field_floor255
#print axioms ProximityGap.S16L26UpwardRebudget.field_bracket255
#print axioms ProximityGap.S16L26UpwardRebudget.prime_bracket255
#print axioms ProximityGap.S16L26UpwardRebudget.goldilocks4_bracket_own
#print axioms ProximityGap.S16L26UpwardRebudget.gain255
#print axioms ProximityGap.S16L26UpwardRebudget.gainG4
