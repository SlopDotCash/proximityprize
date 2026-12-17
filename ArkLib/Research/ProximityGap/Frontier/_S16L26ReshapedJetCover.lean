/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier._S16L26ExtensionFieldFloors

/-! # Reshaped positive-jet cover profiles for fields of order about `2^247`

At the exceptional count `budgetBB = ⌊(15·2^27+1)^8 / 2^128⌋ ≈ 2^119.26` (BabyBear⁸) the
in-tree cover shapes of `PositiveJetCoverMca` give only below-Johnson radii: the height is pinned
at the degree cap and the cubic charge cannot fall far enough. Smaller shapes work. Each rate
uses a uniform degree cap `v`, `top + 1` first-jet classes with shapes `f b = W - 2b`, and at
every block the smaller of the full row cover and the full column cover (`cut`).

* `recover_any`: `PositiveJetCoverMca.recover` for an arbitrary profile, shape, cap function,
  cover and exceptional count.
* `absolute_errorBB`, `binary_boundBB`: on every finite field with `k_j ≤ ringChar F`,
  `epsMCA ≤ 2^-128` at `safeBB j` errors once `budgetBB · 2^128 ≤ |F|` (`|F| ≥ 2^247.26`).
* `field_floorBB`, `field_bracketBB`: floors `324,940,016 / 563,916,157 / 727,426,099 /
  837,711,718`, all beyond Johnson (`floorBB_beyond_johnson`), against the field-generic
  ceilings for smooth domains and `|F| < 2^256`.
* Named fields: `babyBear8_bracket` (`𝔽_{p^8}`, `p = 15·2^27 + 1`; `2^30 ∣ p^8 - 1` but
  `2^30 ∤ p^4 - 1`, so its length-`2^30` smooth domains lie in no proper subfield) and
  `m31Eight_bracket` (`𝔽_{q^8}`, `q = 2^31 - 1`; domains in the subfield `𝔽_{q^2}`).

The profiles come from `scripts/probes/s16_l26_reshape_profiles.py --finalize`; Lean replays
every count by kernel evaluation. These are floors on these fields only.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ProximityGap.S16L26ReshapedJetCover

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverMca
open StratifiedSecondOrderProduction SharpMixedChain

/-- The sponsor length. -/
abbrev length30 : ℕ := 1073741824

abbrev Profile := ColumnBudgetMca.Profile

set_option maxHeartbeats 2000000 in
open Classical in
/-- `PositiveJetCoverMca.recover` with every parameter free: exact correlated agreement
outside at most `B` scalars. -/
theorem recover_any {F : Type} [Field F] (c : Profile) (B e : ℕ) (f C : ℕ → ℕ)
    (cut : ℕ → ℕ → ℕ × ℕ)
    (hk : 3 ≤ c.k) (hmono : Antitone C) (hv : C 0 ≤ c.v)
    (hshape : ∀ b ≤ e, f b + 2 * b ≤ c.W)
    (hcap : ∀ b ≤ e, (c.k - 1) * C b ≤ c.m * c.A) (hpos : 0 < c.m * c.A)
    (hcounts : length30 * PositiveJetCoverCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet e f) c.v c.H cut <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) e c.H f C)
    (hkL : c.k ≤ c.L) (hLA : c.L ≤ c.A)
    (hunits : coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
      coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
      ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B)
    (hpay : c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v e 0 C ≤ B)
    (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (c.k - 1) c.v < ringChar F) :
    ∃ E : Finset F, E.card ≤ B ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  obtain ⟨cert, he, hsupp⟩ := PositiveJetCoverSlots.certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (e := e) f C cut
    (by omega) (show c.k ≤ c.k - 1 + 1 by omega)
    hshape hmono hv hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hpos hcounts
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := B) dom u w cert (by omega) hkL hLA hchar
  intro stages term chain
  have hsum := ClassCapMixedChain.chain_bound chain (by omega : 0 < c.k)
    (le_refl c.H) hunits.1 hunits.2.1 hunits.2.2
    C c.v e 0 cert.jetTotalDegree_le he hsupp
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast hpay

/-! ### Profiles for the count `⌊(15·2^27+1)^8 / 2^128⌋` -/

/-- The exceptional-scalar count `⌊(15·2^27+1)^8 / 2^128⌋ ≈ 2^119.26`. -/
def budgetBB : ℕ := (15 * 2 ^ 27 + 1) ^ 8 / 2 ^ 128

/-- Profiles `A, k, m, W, v, H, L, r, N, C₃, C₂, B` (`r` the cover rank, `N` the source
dimension, both informational). -/
def profileBB : Fin 4 → Profile
  | 0 => ⟨748801809, 536870912, 17, 6, 23, 384, 597456694, 1689, 1822084726006,
      7755, 25017958558806, 10592836406800172463351⟩
  | 1 => ⟨509825668, 268435456, 17, 10, 31, 280, 337864223, 3351, 3652447995510,
      13336, 21577634624560, 3461070070212088828834⟩
  | 2 => ⟨346315726, 134217728, 16, 11, 40, 415, 194860067, 3249, 3551851204050,
      47254, 38264655920666, 2309687517106970351953⟩
  | 3 => ⟨236030107, 67108864, 15, 13, 51, 626, 114798127, 3368, 3682384994840,
      175843, 71230827280712, 1597413626437358980913⟩

/-- Number of first-jet classes minus one. -/
def top : Fin 4 → ℕ := ![2, 4, 4, 4]

/-- First-jet shapes `W - 2b`. -/
def shape (i : Fin 4) (b : ℕ) : ℕ := (profileBB i).W - 2 * b

/-- Uniform degree caps. -/
def cap (i : Fin 4) (_ : ℕ) : ℕ := (profileBB i).v

/-- Size of the full row block at grade `t` and displacement `z`. -/
def rowsAll (i : Fin 4) (t z : ℕ) : ℕ :=
  let c := profileBB i
  countBelow t (c.W + c.m - (z + t)) - countBelow t (c.W - (z + t))

/-- Size of the full column block at grade `t` and displacement `z`. -/
def colsAll (i : Fin 4) (t z : ℕ) : ℕ :=
  let c := profileBB i
  ∑ j ∈ range (top i + 1),
    (min (PositiveJetSlots.width (shape i) t j) (c.W + 1 - 2 * j) - (c.W - z - 2 * j))

/-- Cover each block by its rows or by all its columns, whichever is smaller. -/
def cut (i : Fin 4) (t z : ℕ) : ℕ × ℕ :=
  (0, if rowsAll i t z ≤ colsAll i t z then 0 else t + 1)

/-- Safe error counts in rate order. -/
def safeBB : Fin 4 → ℕ := ![324940015, 563916156, 727426098, 837711717]

theorem cap_antitone (i : Fin 4) : Antitone (cap i) := fun _ _ _ => le_rfl

theorem rows_eq (i : Fin 4) (hv : (profileBB i).v + 1 ≤ 2 ^ 8)
    (hz : (profileBB i).W + (profileBB i).m ≤ 2 ^ 8) :
    let c := profileBB i
    PositiveJetCoverCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H (cut i) =
      SecondOrderPrimeFieldCuts.balanced (fun t =>
        SecondOrderPrimeFieldCuts.balanced (fun z =>
          PositiveJetCoverRank.highCount t (c.W-(z+t)) (c.W+c.m-(z+t)) 0 (cut i t z).2 +
            ∑ j ∈ range (top i + 1), if j < (cut i t z).2 then
              min (PositiveJetSlots.width (shape i) t j) (c.W + 1 - 2 * j) - (c.W - z - 2 * j)
              else 0)
          0 (c.W+c.m) 8 * (c.H+1-t)) 0 (c.v+1) 8 := by
  intro c
  rw [PositiveJetCoverCertificate.rowSlots, ← balanced_cost _ _ hv]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [PositiveJetCoverRank.gradeBudget, ← balanced_cost _ _ hz]
  refine sum_congr rfl fun z _ => ?_
  have h0 : (cut i t z).1 = 0 := rfl
  simp only [h0, Nat.not_lt_zero, false_or, PositiveJetCoverSlots.low_count]

set_option maxHeartbeats 50000000 in
-- Kernel evaluation of the graded row cover and the exact-location source count.
theorem countsBB (i : Fin 4) : let c := profileBB i
    length30 * PositiveJetCoverCertificate.rowSlots c.m c.W
      (PositiveJetSlots.positiveSet (top i) (shape i)) c.v c.H (cut i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * c.A) (top i) c.H (shape i) (cap i) := by
  dsimp only
  rw [rows_eq i (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      show (profileBB i).v + 1 ≤ 2 ^ 8
      fin_cases i <;> decide)]
  fin_cases i <;> decide +kernel

theorem unitsBB (i : Fin 4) : let c := profileBB i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profileBB, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · fin_cases i <;> norm_num [profileBB, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profileBB, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]

theorem paymentBB (i : Fin 4) : let c := profileBB i
    c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (top i) 0 (cap i) ≤ budgetBB := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

open Classical in
/-- Exact correlated agreement outside at most `budgetBB` scalars. -/
theorem recoverBB {F : Type} [Field F] (i : Fin 4) (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profileBB i).k - 1) (profileBB i).v < ringChar F) :
    ∃ E : Finset F, E.card ≤ budgetBB ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (profileBB i).k →
      (profileBB i).A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (profileBB i).k z P := by
  have hshape : ∀ b ≤ top i, shape i b + 2 * b ≤ (profileBB i).W := by
    intro b hb
    have : 2 * b ≤ (profileBB i).W := by
      have h : 2 * top i ≤ (profileBB i).W := by fin_cases i <;> decide
      omega
    unfold shape
    omega
  have hcap : ∀ b ≤ top i, ((profileBB i).k - 1) * cap i b ≤
      (profileBB i).m * (profileBB i).A := by
    intro b _
    show ((profileBB i).k - 1) * (profileBB i).v ≤ _
    fin_cases i <;> decide
  exact recover_any (profileBB i) budgetBB (top i) (shape i) (cap i) (cut i)
    (by fin_cases i <;> decide) (cap_antitone i) le_rfl hshape hcap
    (by fin_cases i <;> decide) (countsBB i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (unitsBB i) (paymentBB i)
    dom u w hchar

#print axioms countsBB
#print axioms recoverBB

/-! ### Safety, floors and brackets on every field with `budgetBB · 2^128 ≤ |F|` -/

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Fintype F]

/-- The exceptional count at `safeBB j` errors on any finite field of characteristic at least
the dimension. -/
theorem absolute_errorBB (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (safeBB j)) ≤
        (budgetBB : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  let c := profileBB j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : c.A + safeBB j = 2 ^ 30 := by fin_cases j <;> decide
  rw [hk] at hp ⊢
  have hchar : ringChar F = 0 ∨ max (c.k - 1) c.v < ringChar F :=
    Or.inr (lt_of_lt_of_le (by fin_cases j <;> decide) hp)
  exact SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recoverBB j D u w hchar)

/-- `2^-128` at `safeBB j` errors whenever `budgetBB · 2^128 ≤ |F|`. -/
theorem binary_boundBB (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hp : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hq : budgetBB * 2 ^ 128 ≤ Fintype.card F) :
    epsMCA (F := F)
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F))
      (gridPt (ι := Fin (2 ^ 30)) (safeBB j)) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  rw [threshold_eq]
  apply (absolute_errorBB D j hp).trans
  exact (BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by positivity)).mpr
    ((Nat.le_div_iff_mul_le (by positivity)).mpr hq)

/-- The floors, in rate order. -/
theorem floorBB_values : (fun j : Fin 4 => safeBB j + 1) =
    ![324940016, 563916157, 727426099, 837711718] := by
  funext j
  fin_cases j <;> rfl

/-- Every floor lies beyond the Johnson count at length `2^30`. -/
theorem floorBB_beyond_johnson (j : Fin 4) :
    (2 ^ 30 - safeBB j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) := by
  fin_cases j <;> decide

/-- The field-size window starts between `2^247.25` and `2^247.26`. -/
theorem budgetBB_window :
    budgetBB * 2 ^ 128 ≤ (15 * 2 ^ 27 + 1) ^ 8 ∧
      2 ^ 24725 ≤ (budgetBB * 2 ^ 128) ^ 100 ∧ (budgetBB * 2 ^ 128) ^ 100 < 2 ^ 24726 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Floor on every field with `budgetBB · 2^128 ≤ |F|`.** Any injective domain. -/
theorem field_floorBB (D : Fin (2 ^ 30) ↪ F) (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : budgetBB * 2 ^ 128 ≤ Fintype.card F)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) = some e) :
    safeBB j + 1 ≤ e.val :=
  S16L26ExtensionFieldFloors.mca_floor_of_eps_field D _
    (by rw [Fintype.card_fin]; fin_cases j <;> decide) (binary_boundBB D j hchar hlo) he

variable [DecidableEq F]

/-- **Bracket on every field with `budgetBB · 2^128 ≤ |F| < 2^256`** of characteristic at least
the dimension, for every smooth domain of length `2^30`. -/
theorem field_bracketBB (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D] (j : Fin 4)
    (hchar : prizeDimension (ι := Fin (2 ^ 30)) j ≤ ringChar F)
    (hlo : budgetBB * 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 256) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safeBB j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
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
  exact ⟨e, he, field_floorBB D j hchar hlo he, hle⟩

/-- Some smooth domain carries the bracket at all four rates when `2^30 ∣ |F| - 1`. -/
theorem field_bracketBB_exists (hchar : 2 ^ 29 ≤ ringChar F)
    (hlo : budgetBB * 2 ^ 128 ≤ Fintype.card F)
    (hhi : Fintype.card F < 2 ^ 256) (hdvd : 2 ^ 30 ∣ Fintype.card F - 1) :
    ∃ D : Fin (2 ^ 30) ↪ F, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        safeBB j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j := by
  obtain ⟨D, ⟨hs⟩⟩ := S16L26ExtensionFieldFloors.exists_smooth_domain hdvd
  exact ⟨D, ⟨hs⟩, fun j => field_bracketBB D j
    (S16L26ExtensionFieldFloors.char_of_two_pow hchar j) hlo hhi⟩

end ProximityGap.S16L26ReshapedJetCover

/-! ### Named fields: BabyBear⁸ and `M31^8` -/

namespace ProximityGap.S16L26ReshapedJetCover.Named

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-- The BabyBear prime `15·2^27 + 1`. -/
abbrev babyBear : ℕ := 2013265921

set_option maxHeartbeats 1000000 in
/-- Lucas certificate with witness `31`; `p - 1 = 2^27 · 3 · 5`. -/
theorem babyBear_prime : Nat.Prime babyBear := by
  refine lucas_primality babyBear 31 ?_ ?_
  · rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide
  · intro q hq hdiv
    rw [show babyBear - 1 = 2 ^ 27 * (3 * 5) by decide] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with h|h|h
    · have := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h
      subst q; rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide
    all_goals
      have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
      subst q; rw [← ArkLib.ProximityGap.BinaryPower.binaryPow_eq_pow]; decide

instance : Fact babyBear.Prime := ⟨babyBear_prime⟩

/-- BabyBear⁸, order `2^247.26`. -/
abbrev BabyBear8 : Type := GaloisField babyBear 8

noncomputable instance : Fintype BabyBear8 := Fintype.ofFinite _

noncomputable instance : DecidableEq BabyBear8 := Classical.decEq _

theorem card_babyBear8 : Fintype.card BabyBear8 = babyBear ^ 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card babyBear 8 (by decide)]

theorem ringChar_babyBear8 : ringChar BabyBear8 = babyBear := ringChar.eq BabyBear8 babyBear

/-- The length-`2^30` smooth domains of BabyBear⁸ lie in no proper subfield: the proper
subfields are `𝔽_{p^d}`, `d ∣ 4`, and `2^30 ∤ p^4 - 1`. -/
theorem babyBear_domain_class : 2 ^ 30 ∣ babyBear ^ 8 - 1 ∧ ¬ 2 ^ 30 ∣ babyBear ^ 4 - 1 := by
  refine ⟨Nat.dvd_of_mod_eq_zero (by decide), fun h => ?_⟩
  have := Nat.mod_eq_zero_of_dvd h
  revert this
  decide

/-- **BabyBear⁸ bracket (degree-8 extension; smooth domains in no proper subfield).** Every
smooth length-`2^30` domain: `[324940016, 520093680]`, `[563916157, 792723457]`,
`[727426099, 926941185]`, `[837711718, 1000341505]` at rates `1/2, 1/4, 1/8, 1/16`. -/
theorem babyBear8_bracket (D : Fin (2 ^ 30) ↪ BabyBear8) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![324940016, 563916157, 727426099, 837711718] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  obtain ⟨e, he, hfl, hce⟩ := field_bracketBB D j
    (S16L26ExtensionFieldFloors.char_of_two_pow
      (by rw [ringChar_babyBear8]; decide) j)
    (by rw [card_babyBear8]; decide) (by rw [card_babyBear8]; decide)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floorBB_values]; exact hfl
  · rw [← S16L26ExtensionFieldFloors.ceiling_values]; exact hce

/-- **Non-vacuity for BabyBear⁸.** -/
theorem babyBear8_smooth_domain :
    ∃ D : Fin (2 ^ 30) ↪ BabyBear8, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        safeBB j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j :=
  field_bracketBB_exists (by rw [ringChar_babyBear8]; decide) (by rw [card_babyBear8]; decide)
    (by rw [card_babyBear8]; decide) (by rw [card_babyBear8]; exact babyBear_domain_class.1)

/-- The Mersenne prime `2^31 - 1`. -/
abbrev m31 : ℕ := 2147483647

theorem m31_prime : Nat.Prime m31 := by
  have h : m31 = mersenne 31 := by decide
  rw [h]
  exact lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)

instance : Fact m31.Prime := ⟨m31_prime⟩

/-- `M31^8`, order `2^248`. -/
abbrev M31Eight : Type := GaloisField m31 8

noncomputable instance : Fintype M31Eight := Fintype.ofFinite _

noncomputable instance : DecidableEq M31Eight := Classical.decEq _

theorem card_m31Eight : Fintype.card M31Eight = m31 ^ 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card m31 8 (by decide)]

theorem ringChar_m31Eight : ringChar M31Eight = m31 := ringChar.eq M31Eight m31

/-- **`M31^8` bracket (degree-8 extension of `𝔽_{2^31-1}`; domains in the subfield
`𝔽_{q^2}`).** Same endpoints as `babyBear8_bracket`. -/
theorem m31Eight_bracket (D : Fin (2 ^ 30) ↪ M31Eight) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      ![324940016, 563916157, 727426099, 837711718] j ≤ e.val ∧
      e.val ≤ ![520093680, 792723457, 926941185, 1000341505] j := by
  obtain ⟨e, he, hfl, hce⟩ := field_bracketBB D j
    (S16L26ExtensionFieldFloors.char_of_two_pow
      (by rw [ringChar_m31Eight]; decide) j)
    (by rw [card_m31Eight]; decide) (by rw [card_m31Eight]; decide)
  refine ⟨e, he, ?_, ?_⟩
  · rw [← floorBB_values]; exact hfl
  · rw [← S16L26ExtensionFieldFloors.ceiling_values]; exact hce

/-- **Non-vacuity for `M31^8`.** -/
theorem m31Eight_smooth_domain :
    ∃ D : Fin (2 ^ 30) ↪ M31Eight, Nonempty (ReedSolomon.Smooth D) ∧ ∀ j : Fin 4,
      ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
        RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
          (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
        safeBB j + 1 ≤ e.val ∧ e.val ≤ PositiveJetCoverMca.ceiling j :=
  field_bracketBB_exists (by rw [ringChar_m31Eight]; decide) (by rw [card_m31Eight]; decide)
    (by rw [card_m31Eight]; decide)
    (by rw [card_m31Eight]; exact Nat.dvd_of_mod_eq_zero (by decide))

end ProximityGap.S16L26ReshapedJetCover.Named

#print axioms ProximityGap.S16L26ReshapedJetCover.recover_any
#print axioms ProximityGap.S16L26ReshapedJetCover.unitsBB
#print axioms ProximityGap.S16L26ReshapedJetCover.paymentBB
#print axioms ProximityGap.S16L26ReshapedJetCover.absolute_errorBB
#print axioms ProximityGap.S16L26ReshapedJetCover.binary_boundBB
#print axioms ProximityGap.S16L26ReshapedJetCover.field_floorBB
#print axioms ProximityGap.S16L26ReshapedJetCover.field_bracketBB
#print axioms ProximityGap.S16L26ReshapedJetCover.field_bracketBB_exists
#print axioms ProximityGap.S16L26ReshapedJetCover.floorBB_beyond_johnson
#print axioms ProximityGap.S16L26ReshapedJetCover.budgetBB_window
#print axioms ProximityGap.S16L26ReshapedJetCover.Named.babyBear_prime
#print axioms ProximityGap.S16L26ReshapedJetCover.Named.m31_prime
#print axioms ProximityGap.S16L26ReshapedJetCover.Named.babyBear8_bracket
#print axioms ProximityGap.S16L26ReshapedJetCover.Named.babyBear8_smooth_domain
#print axioms ProximityGap.S16L26ReshapedJetCover.Named.m31Eight_bracket
#print axioms ProximityGap.S16L26ReshapedJetCover.Named.m31Eight_smooth_domain
