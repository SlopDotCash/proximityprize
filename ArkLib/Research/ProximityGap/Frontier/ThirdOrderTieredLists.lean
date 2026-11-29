/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TieredSeparantLists
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderAllWidthLists

/-! # Order-three lists at length `2^30` with the tiered stage charge

`ThirdOrderAllWidthLists` bounds the list of an order-three partition profile by the common-order
sum `directJetCommonOrderSum (2^30) A k k v 3`, which charges every jet weight `j ≤ v` at order
three. Only `⌊W/3⌋` stages can have order three (`TieredSeparantLists.chain_sum_le_tiered`), so
the tiered sum `tieredSum (2^30) A k k v (W/3) 3` bounds the same list. With this charge the
budget admits larger multiplicities, and the certified radii rise at all four rates.
`ThirdOrderCappedLists` raises them further by capping `b₃` and truncating the jet degree.

The certificate side is unchanged: the rank is `ThirdOrderOriginBlocks.origin_rank` and the
support is `source_card_lower`. The certificate is
`TieredSeparantLists.supported_certificate_of_origin_rank`, which also records that the equation
lies in the partition support.

## Main statements

* `countBelow3_eq_fast'`: `countBelow3 t l = fastBelow3 t l` for `t ≤ 300`, `l < 200` (a kernel
  replay of `countBelow3_succ`, extending `ThirdOrderAllWidthLists.countBelow3_eq_fast`).
* `TieredSound.scalar`, `TieredSound.all_width`: a profile whose rank, source and
  tiered-charge conditions hold for `B` bounds every list at radius `1 - A/2^30` by `B`, over
  every field of characteristic `0` or at least `2^30` and every injective domain of size `2^30`,
  and over every prime field at every interleaving width.
* `bls_production`: for every prime `p` at least the BLS12-381 scalar prime, the lists of
  `blsProfiles` are at most `⌊p/2^128⌋` at 344,193,129 / 590,347,482 / 753,001,846 /
  859,503,325 errors (`bls_errors`).
* `production_budget`: for every prime `p ≥ 2^255`, the lists of `profiles` are at most
  `⌊p/2^128⌋` at 344,244,485 / 590,433,498 / 753,079,261 / 859,567,481 errors (`errors`).
* `common_exceeds`: at every new BLS profile the common-order sum exceeds the BLS budget, so the
  tiered charge is needed.
-/

namespace ProximityGap.ThirdOrderTieredLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists

/-! ### The closed form on a larger range -/

/-- One row of the recurrence check, on `l < 200`. -/
def rowCheck' (t : ℕ) : Bool :=
  allFrom (fun l => fastBelow3 (t+1) l == countBelow (t+1) l + fastBelow3 t (l-3)) 0 200

theorem base_check' : allFrom (fun l => fastBelow3 0 l == countBelow 0 l) 0 200 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check'₀ : allFrom rowCheck' 0 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check'₁ : allFrom rowCheck' 64 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check'₂ : allFrom rowCheck' 128 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check'₃ : allFrom rowCheck' 192 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check'₄ : allFrom rowCheck' 256 44 = true := by decide +kernel

theorem rowCheck'_ok {t : ℕ} (ht : t < 300) : rowCheck' t = true := by
  rcases (show t < 64 ∨ (64 ≤ t ∧ t < 128) ∨ (128 ≤ t ∧ t < 192) ∨ (192 ≤ t ∧ t < 256) ∨
      (256 ≤ t ∧ t < 300) by omega) with h|h|h|h|h
  · exact allFrom_spec rows_check'₀ t (Nat.zero_le _) (by omega)
  · exact allFrom_spec rows_check'₁ t h.1 (by omega)
  · exact allFrom_spec rows_check'₂ t h.1 (by omega)
  · exact allFrom_spec rows_check'₃ t h.1 (by omega)
  · exact allFrom_spec rows_check'₄ t h.1 (by omega)

/-- On `t ≤ 300`, `l < 200` the closed form is the literal count. -/
theorem countBelow3_eq_fast' : ∀ t ≤ 300, ∀ l < 200, countBelow3 t l = fastBelow3 t l := by
  intro t
  induction t with
  | zero =>
    intro _ l hl
    rw [countBelow3_zero_left]
    exact (beq_iff_eq.mp (allFrom_spec base_check' l (Nat.zero_le _) (by omega))).symm
  | succ t ih =>
    intro ht l hl
    rw [countBelow3_succ, ih (by omega) (l-3) (by omega)]
    exact (beq_iff_eq.mp (allFrom_spec (rowCheck'_ok (t := t) (by omega)) l
      (Nat.zero_le _) (by omega))).symm

theorem fastBlock_eq' {m W v : ℕ} (hv : v ≤ 300) (hW : W+m < 200) (hm : 1 ≤ m) :
    fastBlock m W v = blockBudget m W v := by
  rw [fastBlock, sumTo_eq, blockBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [sumTo_eq, ← sum_subset (range_mono (Nat.sub_le (W+m) t)) ?_]
  · apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    rw [countBelow3_eq_fast' t (by omega) (W+m-(z+t)) (by omega),
      countBelow3_eq_fast' t (by omega) (W-(z+t)) (by omega),
      countBelow3_eq_fast' t (by omega) (W+1) (by omega),
      countBelow3_eq_fast' t (by omega) (W-z) (by omega)]
  · intro z _ hz
    rw [mem_range, not_lt] at hz
    simp only [show W+m-(z+t) = 0 by omega, countBelow3_zero, Nat.zero_sub, Nat.zero_min]

theorem fastSource_eq' {D L W v : ℕ} (hv : v ≤ 300) (hW : W+1 < 200) :
    fastSource D L W v = sourceBudget D L W v := by
  rw [fastSource, sumTo_eq, sourceBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [countBelow3_eq_fast' t (by omega) (W+1) hW]

/-- The tiered sum at order three through two natural sums. -/
theorem tiered_eq (n A k K ν e : ℕ) :
    tieredSum n A k K ν e 3 =
      dimensionSensitiveIncidenceProduct n A k 1 3 *
          ((sumTo (fun i => (ν - i) * (1 + 2*K*(ν - i - 1))^3) e : ℕ) : ℚ) +
        dimensionSensitiveIncidenceProduct n A k 1 2 *
          ((sumTo (fun j => j*(1+2*K*(j-1))^2) (ν+1) : ℕ) : ℚ) := by
  simp only [tieredSum, show (3:ℕ) - 1 = 2 from rfl]
  rw [sumTo_eq, sumTo_eq, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    TieredSeparantLists.common_eq]
  congr 1
  · apply sum_congr rfl
    intro i _
    unfold charge
    push_cast
    ring
  · apply sum_congr rfl
    intro j _
    unfold charge
    push_cast
    ring

/-! ### Sound tiered profiles -/

/-- The arithmetic side conditions under which an order-three profile certifies the list budget
`B` with the tiered charge. Only `budget` differs from `ThirdOrderAllWidthLists.Profile.Sound`. -/
structure TieredSound (c : Profile) (B : ℕ) : Prop where
  kA : c.k ≤ c.A
  An : c.A ≤ 2^30
  four : 4 ≤ c.k
  kn : c.k ≤ 2^30
  vn : c.v < 2^30
  cut : c.m*c.A ≤ (c.k-1)*(c.v+1)
  block : blockBudget c.m c.W c.v = c.r
  source : sourceBudget (c.k-1) (c.m*c.A) c.W c.v = c.N
  surplus : 2^30*c.r < c.N
  budget : tieredSum (2^30) c.A c.k c.k c.v (c.W/3) 3 ≤ (B:ℚ)

/-- Over characteristic zero or characteristic at least `2^30`, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem TieredSound.scalar {c : Profile} {B : ℕ} (h : TieredSound c B) {F : Type}
    [Field F] (hchar : ringChar F = 0 ∨ 2^30 ≤ ringChar F) (dom : Fin (2^30) ↪ F) :
    Code.Lambda (code dom c.k : Set (Fin (2^30) → F)) (1-(c.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  classical
  let g : ℝ := ((c.A-c.k:ℕ):ℝ)/2^30
  have hD : 0<c.k-1 := by have := h.four; omega
  have hv := jet_cap (d := 3) (W := c.W) h.cut
  have rank := origin_rank (F := F) (m := c.m) hD hv
  rw [h.block] at rank
  have lower := source_card_lower (L := c.m*c.A) (W := c.W) (v := c.v) hD
  rw [h.source] at lower
  have threshold : capacityAgreementThreshold g (2^30) c.k = c.A := by
    have he : g*((2^30:ℕ):ℝ) = ((c.A-c.k:ℕ):ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold,he,Nat.ceil_natCast,Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2^30) c.k = 1-(c.A:ℝ)/2^30 := by
    dsimp [capacityRadius,g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [←rad,←Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0≤g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨H, cert, hsupp⟩ := supported_certificate_of_origin_rank (ℓ := 0) (k := c.k) hD
    (show ((c.m*c.A:ℕ):ℝ) ≤ ((c.m*c.A:ℕ):ℝ) from le_rfl)
    (show c.k ≤ c.k-1+1 by omega) dom (fun x => Polynomial.C (f x)) (by intro x; simp)
    hv rank (h.surplus.trans_le lower)
  have ch : ringChar F=0 ∨ max (c.k-1) (max 3 c.v) < ringChar F := by
    apply hchar.imp_right
    intro hp
    have h₁ : c.k-1 < 2^30 := (Nat.sub_lt (by have := h.four; omega) one_pos).trans_le h.kn
    have h₃ : 3 < 2^30 := by norm_num
    exact max_lt (h₁.trans_le hp) (max_lt (h₃.trans_le hp) (h.vn.trans_le hp))
  obtain ⟨list, hlist, hcard⟩ := close_list_le_tiered (by norm_num : 0 < 3) dom f cert hsupp
    h.kA h.An ch
  have hK : max c.k (3+1) = c.k := max_eq_left h.four
  rw [hK] at hcard
  have hq : (list.card : ℚ) ≤ B := hcard.trans h.budget
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over every prime field admitting the sites, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem TieredSound.all_width {c : Profile} {B : ℕ} (h : TieredSound c B) {p : ℕ}
    [Fact p.Prime] (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  let φ := algebraMap (ZMod p) (RatFunc (ZMod p))
  have hp : 2^30≤p := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod p))=p := ringChar.eq _ p
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hp.trans_eq ch.symm)) (dom.trans ⟨φ,φ.injective⟩))

/-! ### The budget `⌊P_BLS/2^128⌋`: every prime `p` at least the BLS12-381 scalar prime -/

/-- The four tiered order-three profiles for the BLS budget, in descending rate order. -/
def blsProfiles : Fin 4 → Profile
  | 0 => ⟨536870912,729548695,104,59,141,22447966,24103319997731935⟩
  | 1 => ⟨268435456,483394342,99,77,178,37522012,40288953795312222⟩
  | 2 => ⟨134217728,320739978,95,91,227,50848482,54598142025235588⟩
  | 3 => ⟨67108864,214238499,92,102,293,62637067,67256038999468134⟩

set_option maxRecDepth 100000 in
private theorem blsBlock₀ : fastBlock 104 59 141 = 22447966 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₁ : fastBlock 99 77 178 = 37522012 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₂ : fastBlock 95 91 227 = 50848482 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₃ : fastBlock 92 102 293 = 62637067 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₀ :
    fastSource (536870912-1) (104*729548695) 59 141 = 24103319997731935 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₁ :
    fastSource (268435456-1) (99*483394342) 77 178 = 40288953795312222 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₂ :
    fastSource (134217728-1) (95*320739978) 91 227 = 54598142025235588 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₃ :
    fastSource (67108864-1) (92*214238499) 102 293 = 67256038999468134 := by decide +kernel

private theorem blsTop₀ : sumTo (fun i => (141 - i) * (1 + 2*536870912*(141 - i - 1))^3) (59/3) =
    7052739409225201077095067045725211084 := by decide +kernel

private theorem blsTop₁ : sumTo (fun i => (178 - i) * (1 + 2*268435456*(178 - i - 1))^3) (77/3) =
    2917737811083613399248847872626528310 := by decide +kernel

private theorem blsTop₂ : sumTo (fun i => (227 - i) * (1 + 2*134217728*(227 - i - 1))^3) (91/3) =
    1178325390372666127470354350383044839 := by decide +kernel

private theorem blsTop₃ : sumTo (fun i => (293 - i) * (1 + 2*67108864*(293 - i - 1))^3) (102/3) =
    478911999121138870295327946760529081 := by decide +kernel

private theorem blsLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (141+1) =
    113379903325935257958491931 := by decide +kernel

private theorem blsLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (178+1) =
    72063679736108485399559739 := by decide +kernel

private theorem blsLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (227+1) =
    47691109793188316442551574 := by decide +kernel

private theorem blsLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (293+1) =
    33115850659746524507973695 := by decide +kernel

private theorem blsCharge₀ :
    tieredSum (2^30) 729548695 536870912 536870912 141 (59/3) 3 ≤ (blsBudget:ℚ) := by
  rw [tiered_eq, blsTop₀, blsLow₀]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₁ :
    tieredSum (2^30) 483394342 268435456 268435456 178 (77/3) 3 ≤ (blsBudget:ℚ) := by
  rw [tiered_eq, blsTop₁, blsLow₁]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₂ :
    tieredSum (2^30) 320739978 134217728 134217728 227 (91/3) 3 ≤ (blsBudget:ℚ) := by
  rw [tiered_eq, blsTop₂, blsLow₂]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₃ :
    tieredSum (2^30) 214238499 67108864 67108864 293 (102/3) 3 ≤ (blsBudget:ℚ) := by
  rw [tiered_eq, blsTop₃, blsLow₃]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

/-- All four tiered BLS profiles certify the BLS budget. -/
theorem bls_sound (i : Fin 4) : TieredSound (blsProfiles i) blsBudget := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans blsBlock₀,
      (fastSource_eq' (by decide) (by decide)).symm.trans blsSource₀, by decide, blsCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans blsBlock₁,
      (fastSource_eq' (by decide) (by decide)).symm.trans blsSource₁, by decide, blsCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans blsBlock₂,
      (fastSource_eq' (by decide) (by decide)).symm.trans blsSource₂, by decide, blsCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans blsBlock₃,
      (fastSource_eq' (by decide) (by decide)).symm.trans blsSource₃, by decide, blsCharge₃⟩

/-- For every prime `p` at least the BLS12-381 scalar prime, at length `2^30`, the tiered BLS
profiles give the integer 128-bit list budget `⌊p/2^128⌋` at all four radii and all widths. -/
theorem bls_production {p : ℕ} [Fact p.Prime] (hp : BlsScalarSubgroup.P ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := blsProfiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((bls_sound i).all_width dom width).trans
  rw [blsBudget_eq]
  exact_mod_cast Nat.div_le_div_right hp

/-- The certified error counts and message dimensions of the four tiered BLS profiles. -/
theorem bls_errors (i : Fin 4) :
    2^30 - (blsProfiles i).A = ![344193129, 590347482, 753001846, 859503325] i ∧
      (blsProfiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

private theorem commonStage₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^3) (141+1) =
    13675389374583755578719171780938835739 := by decide +kernel

private theorem commonStage₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^3) (178+1) =
    5491204826244211825092703651295673915 := by decide +kernel

private theorem commonStage₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^3) (227+1) =
    2318856125399558896869491231858648342 := by decide +kernel

private theorem commonStage₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^3) (293+1) =
    1039768792723054600626393762995677247 := by decide +kernel

/-- At every tiered BLS profile the common-order charge of `ThirdOrderAllWidthLists` exceeds the
BLS budget (by a factor between `1.874` and `2.161`): the earlier charge does not certify these
profiles. -/
theorem common_exceeds (i : Fin 4) :
    let c := blsProfiles i
    (blsBudget : ℚ) < directJetCommonOrderSum (2^30) c.A c.k c.k c.v 3 := by
  fin_cases i
  · show (blsBudget : ℚ) < directJetCommonOrderSum (2^30) 729548695 536870912 536870912 141 3
    rw [ThirdOrderAllWidthLists.common_eq, commonStage₀]
    norm_num [dimensionSensitiveIncidenceProduct, blsBudget]
  · show (blsBudget : ℚ) < directJetCommonOrderSum (2^30) 483394342 268435456 268435456 178 3
    rw [ThirdOrderAllWidthLists.common_eq, commonStage₁]
    norm_num [dimensionSensitiveIncidenceProduct, blsBudget]
  · show (blsBudget : ℚ) < directJetCommonOrderSum (2^30) 320739978 134217728 134217728 227 3
    rw [ThirdOrderAllWidthLists.common_eq, commonStage₂]
    norm_num [dimensionSensitiveIncidenceProduct, blsBudget]
  · show (blsBudget : ℚ) < directJetCommonOrderSum (2^30) 214238499 67108864 67108864 293 3
    rw [ThirdOrderAllWidthLists.common_eq, commonStage₃]
    norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

/-! ### The budget `2^127`: every prime `p ≥ 2^255` -/

/-- The four tiered order-three profiles for the budget `2^127`, in descending rate order. -/
def profiles : Fin 4 → Profile
  | 0 => ⟨536870912,729497339,106,59,144,23511945,25245758786088400⟩
  | 1 => ⟨268435456,483308326,101,80,181,43184061,46368532537729605⟩
  | 2 => ⟨134217728,320662563,97,93,231,56390345,60548672004780100⟩
  | 3 => ⟨67108864,214174343,94,104,299,69178786,74280155959912437⟩

set_option maxRecDepth 100000 in
private theorem block₀ : fastBlock 106 59 144 = 23511945 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₁ : fastBlock 101 80 181 = 43184061 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₂ : fastBlock 97 93 231 = 56390345 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₃ : fastBlock 94 104 299 = 69178786 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₀ :
    fastSource (536870912-1) (106*729497339) 59 144 = 25245758786088400 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₁ :
    fastSource (268435456-1) (101*483308326) 80 181 = 46368532537729605 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₂ :
    fastSource (134217728-1) (97*320662563) 93 231 = 60548672004780100 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₃ :
    fastSource (67108864-1) (94*214174343) 104 299 = 74280155959912437 := by decide +kernel

private theorem top₀ : sumTo (fun i => (144 - i) * (1 + 2*536870912*(144 - i - 1))^3) (59/3) =
    7716483939941520980196205352372406789 := by decide +kernel

private theorem top₁ : sumTo (fun i => (181 - i) * (1 + 2*268435456*(181 - i - 1))^3) (80/3) =
    3224097772815577850203539067098894621 := by decide +kernel

private theorem top₂ : sumTo (fun i => (231 - i) * (1 + 2*134217728*(231 - i - 1))^3) (93/3) =
    1300555495757183252546911240542231080 := by decide +kernel

private theorem top₃ : sumTo (fun i => (299 - i) * (1 + 2*67108864*(299 - i - 1))^3) (104/3) =
    521808751607410505624271089823655301 := by decide +kernel

private theorem low₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (144+1) =
    123354069375935883289569480 := by decide +kernel

private theorem low₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (181+1) =
    77050992192526592507920471 := by decide +kernel

private theorem low₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (231+1) =
    51145138537926115008211116 := by decide +kernel

private theorem low₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (299+1) =
    35914536195209764746080050 := by decide +kernel

private theorem charge₀ :
    tieredSum (2^30) 729497339 536870912 536870912 144 (59/3) 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [tiered_eq, top₀, low₀]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem charge₁ :
    tieredSum (2^30) 483308326 268435456 268435456 181 (80/3) 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [tiered_eq, top₁, low₁]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem charge₂ :
    tieredSum (2^30) 320662563 134217728 134217728 231 (93/3) 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [tiered_eq, top₂, low₂]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem charge₃ :
    tieredSum (2^30) 214174343 67108864 67108864 299 (104/3) 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [tiered_eq, top₃, low₃]
  norm_num [dimensionSensitiveIncidenceProduct]

/-- All four tiered profiles certify the budget `2^127`. -/
theorem sound (i : Fin 4) : TieredSound (profiles i) (2^127) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans block₀,
      (fastSource_eq' (by decide) (by decide)).symm.trans source₀, by decide, charge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans block₁,
      (fastSource_eq' (by decide) (by decide)).symm.trans source₁, by decide, charge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans block₂,
      (fastSource_eq' (by decide) (by decide)).symm.trans source₂, by decide, charge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq' (by decide) (by decide) (by decide)).symm.trans block₃,
      (fastSource_eq' (by decide) (by decide)).symm.trans source₃, by decide, charge₃⟩

/-- At length `2^30`, every prime `p ≥ 2^255` gives the integer 128-bit list budget
`⌊p/2^128⌋` at the four tiered radii and all widths. -/
theorem production_budget {p : ℕ} [Fact p.Prime] (hp : 2^255 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := profiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((sound i).all_width dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^127*2^128 ≤ 2^255).trans hp)

/-- The certified error counts and message dimensions of the four tiered `2^127` profiles. -/
theorem errors (i : Fin 4) :
    2^30 - (profiles i).A = ![344244485, 590433498, 753079261, 859567481] i ∧
      (profiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

/-- What the tiered charge adds to `ThirdOrderAllWidthLists`, in errors. -/
theorem gain (i : Fin 4) :
    2^30 - (blsProfiles i).A = 2^30 - (ThirdOrderAllWidthLists.blsProfiles i).A +
        ![475452, 555148, 536351, 544565] i ∧
      2^30 - (profiles i).A = 2^30 - (ThirdOrderAllWidthLists.profiles i).A +
        ![452509, 536016, 513970, 518288] i := by
  fin_cases i <;> decide

end ProximityGap.ThirdOrderTieredLists

#print axioms ProximityGap.ThirdOrderTieredLists.countBelow3_eq_fast'

#print axioms ProximityGap.ThirdOrderTieredLists.TieredSound.scalar

#print axioms ProximityGap.ThirdOrderTieredLists.TieredSound.all_width

#print axioms ProximityGap.ThirdOrderTieredLists.bls_sound

#print axioms ProximityGap.ThirdOrderTieredLists.bls_production

#print axioms ProximityGap.ThirdOrderTieredLists.bls_errors

#print axioms ProximityGap.ThirdOrderTieredLists.common_exceeds

#print axioms ProximityGap.ThirdOrderTieredLists.sound

#print axioms ProximityGap.ThirdOrderTieredLists.production_budget

#print axioms ProximityGap.ThirdOrderTieredLists.errors

#print axioms ProximityGap.ThirdOrderTieredLists.gain
