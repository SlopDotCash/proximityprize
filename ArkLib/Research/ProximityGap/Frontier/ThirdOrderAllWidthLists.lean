/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderOriginBlocks
import ArkLib.Research.ProximityGap.Frontier.BlsScalarSubgroup
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CurveCertificate
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.Capacity.CodewordBound
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved.AgreementBounds

/-! # All-width order-three list bounds at length `2^30`

Constant received curves have challenge height zero, so an order-three partition profile
only needs a strict column surplus `n · rank < #support`. The rank comes from
`ThirdOrderOriginBlocks.origin_rank` and the support from `source_card_lower`. The actual
separant-stage list bound, summed by the common-order estimate
(`exists_closePolynomial_list_of_curve_certificate_actualStages` and
`directJetStageCharge_sum_le_commonOrderSum`), bounds the list over every field of
characteristic zero or at least `2^30`; the rational-function-field transfer then bounds every
interleaving width over a prime field.

The block and source counts are replayed in the kernel through a closed form `fastBelow3`
(Gaussian-binomial inclusion–exclusion over `fullBelow l = ⌊(2l³+15l²+30l+25)/72⌋`). Its
agreement with `countBelow3` on the needed range is itself a kernel replay of the recurrence
`countBelow3_succ`; no general identity for the closed form is assumed.

## Main statements

* `countBelow3_eq_fast`: `countBelow3 t l = fastBelow3 t l` for `t ≤ 255`, `l < 170`.
* `Profile.Sound.scalar`, `Profile.Sound.all_width`: a profile whose arithmetic side conditions
  hold for the budget `B` bounds every list at radius `1 - A/2^30` by `B`, over every field of
  characteristic `0` or at least `2^30` and every injective domain of size `2^30`, and over every
  prime field at every interleaving width.
* `production_budget`: for every prime `p ≥ 2^255`, the lists of `profiles` are at most
  `⌊p/2^128⌋` at 343,791,976 / 589,897,482 / 752,565,291 / 859,049,193 errors (`errors`).
* `bls_production`: for every prime `p` at least the BLS12-381 scalar prime, the lists of
  `blsProfiles` are at most `⌊p/2^128⌋` at 343,717,677 / 589,792,334 / 752,465,495 /
  858,958,760 errors (`bls_errors`).
-/
namespace ProximityGap.ThirdOrderAllWidthLists
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts

/-! ### Kernel-evaluable sums and checks -/

/-- A left-to-right sum over `0, …, n-1`, evaluated by structural recursion. -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- A Boolean test of `p` on `a, …, a+n-1`. -/
def allFrom (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allFrom p a n && p (a+n)

theorem allFrom_spec {p : ℕ → Bool} {a n : ℕ} (h : allFrom p a n = true) :
    ∀ i, a ≤ i → i < a+n → p i = true := by
  induction n with
  | zero => intro i h₁ h₂; omega
  | succ n ih =>
    intro i h₁ h₂
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hi : i < a+n
    · exact ih h.1 i h₁ hi
    · obtain rfl : i = a+n := by omega
      exact h.2

/-- The number of triples `(a,b,c)` with `a+2b+3c < l`, with no degree cutoff. -/
def fullBelow (l : ℕ) : ℕ := (2*(l*l*l) + 15*(l*l) + 30*l + 25)/72

/-- The Gaussian-binomial inclusion–exclusion for `countBelow3`, written piecewise so that
only nonvanishing terms are evaluated. It serves only for kernel replay. -/
def fastBelow3 (t l : ℕ) : ℕ :=
  if l ≤ t+1 then fullBelow l
  else if l ≤ 2*t+3 then
    fullBelow l - (fullBelow (l-(t+1)) + fullBelow (l-(t+2)) + fullBelow (l-(t+3)))
  else if l ≤ 3*t then
    (fullBelow l + fullBelow (l-(2*t+3)) + fullBelow (l-(2*t+4)) + fullBelow (l-(2*t+5))) -
      (fullBelow (l-(t+1)) + fullBelow (l-(t+2)) + fullBelow (l-(t+3)))
  else (t+1)*(t+2)*(t+3)/6

/-- One row of the recurrence check: `fastBelow3` obeys `countBelow3_succ` at degree `t+1`. -/
def rowCheck (t : ℕ) : Bool :=
  allFrom (fun l => fastBelow3 (t+1) l == countBelow (t+1) l + fastBelow3 t (l-3)) 0 170

theorem base_check : allFrom (fun l => fastBelow3 0 l == countBelow 0 l) 0 170 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check₀ : allFrom rowCheck 0 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check₁ : allFrom rowCheck 64 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check₂ : allFrom rowCheck 128 64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_check₃ : allFrom rowCheck 192 63 = true := by decide +kernel

theorem rowCheck_ok {t : ℕ} (ht : t < 255) : rowCheck t = true := by
  rcases (show t < 64 ∨ (64 ≤ t ∧ t < 128) ∨ (128 ≤ t ∧ t < 192) ∨ (192 ≤ t ∧ t < 255) by omega)
    with h|h|h|h
  · exact allFrom_spec rows_check₀ t (Nat.zero_le _) (by omega)
  · exact allFrom_spec rows_check₁ t h.1 (by omega)
  · exact allFrom_spec rows_check₂ t h.1 (by omega)
  · exact allFrom_spec rows_check₃ t h.1 (by omega)

/-- On the range used by the profiles, the closed form is the literal count. -/
theorem countBelow3_eq_fast : ∀ t ≤ 255, ∀ l < 170, countBelow3 t l = fastBelow3 t l := by
  intro t
  induction t with
  | zero =>
    intro _ l hl
    rw [countBelow3_zero_left]
    exact (beq_iff_eq.mp (allFrom_spec base_check l (Nat.zero_le _) (by omega))).symm
  | succ t ih =>
    intro ht l hl
    rw [countBelow3_succ, ih (by omega) (l-3) (by omega)]
    exact (beq_iff_eq.mp (allFrom_spec (rowCheck_ok (t := t) (by omega)) l
      (Nat.zero_le _) (by omega))).symm

/-- The block budget through `fastBelow3`, restricted to blocks with a nonempty row range. -/
def fastBlock (m W v : ℕ) : ℕ :=
  sumTo (fun t => sumTo (fun z =>
    min (fastBelow3 t (W+m-(z+t)) - fastBelow3 t (W-(z+t)))
      (fastBelow3 t (W+1) - fastBelow3 t (W-z))) (W+m-t)) (v+1)

theorem fastBlock_eq {m W v : ℕ} (hv : v ≤ 255) (hW : W+m < 170) (hm : 1 ≤ m) :
    fastBlock m W v = blockBudget m W v := by
  rw [fastBlock, sumTo_eq, blockBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [sumTo_eq, ← sum_subset (range_mono (Nat.sub_le (W+m) t)) ?_]
  · apply sum_congr rfl
    intro z hz
    rw [mem_range] at hz
    rw [countBelow3_eq_fast t (by omega) (W+m-(z+t)) (by omega),
      countBelow3_eq_fast t (by omega) (W-(z+t)) (by omega),
      countBelow3_eq_fast t (by omega) (W+1) (by omega),
      countBelow3_eq_fast t (by omega) (W-z) (by omega)]
  · intro z _ hz
    rw [mem_range, not_lt] at hz
    simp only [show W+m-(z+t) = 0 by omega, countBelow3_zero, Nat.zero_sub, Nat.zero_min]

/-- The source budget through `fastBelow3`. -/
def fastSource (D L W v : ℕ) : ℕ :=
  sumTo (fun t => fastBelow3 t (W+1) * (L-D*t)) (v+1)

theorem fastSource_eq {D L W v : ℕ} (hv : v ≤ 255) (hW : W+1 < 170) :
    fastSource D L W v = sourceBudget D L W v := by
  rw [fastSource, sumTo_eq, sourceBudget]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [countBelow3_eq_fast t (by omega) (W+1) hW]

/-- The common-order sum factors through one natural stage sum. -/
theorem common_eq (n A k K v : ℕ) :
    directJetCommonOrderSum n A k K v 3 =
      dimensionSensitiveIncidenceProduct n A k 1 3 *
        ((sumTo (fun j => j*(1+2*K*(j-1))^3) (v+1) : ℕ) : ℚ) := by
  rw [directJetCommonOrderSum, sumTo_eq, Nat.cast_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

/-! ### Sound profiles -/

/-- An order-three list profile at length `2^30`: message dimension `k`, agreement `A`,
multiplicity `m`, derivative budget `W`, jet cap `v`, per-site rank bound `r` and source
lower bound `N`. The coarse degree is `k-1` and the cutoff is `m·A`. -/
structure Profile where
  k : ℕ
  A : ℕ
  m : ℕ
  W : ℕ
  v : ℕ
  r : ℕ
  N : ℕ
  deriving DecidableEq

/-- The arithmetic side conditions under which a profile certifies the list budget `B`. -/
structure Profile.Sound (c : Profile) (B : ℕ) : Prop where
  kA : c.k ≤ c.A
  An : c.A ≤ 2^30
  four : 4 ≤ c.k
  kn : c.k ≤ 2^30
  vn : c.v < 2^30
  cut : c.m*c.A ≤ (c.k-1)*(c.v+1)
  block : blockBudget c.m c.W c.v = c.r
  source : sourceBudget (c.k-1) (c.m*c.A) c.W c.v = c.N
  surplus : 2^30*c.r < c.N
  budget : directJetCommonOrderSum (2^30) c.A c.k c.k c.v 3 ≤ (B:ℚ)

/-- Over characteristic zero or characteristic at least `2^30`, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem Profile.Sound.scalar {c : Profile} {B : ℕ} (h : c.Sound B) {F : Type} [Field F]
    (hchar : ringChar F = 0 ∨ 2^30 ≤ ringChar F) (dom : Fin (2^30) ↪ F) :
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
  obtain ⟨cert⟩ := certificate_of_origin_rank (ℓ := 0) hD
    (show ((c.m*c.A:ℕ):ℝ) ≤ ((c.m*c.A:ℕ):ℝ) from le_rfl)
    (show c.k ≤ c.k-1+1 by omega) dom (fun x => Polynomial.C (f x)) (by intro x; simp)
    hv rank (h.surplus.trans_le lower)
  have ch : ringChar F=0 ∨ max (c.k-1) (max 3 c.v) < ringChar F := by
    apply hchar.imp_right
    intro hp
    have h₁ : c.k-1 < 2^30 := (Nat.sub_lt (by have := h.four; omega) one_pos).trans_le h.kn
    have h₃ : 3 < 2^30 := by norm_num
    exact max_lt (h₁.trans_le hp) (max_lt (h₃.trans_le hp) (h.vn.trans_le hp))
  obtain ⟨stages, terminal, list, hchain, hlist, _, hactual⟩ :=
    exists_closePolynomial_list_of_curve_certificate_actualStages dom f cert h.kA ch
  have hweight := (cert.specialization_sound (RingHom.id F) (0 : F)).2.1
  have hcommon := directJetStageCharge_sum_le_commonOrderSum hchain (2^30) c.A c.k
    (max c.k (3+1)) c.v h.An hweight
  have hK : max c.k (3+1) = c.k := max_eq_left h.four
  have hsame : directJetCommonOrderSum (2^30) c.A c.k (max c.k (3+1)) c.v 3 =
      directJetCommonOrderSum (2^30) c.A c.k c.k c.v 3 := by rw [hK]
  have hq : (list.card : ℚ) ≤ B := hactual.trans (hcommon.trans (hsame.trans_le h.budget))
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over every prime field admitting the sites, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem Profile.Sound.all_width {c : Profile} {B : ℕ} (h : c.Sound B) {p : ℕ} [Fact p.Prime]
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  let φ := algebraMap (ZMod p) (RatFunc (ZMod p))
  have hp : 2^30≤p := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod p))=p := ringChar.eq _ p
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hp.trans_eq ch.symm)) (dom.trans ⟨φ,φ.injective⟩))

/-! ### The budget `2^127`: every prime `p ≥ 2^255` -/

/-- The four order-three list profiles for the budget `2^127`, in descending rate order. -/
def profiles : Fin 4 → Profile
  | 0 => ⟨536870912,729949848,93,52,126,12677501,13612363055480517⟩
  | 1 => ⟨268435456,483844342,89,70,160,23026273,24724272426832497⟩
  | 2 => ⟨134217728,321176533,85,81,203,29278661,31437723069603956⟩
  | 3 => ⟨67108864,214692631,80,89,255,32055936,34419799556982570⟩

set_option maxRecDepth 100000 in
private theorem block₀ : fastBlock 93 52 126 = 12677501 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₁ : fastBlock 89 70 160 = 23026273 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₂ : fastBlock 85 81 203 = 29278661 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₃ : fastBlock 80 89 255 = 32055936 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₀ :
    fastSource (536870912-1) (93*729949848) 52 126 = 13612363055480517 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₁ :
    fastSource (268435456-1) (89*483844342) 70 160 = 24724272426832497 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₂ :
    fastSource (134217728-1) (85*321176533) 81 203 = 31437723069603956 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₃ :
    fastSource (67108864-1) (80*214692631) 89 255 = 34419799556982570 := by decide +kernel

private theorem stage₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^3) (126+1) =
    7784479670897170992146725883766382401 := by decide +kernel

private theorem stage₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^3) (160+1) =
    3219727876697496917178605386474730064 := by decide +kernel

private theorem stage₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^3) (203+1) =
    1325374330121140227459084551698010338 := by decide +kernel

private theorem stage₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^3) (255+1) =
    518824954722470645918367919875587968 := by decide +kernel

private theorem budget₀ :
    directJetCommonOrderSum (2^30) 729949848 536870912 536870912 126 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [common_eq, stage₀]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem budget₁ :
    directJetCommonOrderSum (2^30) 483844342 268435456 268435456 160 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [common_eq, stage₁]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem budget₂ :
    directJetCommonOrderSum (2^30) 321176533 134217728 134217728 203 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [common_eq, stage₂]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem budget₃ :
    directJetCommonOrderSum (2^30) 214692631 67108864 67108864 255 3 ≤ ((2^127:ℕ):ℚ) := by
  rw [common_eq, stage₃]
  norm_num [dimensionSensitiveIncidenceProduct]

/-- All four profiles certify the budget `2^127`. -/
theorem sound (i : Fin 4) : (profiles i).Sound (2^127) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans block₀,
      (fastSource_eq (by decide) (by decide)).symm.trans source₀, by decide, budget₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans block₁,
      (fastSource_eq (by decide) (by decide)).symm.trans source₁, by decide, budget₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans block₂,
      (fastSource_eq (by decide) (by decide)).symm.trans source₂, by decide, budget₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans block₃,
      (fastSource_eq (by decide) (by decide)).symm.trans source₃, by decide, budget₃⟩

/-- Over characteristic zero or at least `2^30`, on every injective domain of size `2^30`, the
list at the closed radius of each profile has at most `2^127` members. -/
theorem scalar {F : Type} [Field F] (i : Fin 4)
    (hchar : ringChar F = 0 ∨ 2^30 ≤ ringChar F) (dom : Fin (2^30) ↪ F) :
    let c := profiles i
    Code.Lambda (code dom c.k : Set (Fin (2^30) → F)) (1-(c.A:ℝ)/2^30) ≤ ((2^127:ℕ):ℕ∞) :=
  (sound i).scalar hchar dom

/-- Over every prime field, every center and every interleaving width. -/
theorem all_width {p : ℕ} [Fact p.Prime] (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := profiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((2^127:ℕ):ℕ∞) :=
  (sound i).all_width dom width

/-- At length `2^30`, every prime `p ≥ 2^255` gives the integer 128-bit list budget
`⌊p/2^128⌋` at all four radii and all widths. -/
theorem production_budget {p : ℕ} [Fact p.Prime] (hp : 2^255 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := profiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply (all_width i dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^127*2^128 ≤ 2^255).trans hp)

/-- The certified error counts and message dimensions of the four profiles. -/
theorem errors (i : Fin 4) :
    2^30 - (profiles i).A = ![343791976, 589897482, 752565291, 859049193] i ∧
      (profiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

/-! ### The budget `⌊P_BLS/2^128⌋`: every prime `p` at least the BLS12-381 scalar prime -/

/-- The integer 128-bit budget of the BLS12-381 scalar field. -/
def blsBudget : ℕ := 154095187621958656428822154526901524485

theorem blsBudget_eq : blsBudget = BlsScalarSubgroup.P/2^128 := by decide

/-- The four order-three list profiles for the BLS budget, in descending rate order. -/
def blsProfiles : Fin 4 → Profile
  | 0 => ⟨536870912,730024147,91,51,123,11486325,12333347557410909⟩
  | 1 => ⟨268435456,483949490,87,68,156,20328730,21827807712969495⟩
  | 2 => ⟨134217728,321276329,83,79,198,26016628,27935141694238954⟩
  | 3 => ⟨67108864,214783064,78,86,249,27723852,29768259634360800⟩

set_option maxRecDepth 100000 in
private theorem blsBlock₀ : fastBlock 91 51 123 = 11486325 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₁ : fastBlock 87 68 156 = 20328730 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₂ : fastBlock 83 79 198 = 26016628 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsBlock₃ : fastBlock 78 86 249 = 27723852 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₀ :
    fastSource (536870912-1) (91*730024147) 51 123 = 12333347557410909 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₁ :
    fastSource (268435456-1) (87*483949490) 68 156 = 21827807712969495 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₂ :
    fastSource (134217728-1) (83*321276329) 79 198 = 27935141694238954 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₃ :
    fastSource (67108864-1) (78*214783064) 86 249 = 29768259634360800 := by decide +kernel

private theorem blsStage₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^3) (123+1) =
    6899143011533008914274116845097197002 := by decide +kernel

private theorem blsStage₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^3) (156+1) =
    2836310820119760792395600346273034198 := by decide +kernel

private theorem blsStage₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^3) (198+1) =
    1169811573211215354750257823511235829 := by decide +kernel

private theorem blsStage₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^3) (249+1) =
    460537357454596402677507017827973525 := by decide +kernel

private theorem blsCharge₀ :
    directJetCommonOrderSum (2^30) 730024147 536870912 536870912 123 3 ≤ (blsBudget:ℚ) := by
  rw [common_eq, blsStage₀]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₁ :
    directJetCommonOrderSum (2^30) 483949490 268435456 268435456 156 3 ≤ (blsBudget:ℚ) := by
  rw [common_eq, blsStage₁]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₂ :
    directJetCommonOrderSum (2^30) 321276329 134217728 134217728 198 3 ≤ (blsBudget:ℚ) := by
  rw [common_eq, blsStage₂]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

private theorem blsCharge₃ :
    directJetCommonOrderSum (2^30) 214783064 67108864 67108864 249 3 ≤ (blsBudget:ℚ) := by
  rw [common_eq, blsStage₃]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

/-- All four BLS profiles certify the BLS budget. -/
theorem bls_sound (i : Fin 4) : (blsProfiles i).Sound blsBudget := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₀,
      (fastSource_eq (by decide) (by decide)).symm.trans blsSource₀, by decide, blsCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₁,
      (fastSource_eq (by decide) (by decide)).symm.trans blsSource₁, by decide, blsCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₂,
      (fastSource_eq (by decide) (by decide)).symm.trans blsSource₂, by decide, blsCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₃,
      (fastSource_eq (by decide) (by decide)).symm.trans blsSource₃, by decide, blsCharge₃⟩

/-- For every prime `p` at least the BLS12-381 scalar prime, at length `2^30`, the BLS
profiles give the integer 128-bit list budget `⌊p/2^128⌋` at all four radii and all widths. -/
theorem bls_production {p : ℕ} [Fact p.Prime] (hp : BlsScalarSubgroup.P ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := blsProfiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((bls_sound i).all_width dom width).trans
  rw [blsBudget_eq]
  exact_mod_cast Nat.div_le_div_right hp

/-- The certified error counts and message dimensions of the four BLS profiles. -/
theorem bls_errors (i : Fin 4) :
    2^30 - (blsProfiles i).A = ![343717677, 589792334, 752465495, 858958760] i ∧
      (blsProfiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

end ProximityGap.ThirdOrderAllWidthLists

#print axioms ProximityGap.ThirdOrderAllWidthLists.countBelow3_eq_fast

#print axioms ProximityGap.ThirdOrderAllWidthLists.Profile.Sound.scalar

#print axioms ProximityGap.ThirdOrderAllWidthLists.Profile.Sound.all_width

#print axioms ProximityGap.ThirdOrderAllWidthLists.sound

#print axioms ProximityGap.ThirdOrderAllWidthLists.scalar

#print axioms ProximityGap.ThirdOrderAllWidthLists.all_width

#print axioms ProximityGap.ThirdOrderAllWidthLists.production_budget

#print axioms ProximityGap.ThirdOrderAllWidthLists.errors

#print axioms ProximityGap.ThirdOrderAllWidthLists.bls_sound

#print axioms ProximityGap.ThirdOrderAllWidthLists.bls_production

#print axioms ProximityGap.ThirdOrderAllWidthLists.bls_errors
