/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._G98CanonicalSlotCollisionDecoder
import ArkLib.Research.ProximityGap.Frontier._G97DepthFourEnergyWeld
import ArkLib.Research.ProximityGap.Frontier._G97RelativizedSectorBound
import ArkLib.Research.ProximityGap.Frontier._G87WDepthFourStepanovWeld
import ArkLib.Research.ProximityGap.Frontier._G101ExactSignedDepthWeld

/-!
# FB (depth4-decoder lane, 2026-09-06): the depth-four collision sector is discharged

## The obligation

G96/G97 reduce the production prize hypothesis `DCEnergyBound G 110` to the per-depth
*centered* bounds of the maximal-cancellation ladder,

```text
q · depthFiber G 110 s  ≤  q · cap s  +  allPairsDepthFiber G 110 s      (s = 0, …, 110)
Σ_s cap s  ≤  219‼ · n^110                                               (n = 2^30, q = |F|),
```

and G97 discharges depths `0–3` by counting (`production_shallow_caps_affordable`).  Depth
four was recorded as the first open decoder-side sector: the elementary equal-sum fiber bound
`n^7` overshoots one full Wick budget by `2^2.09` even with the canonical `C(r,s)^2` envelope
(G82/G84/G89), and G95 proves the raw cardinalities cannot ALL fit, so the deep masses must be
the signed/relation-weighted quantities `q·fiber − population` (G101).  At depth four the
population allowance is negligible (`≤ 2^-122` of `q·cap₄`, see the probe), so the honest
depth-four obligation is the raw inequality `depthFiber G 110 4 ≤ cap₄` for an affordable
`cap₄`.

## The discharge

Four in-tree bricks were never welded after the `_G86SharpReconstructionIdentity` build repair
(DISPROOF_LOG `[466-G87P-G87W-g86-deferral]`):

1. **G98** — the canonical-slot decoder bounds the *actual* depth-`s` collision sector by
   `|EqualSumCorePair s| · C(r,s)^2 · (r−s)! · n^(r−s)` (this IS the sharp envelope the
   deferred weld was waiting for, and it is a theorem about the genuine sector);
2. **G97 (energy weld)** — `|EqualSumCorePair 4|` over the subgroup alphabet is exactly
   `Finset.addREnergy 4 G`;
3. **G87P** — `equalSumQuadPairs S = Σ_a quadCount(a)^2 ≤ (M+1)·n^6` with
   `M = max_{c≠0} pairCount S c` (elementary convolution split);
4. **G87W / G103F** — at production shape (`|S| = 2^30`, `x^(2^30) = 1` on `S`, `−S = S`,
   `2^41 ≤ p`) the two-relation Stepanov bound at `B = 2^11` gives `M ≤ 4·B^2 = 2^24`.

The one missing identity, `equalSumQuadPairs S = addREnergy 4 S`, is proved here
(`equalSumQuadPairs_eq_addREnergy_four`).  Composing:

```text
depthFiber G 110 4 ≤ |Sector₄| ≤ E₄(G) · C(110,4)^2 · 106! · n^106
                   ≤ (2^24+1) · n^6 · C(110,4)^2 · 106! · n^106  =: productionDepthFourCap,
```

and the kernel checks `10 · (shallowCaps₀₋₃ + productionDepthFourCap) ≤ 219‼ · n^110`:
depths `0–4` together consume less than one tenth of the Wick budget (exact:
`2^-3.9 + 2^-25.5`).

## Headline theorems

* `production_depth_four_collision_sector_absorbed` — the raw-cardinality depth-four analogue
  of G89's depth-three theorem: the genuine depth-four maximal-cancellation collision sector of
  the production subgroup fits one full Wick budget, with no analytic hypothesis.
* `production_centered_bound_four` / `production_actualDepthAnomaly_four_le` — the G96 centered
  and G101 signed forms of the depth-four obligation, with the explicit cap.
* `production_dcEnergyBound_of_deep_centered_bounds` — **the ladder now starts at depth five**:
  production `DCEnergyBound G 110` follows from centered bounds at depths `5 ≤ s ≤ 110` whose
  caps fit the explicit residual `219‼·n^110 − shallowCaps − productionDepthFourCap`
  (`≥ 9/10` of the budget).
* `depthFourCenteredBound_of_concentration` — the parameter-free reduction: at every `(F, G, r)`
  the depth-four centered bound follows from pair-sum concentration `M` with the explicit cap
  `(M+1)·|G|^6·C(r,4)^2·(r−4)!·|G|^(r−4)`.

## Honest scope

This closes the depth-four sector of the decoder ladder at the production point `(2^30, 110)`
(and, by the probe's `r`-scan, for every `r ≥ 106` at `n = 2^30`; at `r = 100` the same cap
overshoots by `2^5.5`, so the discharge is production-point-specific, not depth-uniform).  Depth
five is provably out of reach of the `(cardinality, pair-sum concentration)` input class (G102),
so the next sector is the genuine signed/relation-weighted wall.  `DCEnergyBound` at production
and the CORE remain OPEN / ON-BGK.  The subgroup facts `−G = G`, `x^(2^30) = 1`, `|G| = 2^30`
are hypotheses (as in G87W/G89); `rootSet_symm`/`rootSet_pow` discharge two of them for the
concrete root set, the cardinality being the standard cyclic-group root count.

Probe: `scripts/probes/fb_depth_four_sector.py`.  Tracker: SlopDotCash/proximityprize #164.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge

open Finset Fintype
open ArkLib.ProximityGap.SubgroupGaussSumMoment
open ArkLib.ProximityGap.DCEnergyCorrection
open ArkLib.ProximityGap.Frontier.G81FactorialPaddingWickAbsorption
open ArkLib.ProximityGap.Frontier.G87DepthFourPairSumReduction
open ArkLib.ProximityGap.Frontier.G87WDepthFourStepanovWeld
open ArkLib.ProximityGap.Frontier.G88EqualSumCorrectedDecoder
open ArkLib.ProximityGap.Frontier.G95CardinalityDeepCapNoGo
open ArkLib.ProximityGap.Frontier.G96DepthMomentWeld
open ArkLib.ProximityGap.Frontier.G97DepthFourEnergyWeld
open ArkLib.ProximityGap.Frontier.G97RelativizedSectorBound
open ArkLib.ProximityGap.Frontier.G98CanonicalSlotCollisionDecoder
open ArkLib.ProximityGap.Frontier.G100PerDepthCenteringCancellation
open ArkLib.ProximityGap.Frontier.G101ExactSignedDepthWeld

/-! ## Part 1 — the missing identity: `equalSumQuadPairs = addREnergy 4` -/

section EnergyIdentity

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The `r`-fold additive energy is the sum of the squared sum-fibers of the `r`-cube (G95's
internal identity, exported as a standalone lemma). -/
theorem addREnergy_eq_sum_sq_sumFiber (r : ℕ) (S : Finset G) :
    Finset.addREnergy r S =
      ∑ t : G, (#{v ∈ piFinset (fun _ : Fin r => S) | ∑ i, v i = t}) ^ 2 := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := {x ∈ (piFinset fun _ : Fin r => S) ×ˢ (piFinset fun _ : Fin r => S) |
        ∑ i, x.1 i = ∑ i, x.2 i})
    (t := (Finset.univ : Finset G)) (f := fun x => ∑ i, x.1 i)
    (fun x _ => Finset.mem_univ _)
  rw [Finset.addREnergy_def, hfib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hset :
      ({x ∈ (piFinset fun _ : Fin r => S) ×ˢ (piFinset fun _ : Fin r => S) |
            ∑ i, x.1 i = ∑ i, x.2 i}.filter
          fun x => ∑ i, x.1 i = t)
        = {v ∈ piFinset (fun _ : Fin r => S) | ∑ i, v i = t} ×ˢ
            {w ∈ piFinset (fun _ : Fin r => S) | ∑ i, w i = t} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, heq⟩, ht⟩
      exact ⟨⟨h1, ht⟩, h2, (heq.symm.trans ht)⟩
    · rintro ⟨⟨h1, ht1⟩, h2, ht2⟩
      exact ⟨⟨⟨h1, h2⟩, ht1.trans ht2.symm⟩, ht1⟩
  rw [hset, Finset.card_product, sq]

/-- The depth-four sum-fiber of the word cube is G87P's `quadCount`. -/
theorem card_sumFiber_four_eq_quadCount (S : Finset G) (a : G) :
    #{v ∈ piFinset (fun _ : Fin 4 => S) | ∑ i, v i = a} = quadCount S a := by
  unfold quadCount
  refine Finset.card_nbij' (fun v => ((v 0, v 1), (v 2, v 3)))
    (fun q => ![q.1.1, q.1.2, q.2.1, q.2.2]) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    have hS : ∀ i, v i ∈ S := mem_piFinset.mp hmem
    rw [Fin.sum_univ_four] at hsum
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hS 0, hS 1⟩, Finset.mem_product.mpr ⟨hS 2, hS 3⟩⟩
    · show v 0 + v 1 + (v 2 + v 3) = a
      rw [← hsum]
      abel
  · intro q hq
    obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨h12, h34⟩ := Finset.mem_product.mp hmem
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h34
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_piFinset.mpr fun i => ?_, ?_⟩)
    · fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · rw [Fin.sum_univ_four]
      show q.1.1 + q.1.2 + q.2.1 + q.2.2 = a
      rw [← hsum]
      abel
  · intro v _
    funext i
    fin_cases i <;> rfl
  · intro q _
    rfl

/-- **The identity closing the deferred weld.**  G87P's ordered equal-sum quadruple count is
exactly the four-fold additive energy counted by the G88/G97 core type. -/
theorem equalSumQuadPairs_eq_addREnergy_four (S : Finset G) :
    equalSumQuadPairs S = Finset.addREnergy 4 S := by
  rw [addREnergy_eq_sum_sq_sumFiber]
  unfold equalSumQuadPairs
  exact Finset.sum_congr rfl (fun a _ => by rw [card_sumFiber_four_eq_quadCount])

end EnergyIdentity

/-! ## Part 2 — the parameter-free depth-four reduction -/

section General

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Actual depth-four sector bound from pair-sum concentration.**  For every finite field,
subgroup alphabet `G`, and depth `r ≥ 4`: if `pairCount G c ≤ M` for all `c ≠ 0`, the genuine
depth-four maximal-cancellation collision sector has at most
`(M+1)·|G|^6·C(r,4)^2·(r−4)!·|G|^(r−4)` elements. -/
theorem card_depthFourSector_le_of_concentration (G : Finset F) {M : ℕ}
    (hM : ∀ c : F, c ≠ 0 → pairCount G c ≤ M) (r : ℕ) (hr : 4 ≤ r) :
    Fintype.card (MaxCancellationCollisionSector {x // x ∈ G} F (fun x => x.1) r 4) ≤
      (M + 1) * G.card ^ 6 * (r.choose 4) ^ 2 * (r - 4).factorial * G.card ^ (r - 4) := by
  have h := card_collisionSector_le_canonical {x // x ∈ G} F (fun x => x.1) r 4 hr
  rw [Fintype.card_coe, card_equalSumCorePair_subtype_eq_addREnergy,
    ← equalSumQuadPairs_eq_addREnergy_four] at h
  refine h.trans ?_
  have hJ := equalSumQuadPairs_le G hM
  calc
    equalSumQuadPairs G * (r.choose 4) ^ 2 * (r - 4).factorial * G.card ^ (r - 4)
        ≤ ((M + 1) * G.card ^ 6) * (r.choose 4) ^ 2 * (r - 4).factorial * G.card ^ (r - 4) := by
      gcongr
    _ = (M + 1) * G.card ^ 6 * (r.choose 4) ^ 2 * (r - 4).factorial * G.card ^ (r - 4) := by
      ring

/-- The depth-four fiber consumed by `DCEnergyBound` obeys the same concentration cap
(G97 bridge composed with the sector bound). -/
theorem depthFiber_four_le_of_concentration (G : Finset F) {M : ℕ}
    (hM : ∀ c : F, c ≠ 0 → pairCount G c ≤ M) (r : ℕ) (hr : 4 ≤ r) :
    depthFiber G r 4 ≤
      (M + 1) * G.card ^ 6 * (r.choose 4) ^ 2 * (r - 4).factorial * G.card ^ (r - 4) :=
  (depthFiber_le_sectorCard G r 4).trans (card_depthFourSector_le_of_concentration G hM r hr)

/-- **The depth-four sector obligation as a named Prop** — the `s = 4` instance of the G96
centered per-depth hypothesis with cap `cap`. -/
def DepthFourCenteredBound (G : Finset F) (r cap : ℕ) : Prop :=
  Fintype.card F * depthFiber G r 4 ≤ Fintype.card F * cap + allPairsDepthFiber G r 4

/-- **Reduction.**  Pair-sum concentration `M` implies the depth-four centered bound with the
explicit cap, at every `(F, G, r ≥ 4)`. -/
theorem depthFourCenteredBound_of_concentration (G : Finset F) {M : ℕ}
    (hM : ∀ c : F, c ≠ 0 → pairCount G c ≤ M) (r : ℕ) (hr : 4 ≤ r) :
    DepthFourCenteredBound G r
      ((M + 1) * G.card ^ 6 * (r.choose 4) ^ 2 * (r - 4).factorial * G.card ^ (r - 4)) :=
  (Nat.mul_le_mul_left _ (depthFiber_four_le_of_concentration G hM r hr)).trans
    (Nat.le_add_right _ _)

end General

/-! ## Part 3 — production instantiation over `ZMod p` -/

section Production

variable {p : ℕ} [Fact p.Prime] [NeZero p]

/-- **Production pair-sum concentration at the Stepanov value.**  For any symmetric subset of
`ZMod p` on which `x^(2^30) = 1`, with `2^41 ≤ p`: `pairCount G c ≤ 2^24` for every `c ≠ 0`
(G103F two-relation Stepanov bound at `B = 2^11`, via G87W's sum/shift identity). -/
theorem pairCount_le_stepanov_production (G : Finset (ZMod p))
    (hsym : ∀ x ∈ G, -x ∈ G) (hpow : ∀ x ∈ G, x ^ (2 ^ 30) = 1) (hp : 2 ^ 41 ≤ p) :
    ∀ c : ZMod p, c ≠ 0 → pairCount G c ≤ 2 ^ 24 := by
  intro c hc
  rw [pairCount_eq_collision G hsym c]
  calc
    (G.filter fun x => x - c ∈ G).card ≤ 4 * (2 ^ 11) ^ 2 :=
      ArkLib.ProximityGap.Frontier.G103FSubgroupCollisionBound.card_collision_le_four_sq
        (p := p) G (t := 2 ^ 30) (B := 2 ^ 11) (by norm_num) (by norm_num) (by norm_num)
        (by
          calc (2 ^ 30 : ℕ) * 2 ^ 11 = 2 ^ 41 := by norm_num
            _ ≤ p := hp)
        hpow hc
    _ = 2 ^ 24 := by norm_num

/-- The explicit production depth-four cap:
`(2^24+1) · n^6 · C(110,4)^2 · 106! · n^106` at `n = 2^30`. -/
def productionDepthFourCap : ℕ :=
  (2 ^ 24 + 1) * (2 ^ 30) ^ 6 * ((110 : ℕ).choose 4) ^ 2 * (110 - 4).factorial *
    (2 ^ 30) ^ (110 - 4)

/-- G97's shallow caps (depths `0–3`, core counts `1, n, n^3, n^5`). -/
def productionShallowCaps : ℕ :=
  correctedPadEnvelope (2 ^ 30) 110 1 0 +
    correctedPadEnvelope (2 ^ 30) 110 ((2 ^ 30) ^ (2 * 1 - 1)) 1 +
    correctedPadEnvelope (2 ^ 30) 110 ((2 ^ 30) ^ (2 * 2 - 1)) 2 +
    correctedPadEnvelope (2 ^ 30) 110 ((2 ^ 30) ^ (2 * 3 - 1)) 3

/-- The full production Wick budget `219‼ · (2^30)^110`. -/
def productionWick : ℕ := Nat.doubleFactorial (2 * 110 - 1) * (2 ^ 30) ^ 110

/-- **Kernel arithmetic.**  Depths `0–4` together consume less than one tenth of the production
Wick budget (exact: `2^-3.9 + 2^-25.5`). -/
theorem production_shallow_and_four_le_tenth_wick :
    10 * (productionShallowCaps + productionDepthFourCap) ≤ productionWick := by
  -- `unfold` first: on Lean v4.36 handing these closed-term definitions to `norm_num` as simp
  -- lemmas (or to `rw`) dies with "maximum recursion depth has been reached" even at
  -- `maxRecDepth 1000000`, while normalising the unfolded numeral expression is immediate.
  unfold productionShallowCaps productionDepthFourCap productionWick
  norm_num [correctedPadEnvelope, Nat.doubleFactorial, Nat.choose]

theorem production_depthFourCap_le_wick : productionDepthFourCap ≤ productionWick :=
  (Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_left _ (by norm_num)).trans production_shallow_and_four_le_tenth_wick)

/-- **Depth four is discharged at production (raw-cardinality form).**  The genuine depth-four
maximal-cancellation collision sector of the production subgroup fits one full Wick budget —
the depth-four analogue of G89's depth-three theorem, with no analytic hypothesis. -/
theorem production_depth_four_collision_sector_absorbed (G : Finset (ZMod p))
    (hsym : ∀ x ∈ G, -x ∈ G) (hpow : ∀ x ∈ G, x ^ (2 ^ 30) = 1)
    (hcard : G.card = 2 ^ 30) (hp : 2 ^ 41 ≤ p) :
    Fintype.card (MaxCancellationCollisionSector {x // x ∈ G} (ZMod p) (fun x => x.1) 110 4) ≤
      Nat.doubleFactorial (2 * 110 - 1) * (2 ^ 30) ^ 110 := by
  have h := card_depthFourSector_le_of_concentration G
    (pairCount_le_stepanov_production G hsym hpow hp) 110 (by norm_num)
  rw [hcard] at h
  exact h.trans production_depthFourCap_le_wick

/-- The production depth-four fiber obeys the explicit cap. -/
theorem production_depthFiber_four_le (G : Finset (ZMod p))
    (hsym : ∀ x ∈ G, -x ∈ G) (hpow : ∀ x ∈ G, x ^ (2 ^ 30) = 1)
    (hcard : G.card = 2 ^ 30) (hp : 2 ^ 41 ≤ p) :
    depthFiber G 110 4 ≤ productionDepthFourCap := by
  have h := depthFiber_four_le_of_concentration G
    (pairCount_le_stepanov_production G hsym hpow hp) 110 (by norm_num)
  rw [hcard] at h
  exact h

/-- **The depth-four centered bound (G96 form) at production**, with the explicit cap. -/
theorem production_centered_bound_four (G : Finset (ZMod p))
    (hsym : ∀ x ∈ G, -x ∈ G) (hpow : ∀ x ∈ G, x ^ (2 ^ 30) = 1)
    (hcard : G.card = 2 ^ 30) (hp : 2 ^ 41 ≤ p) :
    DepthFourCenteredBound G 110 productionDepthFourCap :=
  (Nat.mul_le_mul_left _ (production_depthFiber_four_le G hsym hpow hcard hp)).trans
    (Nat.le_add_right _ _)

/-- **The depth-four signed anomaly (G101 form) at production** is at most `q · cap₄`. -/
theorem production_actualDepthAnomaly_four_le (G : Finset (ZMod p))
    (hsym : ∀ x ∈ G, -x ∈ G) (hpow : ∀ x ∈ G, x ^ (2 ^ 30) = 1)
    (hcard : G.card = 2 ^ 30) (hp : 2 ^ 41 ≤ p) :
    actualDepthAnomaly G 110 4 ≤
      (Fintype.card (ZMod p) : ℤ) * (productionDepthFourCap : ℤ) := by
  unfold actualDepthAnomaly depthAnomaly
  have h := production_depthFiber_four_le G hsym hpow hcard hp
  have hz : (Fintype.card (ZMod p) : ℤ) * (depthFiber G 110 4 : ℤ) ≤
      (Fintype.card (ZMod p) : ℤ) * (productionDepthFourCap : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left (Fintype.card (ZMod p)) h
  have hnn : (0 : ℤ) ≤ (allPairsDepthFiber G 110 4 : ℤ) := Int.natCast_nonneg _
  linarith

/-- The production cap profile: G97's shallow envelopes at depths `0–3`, the explicit depth-four
cap, and an arbitrary profile `cap` from depth five on. -/
def productionCapProfile (cap : ℕ → ℕ) : ℕ → ℕ
  | 0 => correctedPadEnvelope (2 ^ 30) 110 1 0
  | 1 => correctedPadEnvelope (2 ^ 30) 110 ((2 ^ 30) ^ (2 * 1 - 1)) 1
  | 2 => correctedPadEnvelope (2 ^ 30) 110 ((2 ^ 30) ^ (2 * 2 - 1)) 2
  | 3 => correctedPadEnvelope (2 ^ 30) 110 ((2 ^ 30) ^ (2 * 3 - 1)) 3
  | 4 => productionDepthFourCap
  | s + 5 => cap (s + 5)

theorem sum_productionCapProfile (cap : ℕ → ℕ) :
    ∑ s ∈ Finset.range 111, productionCapProfile cap s =
      productionShallowCaps + productionDepthFourCap + ∑ s ∈ Finset.Ico 5 111, cap s := by
  rw [← Finset.sum_range_add_sum_Ico _ (show 5 ≤ 111 by norm_num)]
  have hdeep : ∑ s ∈ Finset.Ico 5 111, productionCapProfile cap s =
      ∑ s ∈ Finset.Ico 5 111, cap s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have h5 : 5 ≤ s := (Finset.mem_Ico.mp hs).1
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 5 := ⟨s - 5, by omega⟩
    rfl
  rw [hdeep]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, productionCapProfile,
    productionShallowCaps]

/-- **The production ladder now starts at depth five.**  For the production subgroup, the
prize hypothesis `DCEnergyBound G 110` follows from centered per-depth bounds at depths
`5 ≤ s ≤ 110` alone, provided their caps fit the explicit residual budget
`219‼·n^110 − shallowCaps − productionDepthFourCap` (at least `9/10` of the Wick budget by
`production_shallow_and_four_le_tenth_wick`).  Depths `0–3` are G97's counting discharge and
depth `4` is this file's. -/
theorem production_dcEnergyBound_of_deep_centered_bounds (G : Finset (ZMod p))
    (hsym : ∀ x ∈ G, -x ∈ G) (hpow : ∀ x ∈ G, x ^ (2 ^ 30) = 1)
    (hcard : G.card = 2 ^ 30) (hp : 2 ^ 41 ≤ p)
    (cap : ℕ → ℕ)
    (hdeep : ∀ s ∈ Finset.Ico 5 111,
      Fintype.card (ZMod p) * depthFiber G 110 s ≤
        Fintype.card (ZMod p) * cap s + allPairsDepthFiber G 110 s)
    (hcap : productionShallowCaps + productionDepthFourCap + ∑ s ∈ Finset.Ico 5 111, cap s ≤
      Nat.doubleFactorial (2 * 110 - 1) * (2 ^ 30) ^ 110) :
    DCEnergyBound G 110 := by
  apply dcEnergyBound_of_centered_depth_bounds G 110 (productionCapProfile cap)
  · intro s hs
    have hsr : s ≤ 110 := by
      have := Finset.mem_range.mp hs
      omega
    match s, hsr with
    | 0, _ =>
        have h := depthFiber_zero_le_envelope G (r := 110)
        rw [hcard] at h
        exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    | 1, _ =>
        have h := depthFiber_le_correctedPadEnvelope G (r := 110) (s := 1)
          (by norm_num) (by norm_num)
        rw [hcard] at h
        exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    | 2, _ =>
        have h := depthFiber_le_correctedPadEnvelope G (r := 110) (s := 2)
          (by norm_num) (by norm_num)
        rw [hcard] at h
        exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    | 3, _ =>
        have h := depthFiber_le_correctedPadEnvelope G (r := 110) (s := 3)
          (by norm_num) (by norm_num)
        rw [hcard] at h
        exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    | 4, _ => exact production_centered_bound_four G hsym hpow hcard hp
    | t + 5, hsr => exact hdeep (t + 5) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · show ∑ s ∈ Finset.range 111, productionCapProfile cap s ≤
      Nat.doubleFactorial (2 * 110 - 1) * G.card ^ 110
    rw [sum_productionCapProfile, hcard]
    exact hcap

end Production

/-! ## Part 4 — the concrete root set -/

section RootSet

variable (p : ℕ) [NeZero p]

/-- The adversarial order-`2^30` root set `{x : x^(2^30) = 1} ⊆ ZMod p`. -/
def rootSet : Finset (ZMod p) :=
  Finset.univ.filter fun x => x ^ (2 ^ 30) = 1

variable {p}

theorem rootSet_pow : ∀ x ∈ rootSet p, x ^ (2 ^ 30) = 1 := by
  intro x hx
  exact (Finset.mem_filter.mp hx).2

theorem rootSet_symm : ∀ x ∈ rootSet p, -x ∈ rootSet p := by
  intro x hx
  have hx' : x ^ (2 ^ 30) = 1 := rootSet_pow x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [Even.neg_pow ⟨2 ^ 29, by norm_num⟩, hx']

variable [Fact p.Prime]

/-- **Depth four discharged for the concrete root set**: only the standard cyclic-group root
count `|{x : x^(2^30) = 1}| = 2^30` (valid whenever `2^30 ∣ p − 1`) remains as a hypothesis. -/
theorem production_depth_four_rootSet_absorbed
    (hcard : (rootSet p).card = 2 ^ 30) (hp : 2 ^ 41 ≤ p) :
    Fintype.card (MaxCancellationCollisionSector {x // x ∈ rootSet p} (ZMod p)
      (fun x => x.1) 110 4) ≤
      Nat.doubleFactorial (2 * 110 - 1) * (2 ^ 30) ^ 110 :=
  production_depth_four_collision_sector_absorbed (rootSet p) rootSet_symm rootSet_pow hcard hp

/-- The ladder statement for the concrete root set. -/
theorem production_dcEnergyBound_rootSet_of_deep_centered_bounds
    (hcard : (rootSet p).card = 2 ^ 30) (hp : 2 ^ 41 ≤ p)
    (cap : ℕ → ℕ)
    (hdeep : ∀ s ∈ Finset.Ico 5 111,
      Fintype.card (ZMod p) * depthFiber (rootSet p) 110 s ≤
        Fintype.card (ZMod p) * cap s + allPairsDepthFiber (rootSet p) 110 s)
    (hcap : productionShallowCaps + productionDepthFourCap + ∑ s ∈ Finset.Ico 5 111, cap s ≤
      Nat.doubleFactorial (2 * 110 - 1) * (2 ^ 30) ^ 110) :
    DCEnergyBound (rootSet p) 110 :=
  production_dcEnergyBound_of_deep_centered_bounds (rootSet p) rootSet_symm rootSet_pow hcard hp
    cap hdeep hcap

end RootSet

end ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge

/-! ## Axiom audit -/
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.addREnergy_eq_sum_sq_sumFiber
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.equalSumQuadPairs_eq_addREnergy_four
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.card_depthFourSector_le_of_concentration
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.depthFourCenteredBound_of_concentration
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.pairCount_le_stepanov_production
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_shallow_and_four_le_tenth_wick
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_depth_four_collision_sector_absorbed
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_centered_bound_four
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_actualDepthAnomaly_four_le
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_dcEnergyBound_of_deep_centered_bounds
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_depth_four_rootSet_absorbed
#print axioms
  ArkLib.ProximityGap.Frontier.FBDepthFourSectorDischarge.production_dcEnergyBound_rootSet_of_deep_centered_bounds
