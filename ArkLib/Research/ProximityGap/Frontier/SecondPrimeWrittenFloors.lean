/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeConditionedPipeline
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeAnchoredPipeline
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-! # Second-prime MCA safety at rates `1/2` and `1/4` from head removal and conditioned surfaces

At length `n = 2^30` with bad-label budget `2^31` (the budget of the second designated prime),
this module proves MCA safety

* at rate `1/2` through **310,289,901** errors (`mcaDeltaStar ≥ 310,289,902 / 2^30`,
  `half_anchored_safety`, anchored triangle determinants), and also through `309,975,000` errors
  without anchors (`half_safety`);
* at rate `1/4` through **529,979,155** errors (`mcaDeltaStar ≥ 529,979,156 / 2^30`,
  `quarter_safety`),

on every injective evaluation domain of length `2^30` over a field with at least `2^31 * 2^128`
elements and characteristic above `1,405,343,170,630` (anchored rate `1/2`), `1,209,806,649,150`
(unanchored rate `1/2`) or `764,530,312,540` (rate `1/4`), at every positive interleaving width.
`second_prime_written_floor_rates` specializes the two headline statements to the literal
subgroup codes of `PrizeShapePrimeP30Second`.

The previous kernel-checked floors (`SecondPrimePolarSafety.second_prime_polar_rates`) were
`309,812,501` and `529,407,001`. The written floors of
`docs/research/proximity-gap/core-multiplicity-mca.md` (`313,250,001` and `534,425,001`) are not
reached; `docs/research/proximity-gap/second-prime-kernel-floors.md` lists the missing steps.

## Proof

`SecondPrimeConditionedPipeline.pipeline_badCount_le` (unanchored windows) and
`SecondPrimeAnchoredPipeline.anchored_pipeline_badCount_le` (anchored window) with:

* head removal threshold `H = ⌊e / 256⌋ + 1` at rate `1/2` and `H = ⌊e / 48⌋ + 1` at rate `1/4`,
  so every removed head has joint core at least `c = t - 255`, respectively `c = t - 47`; three
  such cores overflow the domain (`3c > n + 2d`), so three or more removed heads are collinear;
  fewer than `J` heads are removed (`J = 36` and `39` in the two rate-`1/2` windows, `40` at rate
  `1/4`);
* conditioning on `p = min(j, 6)` removed heads, one primary and one companion shape per `p`
  (drop `1` or `2` per owning core), all with positive interpolation surplus;
* residual nonlinear factors priced by `SecondPrimeLevelPrice.chainPrice` with a Veronese ladder:
  `levelsA` or `levelsB` in the unanchored rate-`1/2` window, and one ladder per `p`
  (`halfALevels p`, `quarterLevels p`) in the other two, whose top level is the largest `s` with
  `s (s - 1)` below the companion degree; in the anchored window the triangle with `min(p, 2)`
  removed heads as fixed rows (`SecondPrimeAnchoredPolar.anchored_component_cap_of_totalDegree_gt`)
  is a second price;
* every numerical hypothesis, including the allocation tables, checked by `decide +kernel`.

The integer mirror `scripts/probes/p2_written_floors/final_windows.py` reproduces every table:
the largest label counts are `2,146,468,999` (anchored rate `1/2`, at `p = 0`), `2,070,391,517`
(unanchored rate `1/2`, at `p = 5`) and `2,147,127,174` (rate `1/4`, at `p = 4`).
`frontier_search.py` and `frontier_bisect.py` in the same directory find no configuration of the
searched shapes and ladders one error later at either rate. That is the frontier of the search,
not a proved limit of the pipeline. The unbuilt probe
`scripts/probes/lean/SecondPrimeWrittenFloorsNegativeControl.lean` restates the binding entries
of both windows (accepted) and four hypotheses one error later (rejected by `decide +kernel`).
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimeWrittenFloors

open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open ArkLib.ProximityGap.Frontier.HalfPredecessorBadEventRichPointBridge
open ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly
open ArkLib.ProximityGap.Frontier.SecondPrimeResidualAccounting
open ArkLib.ProximityGap.Frontier.SecondPrimeConditionedPipeline
open ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPipeline
open scoped NNReal ENNReal

/-- Polar levels, outermost first. -/
def levelsA : List (ℕ × ℕ) := [(24, 20), (12, 10), (6, 5), (1, 1)]

/-- Polar levels, outermost first. -/
def levelsB : List (ℕ × ℕ) := [(32, 28), (16, 14), (8, 7), (4, 3), (1, 1)]

/-! ## Rate `1/2`, `309,975,000` errors -/

section HalfWindow

/-- Conditioned primaries at rate `1/2` (`p = 0, …, 6`). -/
def halfPrim : ℕ → Shape
  | 0 => ⟨24, 34, 321229, 0⟩
  | 1 => ⟨24, 33, 294351, 1⟩
  | 2 => ⟨24, 32, 272640, 1⟩
  | 3 => ⟨24, 31, 255963, 1⟩
  | 4 => ⟨24, 30, 244189, 1⟩
  | 5 => ⟨24, 29, 237185, 1⟩
  | _ => ⟨24, 28, 234818, 1⟩

/-- Conditioned companions at rate `1/2`. -/
def halfComp : ℕ → Shape
  | 0 => ⟨46, 65, 1180, 0⟩
  | 1 => ⟨48, 66, 1113, 2⟩
  | 2 => ⟨48, 64, 1063, 2⟩
  | 3 => ⟨48, 62, 1030, 2⟩
  | 4 => ⟨44, 58, 1000, 1⟩
  | 5 => ⟨44, 57, 968, 1⟩
  | _ => ⟨44, 56, 941, 1⟩

/-- Residual cutoffs at rate `1/2`. -/
def halfL : ℕ → ℕ
  | 0 => 20920005
  | 1 => 19463895
  | 2 => 17482976
  | 3 => 15901636
  | 4 => 14192962
  | 5 => 13547617
  | _ => 13176156

/-- Polar levels at rate `1/2`. -/
def halfLevels (p : ℕ) : List (ℕ × ℕ) := if p ≤ 3 then levelsB else levelsA

/-- Head caps at rate `1/2`. -/
def halfCap : ℕ → ℕ
  | 0 => 0
  | 1 => 309975001
  | 2 => 619950002
  | 3 => 929925003
  | 4 => 1239900004
  | 5 => 1361225532
  | _ => 1368061624

theorem half_heads : ∀ j < 36,
    headMass 1073741824 309975000 536870911 763766569 j ≤ halfCap (min j 6) := by
  decide +kernel

theorem half_shapes : ∀ p < 6 + 1,
    (halfPrim p).ok 1073741824 536870911 763766824 763766569 p ∧
      (halfComp p).ok 1073741824 536870911 763766824 763766569 p := by
  decide +kernel

theorem half_cuts : ∀ p < 6 + 1, 1210840 ≤ halfL p ∧
    (halfPrim p).b * (halfComp p).s + (halfComp p).b * (halfPrim p).s ≤ halfL p ∧
    1 ≤ (halfComp p).s ∧ (halfComp p).s < halfL p + 1 ∧
    ((halfComp p).s * (halfL p + 1 - (halfComp p).s) + 3 * (halfL p + 1) * ((halfComp p).s - 1)) *
        1073741824 <
      (halfL p + 1) * (halfL p + 1 - (halfComp p).s) * (763766824 - 536870911) := by
  decide +kernel

theorem half_char : ∀ p < 6 + 1,
    max ((2 * (halfPrim p).b - 2) * ((halfPrim p).weight 763766824 536870911 p - 1))
      (halfPrim p).b ≤ 1209806649150 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem half_table : ∀ p < 6 + 1, ∀ l < (halfPrim p).b + 1, ∀ b < l + 1,
    halfCap p + (halfPrim p).s ≤ 2147483648 ∧
    (0 < b → l * cost 1073741824 536870911 763766824 (halfL p) (halfPrim p) (halfComp p) p
        (halfLevels p) l b ≤ b * (2147483648 - (halfCap p + (halfPrim p).s))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/2` bad-scalar family cap `≤ 2^31` at `309,975,000` errors. -/
theorem half_badCount_le {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 763766824 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 1209806649150 < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  pipeline_badCount_le 1073741824 536870911 763766824 309975000 1210840 763766569 36 6 2147483648
    halfPrim halfComp halfL halfLevels halfCap fam hn ht (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) half_heads half_shapes half_cuts
    (fun p hp => (half_char p hp).trans_lt hchar) half_table

/-- Rate-`1/2` safety through `309,975,000` errors and `mcaDeltaStar ≥ 309,975,001 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem half_safety
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 1209806649150 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 29) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((309975000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((309975001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 29) (e := 309975000) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 763766824 ≤
      ⌈(1 - ((309975000 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact half_badCount_le _ hn ht hchar

end HalfWindow

/-! ## Rate `1/4`, `529,979,155` errors

Head threshold `H = ⌊e / 48⌋ + 1 = 11,041,233`, so `c = t - 47`. The binding level is `p = 4`.
Its entry `(34, 34)` leaves `356,474` labels below the budget. One error later the companion
`(39, 71, 883, 2)` no longer satisfies `Shape.ok`, and with the cheapest searched companion
`(38, 68, 884, 2)` that entry exceeds the budget (COMPUTED, `final_windows.py`,
`frontier_search.py`). -/

section QuarterWindow

/-- Conditioned primaries at rate `1/4` (`p = 0, …, 6`). -/
def quarterPrim : ℕ → Shape
  | 0 => ⟨19, 38, 203434, 0⟩
  | 1 => ⟨19, 37, 188013, 1⟩
  | 2 => ⟨19, 36, 174131, 1⟩
  | 3 => ⟨19, 35, 161748, 1⟩
  | 4 => ⟨19, 34, 150824, 1⟩
  | 5 => ⟨19, 33, 141318, 1⟩
  | _ => ⟨19, 32, 133190, 1⟩

/-- Conditioned companions at rate `1/4`. -/
def quarterComp : ℕ → Shape
  | 0 => ⟨38, 76, 1062, 0⟩
  | 1 => ⟨38, 74, 1009, 2⟩
  | 2 => ⟨38, 72, 962, 2⟩
  | 3 => ⟨38, 70, 920, 2⟩
  | 4 => ⟨39, 71, 883, 2⟩
  | 5 => ⟨40, 71, 852, 2⟩
  | _ => ⟨40, 68, 827, 2⟩

/-- Residual cutoffs at rate `1/4` (each at least the head threshold `11,041,233`). -/
def quarterL : ℕ → ℕ
  | 0 => 15501340
  | 1 => 13950295
  | 2 => 12572064
  | 3 => 11354560
  | 4 => 11041233
  | 5 => 11041233
  | _ => 11041233

/-- Polar levels at rate `1/4`, outermost first. The top level is the largest `s` with
`s (s - 1)` below the companion degree. -/
def quarterLevels : ℕ → List (ℕ × ℕ)
  | 0 => [(33, 24), (32, 23), (16, 11), (8, 6), (4, 3), (2, 2), (1, 1)]
  | 1 => [(32, 23), (31, 22), (15, 11), (7, 5), (3, 2), (1, 1)]
  | 2 => [(31, 22), (30, 21), (15, 11), (7, 5), (3, 2), (1, 1)]
  | 3 => [(30, 21), (18, 13), (10, 7), (6, 4), (3, 2), (1, 1)]
  | 4 => [(30, 21), (29, 21), (14, 10), (7, 5), (3, 2), (1, 1)]
  | 5 => [(29, 21), (17, 12), (10, 7), (6, 4), (3, 2), (1, 1)]
  | _ => [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]

/-- Head caps at rate `1/4`. -/
def quarterCap : ℕ → ℕ
  | 0 => 0
  | 1 => 529979156
  | 2 => 1059958312
  | 3 => 1569262470
  | 4 => 1664906488
  | 5 => 1712734132
  | _ => 1755741779

theorem quarter_heads : ∀ j < 40,
    headMass 1073741824 529979155 268435455 543762622 j ≤ quarterCap (min j 6) := by
  decide +kernel

theorem quarter_shapes : ∀ p < 6 + 1,
    (quarterPrim p).ok 1073741824 268435455 543762669 543762622 p ∧
      (quarterComp p).ok 1073741824 268435455 543762669 543762622 p := by
  decide +kernel

theorem quarter_cuts : ∀ p < 6 + 1, 11041233 ≤ quarterL p ∧
    (quarterPrim p).b * (quarterComp p).s + (quarterComp p).b * (quarterPrim p).s ≤ quarterL p ∧
    1 ≤ (quarterComp p).s ∧ (quarterComp p).s < quarterL p + 1 ∧
    ((quarterComp p).s * (quarterL p + 1 - (quarterComp p).s) +
        3 * (quarterL p + 1) * ((quarterComp p).s - 1)) * 1073741824 <
      (quarterL p + 1) * (quarterL p + 1 - (quarterComp p).s) * (543762669 - 268435455) := by
  decide +kernel

theorem quarter_char : ∀ p < 6 + 1,
    max ((2 * (quarterPrim p).b - 2) * ((quarterPrim p).weight 543762669 268435455 p - 1))
      (quarterPrim p).b ≤ 764530312540 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem quarter_table : ∀ p < 6 + 1, ∀ l < (quarterPrim p).b + 1, ∀ b < l + 1,
    quarterCap p + (quarterPrim p).s ≤ 2147483648 ∧
    (0 < b → l * cost 1073741824 268435455 543762669 (quarterL p) (quarterPrim p)
        (quarterComp p) p (quarterLevels p) l b ≤
      b * (2147483648 - (quarterCap p + (quarterPrim p).s))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/4` bad-scalar family cap `≤ 2^31` at `529,979,155` errors. -/
theorem quarter_badCount_le {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 543762669 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 764530312540 < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  pipeline_badCount_le 1073741824 268435455 543762669 529979155 11041233 543762622 40 6 2147483648
    quarterPrim quarterComp quarterL quarterLevels quarterCap fam hn ht (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) quarter_heads quarter_shapes
    quarter_cuts (fun p hp => (quarter_char p hp).trans_lt hchar) quarter_table

/-- Rate-`1/4` safety through `529,979,155` errors and `mcaDeltaStar ≥ 529,979,156 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_safety
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 764530312540 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((529979155 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((529979156 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 529979155) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 543762669 ≤
      ⌈(1 - ((529979155 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact quarter_badCount_le _ hn ht hchar

end QuarterWindow

/-! ## Rate `1/2`, `310,289,901` errors, with anchored triangle determinants

Head threshold `H = ⌊e / 256⌋ + 1 = 1,212,070`, so `c = t - 255`. The binding level is `p = 0`,
where no head is removed and no anchor is available: the order-`26` primary needs scalar degree
`1,026,607`, and the linear row `(36, 1)` (`36 L` with `L = 36 · 1456 + 58 · 1,026,607`) leaves
`1,014,649` labels below the budget. One error later the primary needs scalar degree `1,027,342`
and that row exceeds the budget; no searched companion or ladder repairs it (COMPUTED,
`final_windows.py`, `frontier_search.py`). -/

section HalfAnchoredWindow

/-- Conditioned primaries at rate `1/2` for the anchored window (`p = 0, …, 6`). -/
def halfAPrim : ℕ → Shape
  | 0 => ⟨26, 36, 1026607, 0⟩
  | 1 => ⟨27, 36, 202777, 1⟩
  | 2 => ⟨27, 35, 189086, 1⟩
  | 3 => ⟨27, 34, 178163, 1⟩
  | 4 => ⟨27, 33, 169939, 1⟩
  | 5 => ⟨27, 32, 164344, 1⟩
  | _ => ⟨27, 31, 161310, 1⟩

/-- Conditioned companions for the anchored rate-`1/2` window. -/
def halfAComp : ℕ → Shape
  | 0 => ⟨41, 58, 1456, 0⟩
  | 1 => ⟨51, 70, 1287, 2⟩
  | 2 => ⟨51, 68, 1232, 2⟩
  | 3 => ⟨53, 69, 1193, 2⟩
  | 4 => ⟨49, 65, 1167, 1⟩
  | 5 => ⟨49, 64, 1131, 1⟩
  | _ => ⟨46, 59, 1100, 1⟩

/-- Residual cutoffs for the anchored rate-`1/2` window. -/
def halfAL : ℕ → ℕ
  | 0 => 59595622
  | 1 => 14240722
  | 2 => 12900968
  | 3 => 12333809
  | 4 => 11084546
  | 5 => 10554208
  | _ => 9551390

/-- Polar levels for the anchored rate-`1/2` window, outermost first. The top level is the
largest `s` with `s (s - 1)` below the companion degree. -/
def halfALevels : ℕ → List (ℕ × ℕ)
  | 0 => [(38, 32), (19, 16), (9, 8), (4, 4), (2, 2), (1, 1)]
  | 1 => [(36, 31), (18, 15), (9, 8), (4, 4), (2, 2), (1, 1)]
  | 2 => [(35, 30), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | 3 => [(35, 30), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | 4 => [(34, 29), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | 5 => [(34, 29), (17, 15), (8, 7), (4, 4), (2, 2), (1, 1)]
  | _ => [(33, 28), (16, 14), (8, 7), (4, 4), (2, 2), (1, 1)]

/-- Head caps for the anchored rate-`1/2` window. -/
def halfACap : ℕ → ℕ
  | 0 => 0
  | 1 => 310289902
  | 2 => 620579804
  | 3 => 930869706
  | 4 => 1241159608
  | 5 => 1364096256
  | _ => 1372644856

theorem halfA_heads : ∀ j < 39,
    headMass 1073741824 310289901 536870911 763451668 j ≤ halfACap (min j 6) := by
  decide +kernel

theorem halfA_shapes : ∀ p < 6 + 1,
    (halfAPrim p).ok 1073741824 536870911 763451923 763451668 p ∧
      (halfAComp p).ok 1073741824 536870911 763451923 763451668 p := by
  decide +kernel

theorem halfA_cuts : ∀ p < 6 + 1, 1212070 ≤ halfAL p ∧
    (halfAPrim p).b * (halfAComp p).s + (halfAComp p).b * (halfAPrim p).s ≤ halfAL p ∧
    1 ≤ (halfAComp p).s ∧ (halfAComp p).s < halfAL p + 1 ∧
    ((halfAComp p).s * (halfAL p + 1 - (halfAComp p).s) +
        3 * (halfAL p + 1) * ((halfAComp p).s - 1)) * 1073741824 <
      (halfAL p + 1) * (halfAL p + 1 - (halfAComp p).s) * (763451923 - 536870911) := by
  decide +kernel

theorem halfA_char : ∀ p < 6 + 1,
    max ((2 * (halfAPrim p).b - 2) * ((halfAPrim p).weight 763451923 536870911 p - 1))
      (halfAPrim p).b ≤ 1405343170630 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem halfA_table : ∀ p < 6 + 1, ∀ l < (halfAPrim p).b + 1, ∀ b < l + 1,
    halfACap p + (halfAPrim p).s ≤ 2147483648 ∧
    (0 < b → l * costA 1073741824 536870911 763451923 763451668 (halfAL p) (halfAPrim p)
        (halfAComp p) p (halfALevels p) l b ≤
      b * (2147483648 - (halfACap p + (halfAPrim p).s))) := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Rate-`1/2` bad-scalar family cap `≤ 2^31` at `310,289,901` errors. -/
theorem halfA_badCount_le {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 763451923 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 1405343170630 < ringChar F) :
    fam.G.card ≤ 2147483648 :=
  anchored_pipeline_badCount_le 1073741824 536870911 763451923 310289901 1212070 763451668 39 6
    2147483648 halfAPrim halfAComp halfAL halfALevels halfACap fam hn ht (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) halfA_heads halfA_shapes
    halfA_cuts (fun p hp => (halfA_char p hp).trans_lt hchar) halfA_table

/-- Rate-`1/2` safety through `310,289,901` errors and `mcaDeltaStar ≥ 310,289,902 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem half_anchored_safety
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 1405343170630 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 29) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((310289901 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((310289902 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  refine safety_of_badCount_le (k := 2 ^ 29) (e := 310289901) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 763451923 ≤
      ⌈(1 - ((310289901 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact halfA_badCount_le _ hn ht hchar

end HalfAnchoredWindow

/-! ## Literal specialization to `PrizeShapePrimeP30Second` -/

section SecondPrimeLiteral

open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second

local instance : Fact P.Prime := ⟨prime_P⟩

private theorem second_prime_card_ge : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card (ZMod P) := by
  rw [ZMod.card]; decide

private theorem second_prime_ringChar : ringChar (ZMod P) = P := ZMod.ringChar_zmod_n P

/-- Literal `PrizeShapePrimeP30Second` MCA safety at rate `1/4` through `529,979,155` errors and
at rate `1/2` through `310,289,901` errors, at every positive interleaving width. -/
theorem second_prime_written_floor_rates (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    let C2 := (evalCode g (2 ^ 30) (2 ^ 29 - 1)) ^⋈ (Fin width)
    (epsMCA (F := ZMod P) C4 ((529979155 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((529979156 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128)) ∧
    (epsMCA (F := ZMod P) C2 ((310289901 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((310289902 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C2 (1 / (2 : ℝ≥0∞) ^ 128)) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 28 - 1),
    KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 29 - 1)]
  exact ⟨quarter_safety dom (Fintype.card_fin _) second_prime_card_ge
      (by rw [second_prime_ringChar]; decide) width,
    half_anchored_safety dom (Fintype.card_fin _) second_prime_card_ge
      (by rw [second_prime_ringChar]; decide) width⟩

end SecondPrimeLiteral

#print axioms half_table
#print axioms quarter_table
#print axioms half_safety
#print axioms halfA_table
#print axioms half_anchored_safety
#print axioms quarter_safety
#print axioms second_prime_written_floor_rates

end ArkLib.ProximityGap.Frontier.SecondPrimeWrittenFloors
