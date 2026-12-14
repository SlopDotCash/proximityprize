/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.SmoothBaseSubfieldObstruction
import ArkLib.Research.ProximityGap.Frontier.SmoothSignedListProfile

/-!
# Improved uniform rate-half list bounds at base lengths 256 and 1024

On a smooth domain of length `256 * m` (`m ≥ 1`), grouping the `254` non-anchor
elements of the order-`256` quotient subgroup into the depth-`6` dyadic reciprocal
norm tree (`64` odd leaves) concentrates more than `2.85 × 10^42` subsets of size
`129` in a single 5-point dynamic-programming window of the uniform leaf signature
`flat 6 7` (whose full population is `265,450,634,053,796,770,916,538,646,158,658,818,918,213,748`).
Because `64` is even, every such subset has even exponent sum (`128` product buckets),
and in every finite field supporting the domain (`z ^ 128 = -1`) the squared locator
evaluation at `1` is constant on each bucket. Allocating all `m` sites over `+1` to
one sign and `m - 1` common vanishing roots over `-1` yields `131 * m - 1` agreements
(`125 * m + 1` errors) for a single list exceeding `1.11 × 10^40`, strictly above every
128-bit prize budget under `|F| < 2^256`.

Consequences proved in this file:
1. At the base length `n = 256`, every smooth domain over `|F| < 2^256` already fails
   the 128-bit list test at `126` errors (`63 / 128`), closing the rate-`1/2`
   base-attainment question in `SmoothBaseSubfieldObstruction` by refuting `127 / 256`
   (whether `125` errors `< 63 / 128` can pass at `n = 256` over large fields remains open).
2. Across all smooth lengths `n = 256 * m ≥ 256` and positive interleaving widths,
   first failure occurs at or before `125 * m + 1` errors, giving uniform relative
   failure radius `63 / 128` for `n ≥ 256` and `251 / 512` for `n > 256` (improving
   `SmoothPrizeCapacityTable` and `SmoothReservedListBoundary`).
3. At depth `8` (`n = 1024 * m`), the same construction produces lists larger than
   `|F|^2` at `509 * m + 1` errors (`255 / 512` uniformly for `n ≥ 1024`).
-/

set_option autoImplicit false

namespace ProximityGap.CarbonListConstHalfBase256

open Code Finset Polynomial ProximityPrize
open GrandChallenges SmoothPrizeCapacityTable SmoothReservedListBoundary
open QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open QuotientMaskPositions QuotientMaskNorms QuotientMaskLocator
open scoped NNReal ENNReal BigOperators

/-! ## 1. Windowed dynamic-programming lower bound on uniform leaf signatures -/

@[instance_reducible]
private def leavesDec : (d : ℕ) → DecidableEq (Leaves ℕ d)
  | 0 => inferInstanceAs (DecidableEq ℕ)
  | d + 1 =>
      let _ := leavesDec d
      inferInstanceAs (DecidableEq (Leaves ℕ d × Leaves ℕ d))

attribute [local instance] leavesDec

/-- Masks at depth `d` with uniform original leaf vector `flat d v` and size `s`. -/
def flatSet (d v s : ℕ) : Finset (Mask d) :=
  univ.filter fun m : Mask d => (signatures d m).1 = flat d v ∧ count d m = s

/-- Starting subset size of the 5-point DP window around `v * (2^(d+1)-1)/(d+1)`. -/
def winBase (d v : ℕ) : ℕ := (v * (2 ^ (d + 1) - 1)) / (d + 1) - 2

/-- Five consecutive subset-size lower bounds starting at `winBase d v`. -/
structure WinRow where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
deriving DecidableEq

/-- Read one of the five window slots (`0` outside `0..4`). -/
def WinRow.get (r : WinRow) : ℕ → ℕ
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | _ => 0

/-- Ten leaf-sum rows (`v = 0, ..., 9`) stored eagerly as structure fields. -/
structure WinGrid where
  r0 : WinRow
  r1 : WinRow
  r2 : WinRow
  r3 : WinRow
  r4 : WinRow
  r5 : WinRow
  r6 : WinRow
  r7 : WinRow
  r8 : WinRow
  r9 : WinRow
deriving DecidableEq

/-- Read row `v` (`0..9`). -/
def WinGrid.row (g : WinGrid) : ℕ → WinRow
  | 0 => g.r0
  | 1 => g.r1
  | 2 => g.r2
  | 3 => g.r3
  | 4 => g.r4
  | 5 => g.r5
  | 6 => g.r6
  | 7 => g.r7
  | 8 => g.r8
  | 9 => g.r9
  | _ => .mk 0 0 0 0 0

/-- Convolve two window rows of `g` across the four root-pair choices. -/
def nextCell (d : ℕ) (g : WinGrid) (v s : ℕ) : ℕ :=
  ∑ p : Choice × Fin 5,
    let a := occ p.1
    let bp := winBase d (v - a)
    let s1 := bp + p.2.val
    if a ≤ v ∧ a + s1 + bp ≤ s ∧ s - a - s1 - bp < 5 then
      (g.row (v - a)).get p.2.val * (g.row (v - a)).get (s - a - s1 - bp)
    else 0

private def nextRow (d : ℕ) (g : WinGrid) (v : ℕ) : WinRow :=
  let b := winBase (d + 1) v
  .mk (nextCell d g v b) (nextCell d g v (b + 1)) (nextCell d g v (b + 2))
    (nextCell d g v (b + 3)) (nextCell d g v (b + 4))

/-- Advance the 10-row window table by one dyadic tree depth. -/
def stepGrid (d : ℕ) (g : WinGrid) : WinGrid :=
  .mk (nextRow d g 0) (nextRow d g 1) (nextRow d g 2) (nextRow d g 3) (nextRow d g 4)
    (nextRow d g 5) (nextRow d g 6) (nextRow d g 7) (nextRow d g 8) (nextRow d g 9)

/-- Every window entry of `g` lower-bounds the corresponding `flatSet` cardinality. -/
def GridValid (d : ℕ) (g : WinGrid) : Prop :=
  ∀ v ≤ 9, ∀ i < 5, (g.row v).get i ≤ (flatSet d v (winBase d v + i)).card

private def shiftLeaves : (d : ℕ) → ℕ → Leaves ℕ d → Leaves ℕ d
  | 0, k, x => Nat.add k x
  | d + 1, k, (u, w) => (shiftLeaves d k u, shiftLeaves d k w)

private theorem traces_fst_shift (d k x y₁ y₂ : ℕ) (m : Mask d) :
    (traces d (k + x) y₁ m).1 = shiftLeaves d k (traces d x y₂ m).1 := by
  induction d generalizing x y₁ y₂ with
  | zero => simp [traces, shiftLeaves]; rfl
  | succ d ih =>
    rcases m with ⟨_, l, r⟩
    simp only [traces, shiftLeaves, Nat.add_assoc]
    exact Prod.ext (ih _ _ _ l) (ih _ _ _ r)

private theorem shiftLeaves_flat (d k w : ℕ) :
    shiftLeaves d k (flat d w) = flat d (k + w) := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext ih ih

private theorem fork_mem_flatSet {d v s : ℕ} {c : Choice} {l r : Mask d}
    {s₁ s₂ : ℕ} (hv : occ c ≤ v) (hs : occ c + (s₁ + s₂) = s)
    (hl : l ∈ flatSet d (v - occ c) s₁) (hr : r ∈ flatSet d (v - occ c) s₂) :
    (c, l, r) ∈ flatSet (d + 1) v s := by
  obtain ⟨hl_sig, hl_cnt⟩ := (mem_filter.mp hl).2
  obtain ⟨hr_sig, hr_cnt⟩ := (mem_filter.mp hr).2
  have key : ∀ m : Mask (d + 1),
      ((signatures (d + 1) m).1 = flat (d + 1) v ∧ count (d + 1) m = s) →
        m ∈ flatSet (d + 1) v s :=
    fun m hm => mem_filter.mpr ⟨mem_univ m, hm⟩
  refine key (c, l, r) ⟨?_, ?_⟩
  · change ((traces d (occ c + occ (root d l)) (occ c + occ (root d r)) l).1,
        (traces d (occ c + occ (root d r)) (occ c + occ (root d l)) r).1) =
        (flat d v, flat d v)
    rw [traces_fst_shift d (occ c) (occ (root d l)) _ (occ (root d l)) l,
      traces_fst_shift d (occ c) (occ (root d r)) _ (occ (root d r)) r]
    change (shiftLeaves d (occ c) (signatures d l).1,
        shiftLeaves d (occ c) (signatures d r).1) = (flat d v, flat d v)
    rw [hl_sig, hr_sig, shiftLeaves_flat, Nat.add_sub_of_le hv]
  · change occ c + (count d l + count d r) = s
    rw [hl_cnt, hr_cnt, hs]

private theorem nextCell_le {d : ℕ} {g : WinGrid} (hg : GridValid d g)
    {v : ℕ} (hv : v ≤ 9) (s : ℕ) :
    nextCell d g v s ≤ (flatSet (d + 1) v s).card := by
  classical
  let active (p : Choice × Fin 5) : Prop :=
    occ p.1 ≤ v ∧
      occ p.1 + (winBase d (v - occ p.1) + p.2.val) + winBase d (v - occ p.1) ≤ s ∧
      s - occ p.1 - (winBase d (v - occ p.1) + p.2.val) - winBase d (v - occ p.1) < 5
  let subBlock (p : Choice × Fin 5) : Finset (Choice × Mask d × Mask d) :=
    if active p then
      ({p.1} : Finset Choice) ×ˢ
        (flatSet d (v - occ p.1) (winBase d (v - occ p.1) + p.2.val) ×ˢ
          flatSet d (v - occ p.1) (s - occ p.1 - (winBase d (v - occ p.1) + p.2.val)))
    else ∅
  have hterm (p : Choice × Fin 5) :
      (let a := occ p.1
       let bp := winBase d (v - a)
       let s1 := bp + p.2.val
       if a ≤ v ∧ a + s1 + bp ≤ s ∧ s - a - s1 - bp < 5 then
         (g.row (v - a)).get p.2.val * (g.row (v - a)).get (s - a - s1 - bp)
       else 0) ≤ (subBlock p).card := by
    by_cases hp : active p
    · have ⟨_ha, hlo, hhi⟩ := hp
      have heq : winBase d (v - occ p.1) +
          (s - occ p.1 - (winBase d (v - occ p.1) + p.2.val) - winBase d (v - occ p.1)) =
          s - occ p.1 - (winBase d (v - occ p.1) + p.2.val) := by omega
      simp only [active, subBlock, _ha, hlo, hhi, and_self, ↓reduceIte, card_product,
        card_singleton, one_mul]
      conv_rhs => rw [← heq]
      exact Nat.mul_le_mul (hg (v - occ p.1) (by omega) p.2.val p.2.isLt)
        (hg (v - occ p.1) (by omega) _ hhi)
    · simp only [active, subBlock, hp, ↓reduceIte, card_empty, le_refl]
  have hdisj : ((univ : Finset (Choice × Fin 5)) : Set (Choice × Fin 5)).PairwiseDisjoint
      subBlock := by
    intro p _ q _ hpq
    refine disjoint_left.mpr fun m hmp hmq => hpq ?_
    by_cases ha : active p <;> by_cases hb : active q
    · simp only [subBlock, ha, hb, ↓reduceIte, mem_product, mem_singleton] at hmp hmq
      have hc : p.1 = q.1 := hmp.1.symm.trans hmq.1
      have hcnt1 : count d m.2.1 = winBase d (v - occ p.1) + p.2.val :=
        (mem_filter.mp hmp.2.1).2.2
      have hcnt2 : count d m.2.1 = winBase d (v - occ q.1) + q.2.val :=
        (mem_filter.mp hmq.2.1).2.2
      rw [hc] at hcnt1
      exact Prod.ext hc (Fin.ext (by omega))
    · simp only [subBlock, hb, ↓reduceIte, notMem_empty] at hmq
    · simp only [subBlock, ha, ↓reduceIte, notMem_empty] at hmp
    · simp only [subBlock, ha, ↓reduceIte, notMem_empty] at hmp
  have hsub : univ.biUnion subBlock ⊆
      (flatSet (d + 1) v s : Finset (Choice × Mask d × Mask d)) := by
    intro m hm
    obtain ⟨p, _, hmp⟩ := mem_biUnion.mp hm
    by_cases hp : active p
    · have ⟨ha, hlo, _⟩ := hp
      simp only [subBlock, hp, ↓reduceIte, mem_product, mem_singleton] at hmp
      rcases m with ⟨c, l, r⟩
      obtain ⟨rfl, hl, hr⟩ := hmp
      exact fork_mem_flatSet ha (by omega) hl hr
    · simp only [subBlock, hp, ↓reduceIte, notMem_empty] at hmp
  calc
    nextCell d g v s ≤ ∑ p : Choice × Fin 5, (subBlock p).card := sum_le_sum fun p _ => hterm p
    _ = (univ.biUnion subBlock).card := (card_biUnion hdisj).symm
    _ ≤ (flatSet (d + 1) v s).card :=
      (card_le_card hsub : (univ.biUnion subBlock).card ≤ (flatSet (d + 1) v s).card)

private theorem stepGrid_sound {d : ℕ} {g h : WinGrid}
    (hg : GridValid d g) (heq : stepGrid d g = h) : GridValid (d + 1) h := by
  subst heq
  intro v hv i hi
  have hcell := nextCell_le hg hv (winBase (d + 1) v + i)
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨
      v = 7 ∨ v = 8 ∨ v = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    simpa only [stepGrid, WinGrid.row, nextRow, WinRow.get, Nat.add_zero] using hcell

private def g0 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 0 2 0 0 0)
    (.mk 0 0 1 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)

private def g1 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 0 2 4 0 0)
    (.mk 0 1 8 1 0)
    (.mk 0 0 4 2 0)
    (.mk 0 0 1 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)

private def g2 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 0 2 4 16 16)
    (.mk 1 8 33 48 66)
    (.mk 18 48 132 48 18)
    (.mk 16 66 48 33 8)
    (.mk 0 16 16 4 2)
    (.mk 0 0 1 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)

private def g3 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 2 4 16 80 192)
    (.mk 176 514 1392 3013 4736)
    (.mk 4490 9028 15048 19728 23112)
    (.mk 20448 33412 47472 34692 21504)
    (.mk 26904 26184 21840 15560 9028)
    (.mk 6916 4736 2881 1296 448)
    (.mk 384 192 80 16 4)
    (.mk 0 0 1 0 0)
    (.mk 0 0 0 0 0)

private def g4 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 80 448 1664 4096 12544)
    (.mk 92416 254656 754180 2491552 6702100)
    (.mk 26513600 44526386 77238372 125930832 216635824)
    (.mk 897728256 1580393664 2022088320 2169545472 2241934848)
    (.mk 6115553312 9182065920 10902553152 10185386304 7899329952)
    (.mk 5213570688 4424361216 3555220608 2304878208 1272913280)
    (.mk 376613472 212521488 124559376 90430208 53545218)
    (.mk 11711008 4260992 1456128 495616 196608)
    (.mk 43008 15616 4096 896 128)

private def g5 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 6400 71680 466944 2146304 8445952)
    (.mk 0 8540717056 47068577792 204246276096 844631463424)
    (.mk 89836288820000 0 0 702970984960000 2361109575699200)
    (.mk 109124518229302272 93862160480317952 0 0 805916021620801536)
    (.mk 31720608750080360448 27547416191518507008 19455918391989633024 10052543725353566208 0)
    (.mk
      435321249270329450496
      649588938733577674752
      805057978122480513024
      734315535584429064192
      551975646990883995648)
    (.mk
      54362638637545586688
      92266879795446546432
      113291520144259350528
      110984902547991625728
      92615335607306649600)
    (.mk 0 283675414583789568 320153821881145344 277973721985522176 242115114161734656)
    (.mk 2867090370667524 0 0 274295416752128 199602045599744)

private def g6 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 40960000 917504000 11114905600 94413783040 633839026176)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 1299001267810200497666022118199918592 0 0 0)
    (.mk 782325881409545724037908826094429011968 202107270700290710312659797326878998528 0 0 0)
    (.mk
      2245766957735326550811074358678086561562624
      3370479655747226521655073315437971368837120
      4165396606960264441511730434830282071736320
      3798895420468460385104809329267212462063616
      2855928204958610272006455846553625806503936)
    (.mk
      5910592959272728563398201986692245618688
      20063484178134866652368597967731492388864
      41661658095577114379971202939606274146304
      65945948889733878654082393939558363299840
      86770115810873894364599843604522181066752)
    (.mk 0 0 0 0 0)

private def g7 : WinGrid :=
  .mk
    (.mk 1 0 0 0 0)
    (.mk 0 0 0 1677721600000000 75161927680000000)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk 0 0 0 0 0)
    (.mk
      60138306482708704464717448933908843877534277782921985123029165822181917807418561003520
      90283273332232863885699690491328521886727568988393466912814511646301521657993296347136
      111572453487994815640651678649267719160378336826314416509571346483454789100167009140736
      101799016030815613380073029318069146330824633671908578031426503384736037154961762549760
      76447507449939336447041722574435048344429801404994779727772872825281746862244198612992)
    (.mk
      0
      0
      0
      69870218260408701468307152841798488775637981198890599454979849250657463789682688
      474348353287054919218236053131097268323975983920383358508867821969978891045961728)

private theorem valid_g0 : GridValid 0 g0 := by
  intro v hv i hi
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨
      v = 7 ∨ v = 8 ∨ v = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem valid_g1 : GridValid 1 g1 := stepGrid_sound valid_g0 (by decide)
private theorem valid_g2 : GridValid 2 g2 := stepGrid_sound valid_g1 (by decide)
private theorem valid_g3 : GridValid 3 g3 := stepGrid_sound valid_g2 (by decide)
private theorem valid_g4 : GridValid 4 g4 := stepGrid_sound valid_g3 (by decide)
private theorem valid_g5 : GridValid 5 g5 := stepGrid_sound valid_g4 (by decide)
private theorem valid_g6 : GridValid 6 g6 := stepGrid_sound valid_g5 (by decide)
private theorem valid_g7 : GridValid 7 g7 := stepGrid_sound valid_g6 (by decide)

/-- At depth `6` (`M = 256`), `flat 6 7` at size `129` exceeds `256 * 2^128` by over `32×`. -/
theorem count_depth6 : 256 * 2 ^ 128 < (flatSet 6 7 129).card := by
  have hle : (g6.row 7).get 4 ≤ (flatSet 6 7 129).card :=
    valid_g6 7 (by decide) 4 (by decide)
  exact lt_of_lt_of_le (by decide : 256 * 2 ^ 128 < (g6.row 7).get 4) hle

/-- Keep the integer quotient by the 256 product and sign classes, subtracting
one for the strict list bound used by the padded transfer. -/
theorem count_depth6_130_density :
    256 * 6333192075776136440857107281427975634943 < (flatSet 6 7 130).card := by
  have hle := nextCell_le valid_g5 (v := 7) (by decide) 130
  exact lt_of_lt_of_le (by decide :
    256 * 6333192075776136440857107281427975634943 < nextCell 5 g5 7 130) hle

/-- One step outside the stored window, for a dimension-129 quotient list before
the MCA divided difference. Use the depth-five rows directly. -/
theorem count_depth6_130 : 256 * 2 ^ 131 < (flatSet 6 7 130).card := by
  have hle := nextCell_le valid_g5 (v := 7) (by decide) 130
  exact lt_of_lt_of_le (by decide : 256 * 2 ^ 131 < nextCell 5 g5 7 130) hle

/-- At depth `8` (`M = 1024`), `flat 8 9` at size `513` exceeds `1024 * (2^256)^2`. -/
theorem count_depth8 : 1024 * (2 ^ 256) ^ 2 < (flatSet 8 9 513).card := by
  have hle : nextCell 7 g7 9 513 ≤ (flatSet 8 9 513).card :=
    nextCell_le valid_g7 (by decide) 513
  exact lt_of_lt_of_le (by decide : 1024 * (2 ^ 256) ^ 2 < nextCell 7 g7 9 513) hle

/-! ## 2. Parametric dyadic quotient positions, norm tree, and parity -/

private def genOriented (M j : ℕ) [NeZero M] (b : Bool) : Fin M :=
  Fin.ofNat M (if b then M - j else j)

/-- General halving-tree exponents in a dyadic quotient of order `M`. -/
def genExp (M : ℕ) [NeZero M] : (k : ℕ) → ℕ → Position k → Fin M
  | 0, j, b => genOriented M j b
  | _ + 1, j, .inl b => genOriented M j b
  | k + 1, j, .inr (.inl p) => genExp M k (j / 2) p
  | k + 1, j, .inr (.inr p) => genExp M k ((M - j) / 2) p

private def pDepth : {k : ℕ} → Position k → ℕ
  | 0, _ => 0
  | _ + 1, .inl _ => 0
  | _ + 1, .inr (.inl p) => pDepth p + 1
  | _ + 1, .inr (.inr p) => pDepth p + 1

private def foldStep (M z : ℕ) : ℕ := min (2 * z) (M - 2 * z)

private def NodeOK (M k j : ℕ) : Prop :=
  0 < j ∧ 2 * j < M ∧ 2 ^ (k + 2) ∣ M ∧ 2 ^ k ∣ j ∧ ¬ (2 ^ (k + 1) ∣ j)

private theorem nodeOK_left {M k j : ℕ} (h : NodeOK M (k + 1) j) :
    NodeOK M k (j / 2) ∧ 4 * (j / 2) < M ∧ 2 * (j / 2) = j := by
  obtain ⟨hj0, hjM, hM, ⟨u, rfl⟩, hnjk⟩ := h
  have heq : (2 ^ (k + 1) * u) / 2 = 2 ^ k * u := by
    rw [show 2 ^ (k + 1) * u = 2 * (2 ^ k * u) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hu : 0 < u := Nat.pos_of_ne_zero fun z => by
    simp only [z, mul_zero, lt_self_iff_false] at hj0
  have h2 : 2 * ((2 ^ (k + 1) * u) / 2) = 2 ^ (k + 1) * u := by rw [heq]; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, h2⟩
  · rw [heq]
    exact Nat.mul_pos (by positivity) hu
  · omega
  · exact dvd_trans (pow_dvd_pow 2 (by omega : k + 2 ≤ k + 3)) hM
  · exact heq ▸ ⟨u, rfl⟩
  · intro ⟨w, hw⟩
    rw [heq] at hw
    exact hnjk ⟨w, by linear_combination 2 * hw⟩
  · omega

private theorem nodeOK_right {M k j : ℕ} (h : NodeOK M (k + 1) j) :
    NodeOK M k ((M - j) / 2) ∧ M < 4 * ((M - j) / 2) ∧ 2 * ((M - j) / 2) = M - j := by
  obtain ⟨hj0, hjM, ⟨q, hMq⟩, ⟨u, hju⟩, hnjk⟩ := h
  have hsub : M - j = 2 * (2 ^ k * (4 * q - u)) := by
    calc
      M - j = 2 ^ (k + 1) * (4 * q) - 2 ^ (k + 1) * u := by rw [hMq, hju]; ring
      _ = 2 ^ (k + 1) * (4 * q - u) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = 2 * (2 ^ k * (4 * q - u)) := by ring
  have heq : (M - j) / 2 = 2 ^ k * (4 * q - u) := by
    rw [hsub, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have h2 : 2 * ((M - j) / 2) = M - j := by rw [heq, ← hsub]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, h2⟩
  · omega
  · omega
  · refine ⟨2 * q, ?_⟩
    rw [hMq]
    ring
  · exact heq ▸ ⟨4 * q - u, rfl⟩
  · intro ⟨w, hw⟩
    apply hnjk ⟨2 * q - w, ?_⟩
    have hMj : M - j = 2 ^ (k + 2) * w := by rw [← h2, hw]; ring
    have hj_eq : j = M - (M - j) := by omega
    calc
      j = 2 ^ (k + 2) * (2 * q) - 2 ^ (k + 2) * w := by
        rw [hj_eq, hMj, hMq]
        ring
      _ = 2 ^ (k + 2) * (2 * q - w) := (Nat.mul_sub_left_distrib _ _ _).symm
  · omega

private theorem oriented_props {M k j : ℕ} [NeZero M] (h : NodeOK M k j) (b : Bool) :
    let x := (genOriented M j b).val
    0 < x ∧ x < M ∧ 2 * x ≠ M ∧ min x (M - x) = j ∧ 2 ^ k ∣ x ∧ ¬ (2 ^ (k + 1) ∣ x) := by
  obtain ⟨hj0, hjM, ⟨q, hMq⟩, ⟨u, hju⟩, hnjk⟩ := h
  cases b with
  | false =>
    have hx : (genOriented M j false).val = j := by
      simp only [genOriented, Bool.false_eq_true, ite_false, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hx]
    exact ⟨hj0, by omega, by omega, min_eq_left (by omega), ⟨u, hju⟩, hnjk⟩
  | true =>
    have hx : (genOriented M j true).val = M - j := by
      simp only [genOriented, ite_true, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hx]
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [show M - (M - j) = j by omega]
      exact min_eq_right (by omega)
    · refine ⟨4 * q - u, ?_⟩
      calc
        M - j = 2 ^ k * (4 * q) - 2 ^ k * u := by rw [hMq, hju]; ring
        _ = 2 ^ k * (4 * q - u) := (Nat.mul_sub_left_distrib _ _ _).symm
    · intro ⟨w, hw⟩
      apply hnjk ⟨2 * q - w, ?_⟩
      have hj_eq : j = M - (M - j) := by omega
      calc
        j = 2 ^ (k + 1) * (2 * q) - 2 ^ (k + 1) * w := by
          rw [hj_eq, hw, hMq]
          ring
        _ = 2 ^ (k + 1) * (2 * q - w) := (Nat.mul_sub_left_distrib _ _ _).symm

private theorem genExp_props {M k j : ℕ} [NeZero M] (h : NodeOK M k j) (p : Position k) :
    let x := (genExp M k j p).val
    (0 < x ∧ x < M ∧ 2 * x ≠ M) ∧ pDepth p ≤ k ∧
      (2 ^ (k - pDepth p) ∣ x ∧ ¬ (2 ^ (k - pDepth p + 1) ∣ x)) ∧
      (foldStep M)^[pDepth p] (min x (M - x)) = j := by
  induction k generalizing j with
  | zero =>
    obtain ⟨hx0, hxM, hx2, hmin, hd1, hd2⟩ := oriented_props h p
    exact ⟨⟨hx0, hxM, hx2⟩, le_refl 0, ⟨hd1, hd2⟩, hmin⟩
  | succ k ih =>
    rcases p with b | (p₁ | p₂)
    · obtain ⟨hx0, hxM, hx2, hmin, hd1, hd2⟩ := oriented_props h b
      exact ⟨⟨hx0, hxM, hx2⟩, Nat.zero_le _, ⟨hd1, hd2⟩, hmin⟩
    · obtain ⟨hL, _, h2L⟩ := nodeOK_left h
      obtain ⟨hbnd, hdep, hdiv, hiter⟩ := ih hL p₁
      refine ⟨hbnd, Nat.succ_le_succ hdep, ?_, ?_⟩
      · simpa only [pDepth, genExp, Nat.succ_sub_succ_eq_sub] using hdiv
      · simp only [pDepth, genExp, Function.iterate_succ_apply', hiter, foldStep, h2L]
        exact min_eq_left (by have := h.2.1; omega)
    · obtain ⟨hR, _, h2R⟩ := nodeOK_right h
      obtain ⟨hbnd, hdep, hdiv, hiter⟩ := ih hR p₂
      refine ⟨hbnd, Nat.succ_le_succ hdep, ?_, ?_⟩
      · simpa only [pDepth, genExp, Nat.succ_sub_succ_eq_sub] using hdiv
      · simp only [pDepth, genExp, Function.iterate_succ_apply', hiter, foldStep, h2R]
        rw [show M - (M - j) = j by have := h.2.1; omega]
        exact min_eq_right (by have := h.2.1; omega)

private theorem eq_of_two_adic {a b x : ℕ}
    (ha : 2 ^ a ∣ x ∧ ¬ (2 ^ (a + 1) ∣ x)) (hb : 2 ^ b ∣ x ∧ ¬ (2 ^ (b + 1) ∣ x)) :
    a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (ha.2 (dvd_trans (pow_dvd_pow 2 (by omega : a + 1 ≤ b)) hb.1)).elim
  · rfl
  · exact (hb.2 (dvd_trans (pow_dvd_pow 2 (by omega : b + 1 ≤ a)) ha.1)).elim

private theorem genOriented_inj {M k j : ℕ} [NeZero M] (h : NodeOK M k j) :
    Function.Injective (genOriented M j) := by
  intro b₁ b₂ heq
  have hf : (genOriented M j false).val = j := by
    simp only [genOriented, Bool.false_eq_true, ite_false, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by have := h.2.1; omega)
  have ht : (genOriented M j true).val = M - j := by
    simp only [genOriented, ite_true, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by have := h.1; have := h.2.1; omega)
  cases b₁ <;> cases b₂
  · rfl
  · have hv := congrArg Fin.val heq
    rw [hf, ht] at hv
    have := h.2.1
    omega
  · have hv := congrArg Fin.val heq
    rw [ht, hf] at hv
    have := h.2.1
    omega
  · rfl

private theorem genExp_inj {M k j : ℕ} [NeZero M] (h : NodeOK M k j) :
    Function.Injective (genExp M k j) := by
  induction k generalizing j with
  | zero => exact genOriented_inj h
  | succ k ih =>
    intro p q heq
    have hp := genExp_props h p
    have hq := genExp_props h q
    have hx : (genExp M (k + 1) j p).val = (genExp M (k + 1) j q).val := congrArg Fin.val heq
    have hsub_eq : k + 1 - pDepth p = k + 1 - pDepth q :=
      eq_of_two_adic hp.2.2.1 (hx ▸ hq.2.2.1)
    have hdep_eq : pDepth p = pDepth q := by
      have := hp.2.1
      have := hq.2.1
      omega
    rcases p with b₁ | (p₁ | p₂) <;> rcases q with b₂ | (q₁ | q₂)
    · exact congrArg Sum.inl (genOriented_inj h heq)
    · simp only [pDepth] at hdep_eq; omega
    · simp only [pDepth] at hdep_eq; omega
    · simp only [pDepth] at hdep_eq; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (ih (nodeOK_left h).1 heq)
    · obtain ⟨hL, h4L, _⟩ := nodeOK_left h
      obtain ⟨hR, h4R, _⟩ := nodeOK_right h
      have ht : pDepth p₁ = pDepth q₂ := by simp only [pDepth] at hdep_eq; omega
      have iL := (genExp_props hL p₁).2.2.2
      have iR := (genExp_props hR q₂).2.2.2
      change (genExp M k (j / 2) p₁).val = (genExp M k ((M - j) / 2) q₂).val at hx
      rw [hx, ht] at iL
      have heq_j : j / 2 = (M - j) / 2 := iL.symm.trans iR
      omega
    · simp only [pDepth] at hdep_eq; omega
    · obtain ⟨hL, h4L, _⟩ := nodeOK_left h
      obtain ⟨hR, h4R, _⟩ := nodeOK_right h
      have ht : pDepth p₂ = pDepth q₁ := by simp only [pDepth] at hdep_eq; omega
      have iR := (genExp_props hR p₂).2.2.2
      have iL := (genExp_props hL q₁).2.2.2
      change (genExp M k ((M - j) / 2) p₂).val = (genExp M k (j / 2) q₁).val at hx
      rw [hx, ht] at iR
      have heq_j : (M - j) / 2 = j / 2 := iR.symm.trans iL
      omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (ih (nodeOK_right h).1 heq)

private theorem root_nodeOK (d : ℕ) : NodeOK (4 * 2 ^ d) d (2 ^ d) := by
  have h2d : 0 < 2 ^ d := by positivity
  refine ⟨h2d, by omega, ⟨1, by ring⟩, dvd_refl _, ?_⟩
  intro hd
  have hle := Nat.le_of_dvd h2d hd
  rw [pow_succ'] at hle
  omega

private instance neZero_order (d : ℕ) : NeZero (4 * 2 ^ d) := ⟨by positivity⟩

/-- Distinct halving-tree positions map to distinct ordinary exponents in `Fin (4 * 2^d)`. -/
def genOrdinary (d : ℕ) : Position d ↪ Fin (4 * 2 ^ d) :=
  ⟨genExp (4 * 2 ^ d) d (2 ^ d), genExp_inj (root_nodeOK d)⟩

private theorem genOrdinary_nonanchor (d : ℕ) (p : Position d) :
    genOrdinary d p ≠ 0 ∧ (genOrdinary d p).val ≠ 2 * 2 ^ d := by
  obtain ⟨⟨hx0, _, hx2⟩, _⟩ := genExp_props (root_nodeOK d) p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv := congrArg Fin.val h
    simp only [genOrdinary, Function.Embedding.coeFn_mk, Fin.val_zero] at hv
    omega
  · simp only [genOrdinary, Function.Embedding.coeFn_mk] at h
    omega

/-- Subset of `Fin (4 * 2^d)` selected by a depth-`d` mask. -/
def genSubset (d : ℕ) (m : Mask d) : Finset (Fin (4 * 2 ^ d)) :=
  (selected d m).map (genOrdinary d)

private theorem genSubset_injective (d : ℕ) : Function.Injective (genSubset d) :=
  fun _ _ h => selected_injective d ((Finset.map_inj).mp h)

private theorem genSubset_card (d : ℕ) (m : Mask d) : (genSubset d m).card = count d m := by
  rw [genSubset, card_map, selected_card]

private theorem genSubset_omits (d : ℕ) (m : Mask d) :
    (⟨0, by positivity⟩ : Fin (4 * 2 ^ d)) ∉ genSubset d m ∧
      (⟨2 * 2 ^ d, by have : 0 < 2 ^ d := (by positivity); omega⟩ : Fin (4 * 2 ^ d)) ∉
        genSubset d m := by
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := mem_map.mp h
    exact (genOrdinary_nonanchor d p).1 hp
  · intro h
    obtain ⟨p, _, hp⟩ := mem_map.mp h
    exact (genOrdinary_nonanchor d p).2 (congrArg Fin.val hp)

/-! ## 3. All-depth norm factorization and even exponent-sum parity -/

private theorem block_signs_one : (d : ℕ) → d ≠ 0 → block d (signs d) = 1
  | 0, h => (h rfl).elim
  | 1, _ => rfl
  | d + 2, _ => by
      change block (d + 1) (signs (d + 1)) * block (d + 1) (signs (d + 1)) = 1
      rw [block_signs_one (d + 1) (Nat.succ_ne_zero d), mul_one]

private theorem parity_node_gen {M k j : ℕ} [NeZero M] (h : NodeOK M k j) (p : Position k) :
    (-1 : ℤ) ^ (genExp M k j p).val = nodeValue false k (signs k) (block k (signs k)) p := by
  induction k generalizing j with
  | zero =>
    obtain ⟨_, _, _, _, _, hn2⟩ := oriented_props h p
    have hodd : ¬ Even (genOriented M j p).val := fun ⟨w, hw⟩ => hn2 ⟨w, by omega⟩
    change (-1 : ℤ) ^ (genOriented M j p).val = -1
    exact (Nat.not_even_iff_odd.mp hodd).neg_one_pow
  | succ k ih =>
    rcases p with b | (p₁ | p₂)
    · obtain ⟨_, _, _, _, hd, _⟩ := oriented_props h b
      obtain ⟨w, hw⟩ := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ k + 1)) hd
      have heven : Even (genOriented M j b).val := ⟨w, by omega⟩
      change (-1 : ℤ) ^ (genOriented M j b).val = block (k + 1) (signs (k + 1))
      rw [(neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mpr heven]
      exact (block_signs_one (k + 1) (Nat.succ_ne_zero k)).symm
    · dsimp only [genExp, signs, nodeValue, Bool.false_eq_true, ↓reduceIte]
      exact ih (nodeOK_left h).1 p₁
    · dsimp only [genExp, signs, nodeValue, Bool.false_eq_true, ↓reduceIte]
      exact ih (nodeOK_right h).1 p₂

private theorem powered_signs_flat : (d v : ℕ) → d ≠ 0 → powered d (signs d) (flat d v) = 1
  | 0, _, h => (h rfl).elim
  | 1, v, _ => by
      change (-1 : ℤ) ^ v * (-1 : ℤ) ^ v = 1
      rw [← mul_pow, show (-1 : ℤ) * (-1 : ℤ) = 1 by decide, one_pow]
  | d + 2, v, _ => by
      change powered (d + 1) (signs (d + 1)) (flat (d + 1) v) *
        powered (d + 1) (signs (d + 1)) (flat (d + 1) v) = 1
      rw [powered_signs_flat (d + 1) v (Nat.succ_ne_zero d), mul_one]

/-- Sum of ordinary exponents selected by `m : Mask d`. -/
def genExpSum (d : ℕ) (m : Mask d) : ℕ :=
  ∑ p ∈ selected d m, (genOrdinary d p).val

private theorem even_genExpSum {d v : ℕ} (hd : d ≠ 0) {m : Mask d}
    (hsig : (signatures d m).1 = flat d v) : Even (genExpSum d m) := by
  apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp
  rw [genExpSum, ← prod_pow_eq_pow_sum]
  simp only [genOrdinary, Function.Embedding.coeFn_mk]
  have hp := (norm_products d (signs d) m).1
  rw [prod_congr rfl (fun p _ => parity_node_gen (root_nodeOK d) p), hp, hsig,
    powered_signs_flat d v hd]

section FieldNorms

variable {F : Type} [Field F]

private def genPosNorm (M : ℕ) (z : F) (i : Fin M) : F :=
  (1 - z ^ i.val) * (1 - z ^ (M - i.val))

private def genNegNorm (M : ℕ) (z : F) (i : Fin M) : F :=
  (1 + z ^ i.val) * (1 + z ^ (M - i.val))

private def genNrm (M : ℕ) (z : F) (j : ℕ) : F :=
  (1 - z ^ j) * (1 - z ^ (M - j))

private def genWeights (M : ℕ) [NeZero M] (z : F) : (k : ℕ) → ℕ → Leaves F k
  | 0, j => (genPosNorm M z (Fin.ofNat M j) : F)
  | k + 1, j => (genWeights M z k (j / 2), genWeights M z k ((M - j) / 2))

private theorem gen_shifts {H : ℕ} (z : F) (hz : z ^ H = -1) {j : ℕ} (hj : j < H) :
    z ^ (2 * H - j) = -z ^ (H - j) ∧ z ^ (2 * H - (H - j)) = -z ^ j := by
  constructor
  · rw [show 2 * H - j = H + (H - j) by omega, pow_add, hz, neg_one_mul]
  · rw [show 2 * H - (H - j) = H + j by omega, pow_add, hz, neg_one_mul]

private theorem gen_doubled {H : ℕ} (z : F) (hz : z ^ H = -1) {j : ℕ} (hj : j < H) :
    genNrm (2 * H) z (2 * j) = genNrm (2 * H) z j * genNrm (2 * H) z (H - j) := by
  obtain ⟨h₁, h₂⟩ := gen_shifts z hz hj
  unfold genNrm
  rw [show 2 * H - 2 * j = (H - j) * 2 by omega, show 2 * j = j * 2 by omega,
    pow_mul, pow_mul, h₁, h₂]
  ring

private theorem gen_oriented_norms {M H : ℕ} [NeZero M] (hM : M = 2 * H)
    (z : F) (hz : z ^ H = -1) {j : ℕ} (hj : 0 < j ∧ j < H) (b : Bool) :
    genPosNorm M z (genOriented M j b) = genNrm M z j ∧
      genNegNorm M z (genOriented M j b) = genNrm M z (H - j) := by
  subst hM
  obtain ⟨hl, hh⟩ := hj
  obtain ⟨h₁, h₂⟩ := gen_shifts z hz hh
  cases b with
  | false =>
    have hv : (genOriented (2 * H) j false).val = j := by
      simp only [genOriented, Bool.false_eq_true, ↓reduceIte, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    unfold genPosNorm genNegNorm genNrm
    rw [hv, h₁, h₂]
    exact ⟨by ring, by ring⟩
  | true =>
    have hv : (genOriented (2 * H) j true).val = 2 * H - j := by
      simp only [genOriented, ↓reduceIte, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    unfold genPosNorm genNegNorm genNrm
    rw [hv, show 2 * H - (2 * H - j) = j by omega, h₁, h₂]
    exact ⟨by ring, by ring⟩

private theorem gen_tree {M H : ℕ} [NeZero M] (hM : M = 2 * H)
    (z : F) (hz : z ^ H = -1) (k j : ℕ) (hr : NodeOK M k j) :
    block k (genWeights M z k j) = genNrm M z j ∧
      ∀ p : Position k,
        genPosNorm M z (genExp M k j p) =
          nodeValue false k (genWeights M z k j) (block k (genWeights M z k j)) p ∧
        genNegNorm M z (genExp M k j p) =
          nodeValue true k (genWeights M z k j) (genNrm M z (H - j)) p := by
  subst hM
  induction k generalizing j with
  | zero =>
    have hj : 0 < j ∧ j < H := ⟨hr.1, by have := hr.2.1; omega⟩
    refine ⟨?_, fun p => ?_⟩
    · dsimp only [block, genWeights, genPosNorm, genNrm, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (show j < 2 * H by omega)]
    · dsimp only [genExp, nodeValue]
      have hb : block 0 (genWeights (2 * H) z 0 j) = genNrm (2 * H) z j := by
        dsimp only [block, genWeights, genPosNorm, genNrm, Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (show j < 2 * H by omega)]
      rw [hb]
      exact gen_oriented_norms rfl z hz hj p
  | succ k ih =>
    have hj : 0 < j ∧ j < H := ⟨hr.1, by have := hr.2.1; omega⟩
    obtain ⟨hL_ok, _, h2L⟩ := nodeOK_left hr
    obtain ⟨hR_ok, _, _⟩ := nodeOK_right hr
    obtain ⟨bL, iL⟩ := ih (j / 2) hL_ok
    obtain ⟨bR, iR⟩ := ih ((2 * H - j) / 2) hR_ok
    have hsub : (2 * H - j) / 2 = H - j / 2 := by omega
    have hsub' : H - (2 * H - j) / 2 = j / 2 := by omega
    have hblk : block (k + 1) (genWeights (2 * H) z (k + 1) j) = genNrm (2 * H) z j := by
      dsimp only [block, genWeights]
      rw [bL, bR, hsub, ← gen_doubled z hz (show j / 2 < H by omega), h2L]
    refine ⟨hblk, ?_⟩
    rintro (b | (p | p))
    · dsimp only [genExp, nodeValue]
      rw [hblk]
      exact gen_oriented_norms rfl z hz hj b
    · dsimp only [genExp, genWeights, nodeValue, Bool.false_eq_true, ↓reduceIte]
      rw [bR, hsub]
      exact iL p
    · dsimp only [genExp, genWeights, nodeValue, Bool.false_eq_true, ↓reduceIte]
      rw [bL, ← hsub']
      exact iR p

private def genLoc (d : ℕ) (z a : F) (m : Mask d) : F :=
  ∏ p ∈ selected d m, (a - z ^ (genOrdinary d p).val)

private theorem gen_loc_sq (d : ℕ) (z : F) (hz : z ^ (2 * 2 ^ d) = -1) (m : Mask d) :
    (genLoc d z 1 m) ^ 2 = (-1 : F) ^ (count d m) * z ^ (genExpSum d m) *
      powered d (genWeights (4 * 2 ^ d) z d (2 ^ d)) (signatures d m).1 := by
  have hzM : z ^ (4 * 2 ^ d) = 1 := by
    rw [show 4 * 2 ^ d = (2 * 2 ^ d) * 2 by ring, pow_mul, hz, neg_one_sq]
  have hsq (i : Fin (4 * 2 ^ d)) :
      (1 - z ^ i.val) ^ 2 = (-z ^ i.val) * genPosNorm (4 * 2 ^ d) z i := by
    have hinv : z ^ i.val * z ^ (4 * 2 ^ d - i.val) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le, hzM]
    unfold genPosNorm
    linear_combination (z ^ i.val - 1) * hinv
  have hvalid := (gen_tree (M := 4 * 2 ^ d) (H := 2 * 2 ^ d) (by ring) z hz d (2 ^ d)
    (root_nodeOK d)).2
  have hn := (norm_products d (genWeights (4 * 2 ^ d) z d (2 ^ d)) m).1
  unfold genLoc
  rw [← prod_pow, prod_congr rfl (fun p _ => hsq (genOrdinary d p)), prod_mul_distrib,
    prod_neg, selected_card, genExpSum, prod_pow_eq_pow_sum]
  have hstep (p : Position d) :
      genPosNorm (4 * 2 ^ d) z (genOrdinary d p) =
        nodeValue false d (genWeights (4 * 2 ^ d) z d (2 ^ d))
          (block d (genWeights (4 * 2 ^ d) z d (2 ^ d))) p := (hvalid p).1
  rw [prod_congr rfl (fun p _ => hstep p), hn]

/-! ## 4. General smooth-domain dyadic lift and base-length 256 / 1024 theorems -/

private def genBucket (d : ℕ) (m : Mask d) : Fin (2 * 2 ^ d) :=
  ⟨genExpSum d m % (4 * 2 ^ d) / 2, by
    have := Nat.mod_lt (genExpSum d m) (show 0 < 4 * 2 ^ d by positivity)
    omega⟩

private theorem quotient_half_turn [Finite F] {M s : ℕ} (hM : Even M) (hs : 0 < s)
    (g : Fˣ) (hg : orderOf g = s * M) :
    ((g : F) ^ s) ^ M = 1 ∧ ((g : F) ^ s) ^ (M / 2) = -1 := by
  obtain ⟨H, rfl⟩ := hM
  have hposH : 0 < H := by
    by_contra! hz
    simp only [Nat.le_zero.mp hz, add_zero, mul_zero] at hg
    exact (orderOf_pos g).ne' hg
  have hfull : ((g : F) ^ s) ^ (H + H) = 1 := by
    rw [← pow_mul]
    exact congrArg Units.val (hg ▸ pow_orderOf_eq_one g)
  have hhalf_eq : (H + H) / 2 = H := by omega
  rw [hhalf_eq]
  refine ⟨hfull, (sq_eq_one_iff.mp ?_).resolve_left ?_⟩
  · rw [← pow_mul, show H * 2 = H + H by omega]
    exact hfull
  · intro h1
    have hu : g ^ (s * H) = 1 := Units.ext (by
      change (g : F) ^ (s * H) = 1
      rwa [pow_mul])
    have hdvd := orderOf_dvd_of_pow_eq_one hu
    rw [hg] at hdvd
    have hle := Nat.le_of_dvd (Nat.mul_pos hs hposH) hdvd
    nlinarith

private theorem error_sub_eq {b m : ℕ} (hb : 4 ≤ b) (hm : 1 ≤ m) :
    (2 * b) * m - ((b + 1) * m + (m - 1) + m) = (b - 3) * m + 1 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : b' + 4 - 3 = b' + 1 := by omega
  have h2 : m' + 1 - 1 = m' := by omega
  rw [h1, h2]
  exact (Nat.eq_sub_of_add_eq (by
    ring : ((b' + 1) * (m' + 1) + 1) + ((b' + 4 + 1) * (m' + 1) + m' + (m' + 1)) =
      (2 * (b' + 4)) * (m' + 1))).symm

private theorem cyclic_half_dyadic_exceeds [Finite F] {d v m B width : ℕ}
    (hd : d ≠ 0) (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hu : orderOf g = m * (4 * 2 ^ d))
    (hB : (4 * 2 ^ d) * B < (flatSet d v (2 * 2 ^ d + 1)).card) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) ((2 * 2 ^ d) * m) :
        Set (Fin (4 * 2 ^ d) × Fin m → F)))
      ((((2 * 2 ^ d - 3) * m + 1 : ℕ) : ℝ) / (m * (4 * 2 ^ d) : ℕ)) := by
  classical
  have hb_pos : 0 < 2 * 2 ^ d := by positivity
  have hd_ge : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hb_ge4 : 4 ≤ 2 * 2 ^ d := by
    have : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd_ge)
    omega
  obtain ⟨hzM, hzb⟩ := quotient_half_turn (⟨2 * 2 ^ d, by ring⟩ : Even (4 * 2 ^ d)) hm g hu
  let z : F := (g : F) ^ m
  have hzb' : z ^ (2 * 2 ^ d) = -1 := by
    have hdiv : (4 * 2 ^ d) / 2 = 2 * 2 ^ d := by
      have : 0 < 2 ^ d := by positivity
      omega
    simpa only [z, hdiv] using hzb
  have hmod (t : ℕ) : z ^ t = z ^ (t % (4 * 2 ^ d)) := by
    conv_lhs => rw [← Nat.mod_add_div t (4 * 2 ^ d)]
    rw [pow_add, pow_mul, hzM, one_pow, mul_one]
  let S₀ := flatSet d v (2 * 2 ^ d + 1)
  obtain ⟨k, _, hk_card⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S₀) (t := (univ : Finset (Fin (2 * 2 ^ d)))) (f := genBucket d) (fun _ _ => mem_univ _)
    (show (univ : Finset (Fin (2 * 2 ^ d))).card * (2 * B) < S₀.card by
      rw [card_univ, Fintype.card_fin, show (2 * 2 ^ d) * (2 * B) = (4 * 2 ^ d) * B by ring]
      exact hB)
  let S₁ := S₀.filter fun x => genBucket d x = k
  obtain ⟨m₀, hm₀⟩ : S₁.Nonempty := card_pos.mp ((Nat.zero_le (2 * B)).trans_lt hk_card)
  obtain ⟨hm0_in, hm0_k⟩ := mem_filter.mp hm₀
  obtain ⟨hmsig, hmcnt⟩ := (mem_filter.mp hm0_in).2
  have hpow_eq_m0 (x : Mask d) (hx : x ∈ S₁) : z ^ genExpSum d x = z ^ genExpSum d m₀ := by
    obtain ⟨hx0, hxk⟩ := mem_filter.mp hx
    obtain ⟨hxsig, _⟩ := (mem_filter.mp hx0).2
    have hres : genExpSum d x % (4 * 2 ^ d) = genExpSum d m₀ % (4 * 2 ^ d) := by
      have hk_eq : genExpSum d x % (4 * 2 ^ d) / 2 = genExpSum d m₀ % (4 * 2 ^ d) / 2 :=
        congrArg Fin.val (hxk.trans hm0_k.symm)
      have hxeven : genExpSum d x % (4 * 2 ^ d) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 * 2 ^ d, by ring⟩]
        exact Nat.even_iff.mp (even_genExpSum hd hxsig)
      have hmeven : genExpSum d m₀ % (4 * 2 ^ d) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 * 2 ^ d, by ring⟩]
        exact Nat.even_iff.mp (even_genExpSum hd hmsig)
      omega
    rw [hmod (genExpSum d x), hmod (genExpSum d m₀), hres]
  let r₀ : F := genLoc d z 1 m₀
  have htwo (x : Mask d) (hx : x ∈ S₁) : genLoc d z 1 x ∈ ({r₀, -r₀} : Finset F) := by
    obtain ⟨hx0, _⟩ := mem_filter.mp hx
    obtain ⟨hxsig, hxcnt⟩ := (mem_filter.mp hx0).2
    have hsq_eq : (genLoc d z 1 x) ^ 2 = r₀ ^ 2 := by
      dsimp only [r₀]
      rw [gen_loc_sq d z hzb' x, gen_loc_sq d z hzb' m₀, hxcnt, hmcnt,
        hxsig, hmsig, hpow_eq_m0 x hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · simp only [mem_insert, mem_singleton, heq, true_or]
    · simp only [mem_insert, mem_singleton, hneg, or_true]
  obtain ⟨vStar, _, hv_card⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S₁) (t := ({r₀, -r₀} : Finset F)) (f := genLoc d z 1) htwo
    ((Nat.mul_le_mul_right B (card_le_two (a := r₀) (b := -r₀))).trans_lt hk_card)
  let G := S₁.filter fun x => genLoc d z 1 x = vStar
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let a := ReservedFiberList.cyclicLabels hm g hu
  have label (i : Fin (4 * 2 ^ d)) : a i = z ^ i.val := by
    change (g : F) ^ (m * i.val) = z ^ i.val
    rw [pow_mul]
  have evaluate (x : Mask d) (w : F) :
      (TwoAnchorListWitness.locator a (genSubset d x)).eval w = genLoc d z w x := by
    simp [TwoAnchorListWitness.locator, genSubset, eval_prod, genLoc, label]
  let posAnchor : Fin (4 * 2 ^ d) := ⟨0, by positivity⟩
  let negAnchor : Fin (4 * 2 ^ d) :=
    ⟨2 * 2 ^ d, by have : 0 < 2 ^ d := (by positivity); omega⟩
  have hpm : posAnchor ≠ negAnchor := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [posAnchor, negAnchor] at hv
    have : 0 < 2 ^ d := by positivity
    omega
  let family := G.image (genSubset d)
  let c : F := (-1 : F) ^ (2 * 2 ^ d + 1) * z ^ (genExpSum d m₀)
  have hshape (S : Finset (Fin (4 * 2 ^ d))) (hS : S ∈ family) :
      S.card = 2 * 2 ^ d + 1 ∧ posAnchor ∉ S ∧ negAnchor ∉ S := by
    obtain ⟨x, hxG, rfl⟩ := mem_image.mp hS
    obtain ⟨hx1, _⟩ := mem_filter.mp hxG
    obtain ⟨hx0, _⟩ := mem_filter.mp hx1
    exact ⟨(genSubset_card d x).trans (mem_filter.mp hx0).2.2, genSubset_omits d x⟩
  have hconst (S : Finset (Fin (4 * 2 ^ d))) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval 0 = c := by
    obtain ⟨x, hxG, rfl⟩ := mem_image.mp hS
    obtain ⟨hx1, _⟩ := mem_filter.mp hxG
    obtain ⟨hx0, _⟩ := mem_filter.mp hx1
    obtain ⟨_, hxcnt⟩ := (mem_filter.mp hx0).2
    rw [evaluate x 0]
    unfold genLoc
    simp only [zero_sub, prod_neg, selected_card, hxcnt, prod_pow_eq_pow_sum]
    rw [← genExpSum, hpow_eq_m0 x hx1]
  have hanchor (S : Finset (Fin (4 * 2 ^ d))) (hS : S ∈ family) :
      (TwoAnchorListWitness.locator a S).eval (a posAnchor) ∈ ({vStar} : Finset F) ∨
        (TwoAnchorListWitness.locator a S).eval (a negAnchor) ∈ (∅ : Finset F) := by
    obtain ⟨x, hxG, rfl⟩ := mem_image.mp hS
    rw [evaluate x (a posAnchor), label posAnchor]
    have h1 : z ^ posAnchor.val = 1 := pow_zero z
    rw [h1]
    exact Or.inl (mem_singleton.mpr (mem_filter.mp hxG).2)
  have hlow := TwoAnchorListWitness.locator_list_lower (ReservedFiberList.cyclicDomain g hu) a
    (fun i => Units.ne_zero (g ^ (m * i.val)))
    (ReservedFiberList.cyclicDomain_pow hm g hu) posAnchor negAnchor hpm
    ({vStar} : Finset F) (∅ : Finset F) family c (2 * 2 ^ d) m hb_pos hshape hconst hanchor
    (by simp only [card_singleton, one_mul, Fintype.card_fin, le_refl])
    (by simp only [card_empty, zero_mul, Nat.zero_le])
    (by
      simp only [card_singleton, card_empty, one_mul, zero_mul, add_zero, Fintype.card_fin]
      omega)
  have hfam_card : family.card = G.card := card_image_of_injective _ (genSubset_injective d)
  have hpop : (B : ℕ∞) < family.card := by exact_mod_cast hfam_card.symm ▸ hv_card
  have hrad_eq :
      (((Fintype.card (Fin (4 * 2 ^ d) × Fin m) -
        ((2 * 2 ^ d + 1) * Fintype.card (Fin m) + (Fintype.card (Fin m) - 1) + m) : ℕ) : ℝ) /
        Fintype.card (Fin (4 * 2 ^ d) × Fin m)) =
      ((((2 * 2 ^ d - 3) * m + 1 : ℕ) : ℝ) / (m * (4 * 2 ^ d) : ℕ)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hnum : (4 * 2 ^ d) * m - ((2 * 2 ^ d + 1) * m + (m - 1) + m) =
        (2 * 2 ^ d - 3) * m + 1 := by
      rw [show 4 * 2 ^ d = 2 * (2 * 2 ^ d) by ring]
      exact error_sub_eq hb_ge4 hm
    rw [hnum, Nat.mul_comm (4 * 2 ^ d) m]
  rw [hrad_eq, Fintype.card_fin] at hlow
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) ((2 * 2 ^ d) * m) :
      Set (Fin (4 * 2 ^ d) × Fin m → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) ((2 * 2 ^ d) * m) :
        Set (Fin (4 * 2 ^ d) × Fin m → F)))
    (fun _ h _ => h) _)

/-- Any dyadic depth `d ≥ 1` whose uniform mode `flat d v` at size `2 * 2^d + 1`
exceeds `(4 * 2^d) * B` forces list failure at `(2 * 2^d - 3) * m + 1` errors on
every smooth domain of length `m * (4 * 2^d)` and every positive interleaving width. -/
theorem smooth_half_dyadic_exceeds [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {d v m B width : ℕ}
    (hd : d ≠ 0) (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = m * (4 * 2 ^ d))
    (hB : (4 * 2 ^ d) * B < (flatSet d v (2 * 2 ^ d + 1)).card) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D ((2 * 2 ^ d) * m) width)
      ((((2 * 2 ^ d - 3) * m + 1 : ℕ) : ℝ) / Fintype.card I) := by
  classical
  obtain ⟨sites, hsite⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I sites
  have hc : Nat.card H = m * (4 * 2 ^ d) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr sites, hn]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have ho : orderOf g = m * (4 * 2 ^ d) := hg.trans hc
  have hu : orderOf g.val = m * (4 * 2 ^ d) :=
    (orderOf_injective H.subtype Subtype.val_injective g).trans ho
  let A := Fin (4 * 2 ^ d) × Fin m
  let idx : A ≃ Fin (m * (4 * 2 ^ d)) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (j : A) : H := g ^ (idx j).val
  let powers : A ≃ H := Equiv.ofBijective point ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun j t he => idx.injective (Fin.ext ((IsPrimitiveRoot.iff_orderOf.mpr ho).pow_inj
      (idx j).isLt (idx t).isLt he)),
     by rw [← Nat.card_eq_fintype_card (α := H), hc, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Nat.mul_comm]⟩)
  let e := sites.trans powers.symm
  have scale (j : I) :
      D j = (ReedSolomon.Smooth.a D : F) * ReservedFiberList.cyclicDomain g.val hu (e j) := by
    rw [hsite]
    apply congrArg (_ * ·)
    have h : sites j = point (e j) := (powers.apply_symm_apply (sites j)).symm
    exact congrArg (fun x : H => ((x : Fˣ) : F)) h
  rw [hn]
  exact (cyclic_half_dyadic_exceeds hd hm hw g.val hu hB).trans_le
    (SmoothSignedListProfile.list_le_of_scale e (ReedSolomon.Smooth.a D) scale
      ((2 * 2 ^ d) * m) width _)

end FieldNorms

section PrizeConsequences

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I]

/-- On every smooth domain of length `n = m * 256 ≥ 256` over `|F| < 2^256`, every
positive interleaving width fails the 128-bit rate-`1/2` list budget by `125 * m + 1`
errors (improving `SmoothReservedListBoundary`'s `126 * m + 1` by `m` errors). -/
theorem rate_half_finite_failure (D : I ↪ F) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width]
    (hlen : 256 ≤ Fintype.card I) (field : Fintype.card F < 2 ^ 256) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card I = m * 256 ∧
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
        (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
          (gridPt (ι := I) (125 * m + 1) : ℝ) : ℝ≥0∞) := by
  have hp : ∃ b : ℕ, (256 : ℕ) = 2 ^ b := ⟨8, rfl⟩
  obtain ⟨m, hm, hn, hdim⟩ := dimensions D 0 hp hlen (by decide)
  refine ⟨m, hm, hn, ?_⟩
  have hbudget : 256 * RankReview.budget F (prizeThreshold : ℝ≥0) < (flatSet 6 7 129).card := by
    rw [RankExecutable.prizeBudget]
    exact (Nat.mul_le_mul_left 256 (prize_budget Fintype.card_pos field).1.le).trans_lt count_depth6
  have bad := smooth_half_dyadic_exceeds D (d := 6) (v := 7) (by decide) hm (NeZero.pos width)
    (by simpa only [show 4 * 2 ^ 6 = 256 by decide] using hn)
    (by
      simpa only [show 4 * 2 ^ 6 = 256 by decide, show 2 * 2 ^ 6 + 1 = 129 by decide]
        using hbudget)
  have bad' : (RankReview.budget F (prizeThreshold : ℝ≥0) : ℕ∞) <
      Lambda (ListInterpolationBoundary.words D ((2 * 2 ^ 6) * m) width)
        ((((125 * m + 1 : ℕ) : ℝ) / Fintype.card I)) := by
    simpa only [show 2 * 2 ^ 6 - 3 = 125 by decide] using bad
  have hgrid : (((125 * m + 1 : ℕ) : ℝ) / Fintype.card I) =
      (gridPt (ι := I) (125 * m + 1) : ℝ) := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast]
  have hdim' : prizeDimension (ι := I) 0 = (2 * 2 ^ 6) * m := by
    simpa only [show 256 / prizeDenominator 0 = 2 * 2 ^ 6 by decide] using hdim
  rw [hdim', ← hgrid]
  apply lt_of_not_ge
  intro safe
  exact bad'.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)

/-- Uniform rate-`1/2` failure radius `63 / 128` (`= 126 / 256 < 127 / 256`) across all
smooth domains of length at least `256` and field orders below `2^256`. -/
theorem rate_half_uniform_failure (D : I ↪ F) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width]
    (hlen : 256 ≤ Fintype.card I) (field : Fintype.card F < 2 ^ 256)
    {δ : ℝ≥0} (hδ : 63 / 128 ≤ δ) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (δ : ℝ) : ℝ≥0∞) := by
  obtain ⟨m, hm, len, fail⟩ := rate_half_finite_failure D width hlen field
  have hrad : (gridPt (ι := I) (125 * m + 1) : ℝ) ≤ (δ : ℝ) := by
    apply le_trans _ (show ((63 / 128 : ℝ≥0) : ℝ) ≤ (δ : ℝ) by exact_mod_cast hδ)
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, len]
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (125 * m + 1) * 128 ≤ 63 * (m * 256) by omega)
  exact fail.trans_le (by exact_mod_cast Lambda_mono hrad)

/-- For smooth domains strictly longer than `256`, the uniform rate-`1/2` failure
radius improves further from `253 / 512` to `251 / 512`. -/
theorem rate_half_longer_failure (D : I ↪ F) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width]
    (hlen : 256 < Fintype.card I) (field : Fintype.card F < 2 ^ 256) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        ((251 : ℝ) / 512) : ℝ≥0∞) := by
  obtain ⟨m, hm, len, fail⟩ := rate_half_finite_failure D width hlen.le field
  have hmore : 2 ≤ m := by omega
  have hrad : (gridPt (ι := I) (125 * m + 1) : ℝ) ≤ (251 : ℝ) / 512 := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, len]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (125 * m + 1) * 512 ≤ 251 * (m * 256) by omega)
  exact fail.trans_le (by exact_mod_cast Lambda_mono hrad)

/-- Refutation of the rate-`1/2` base-length attainment hypothesis in
`SmoothBaseSubfieldObstruction`: no smooth domain of length `≥ 256` over a field of
size `< 2^256` can satisfy the 128-bit list budget throughout `[0, 127 / 256)`. -/
theorem rate_half_no_base_attainment (D : I ↪ F) [ReedSolomon.Smooth D] (width : ℕ) [NeZero width]
    (hlen : failureLength 0 ≤ Fintype.card I) (field : Fintype.card F < 2 ^ 256) :
    ¬ (∀ δ : ℝ≥0, δ < failureRadius 0 →
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
        (δ : ℝ) : ℝ≥0∞) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F) := by
  intro accept
  have hlt : (63 / 128 : ℝ≥0) < failureRadius 0 := by norm_num [failureRadius]
  have hsafe := accept (63 / 128) hlt
  have hbad := rate_half_uniform_failure D width
    (by simpa only [show failureLength 0 = 256 by rfl] using hlen) field (le_refl _)
  exact hbad.not_ge hsafe

/-- The operational support-rank list answer at rate `1/2` is at most `125 * m + 1`
on every smooth domain of length `m * 256 ≥ 256` over `|F| < 2^256`. -/
theorem rate_half_first_failure_le (D : I ↪ F) [ReedSolomon.Smooth D]
    (width : ℕ) [NeZero width] (hlen : 256 ≤ Fintype.card I) (field : Fintype.card F < 2 ^ 256) :
    ∃ (m : ℕ) (e : Fin (Fintype.card I + 1)), 0 < m ∧ Fintype.card I = m * 256 ∧
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := I) 0) width = some e ∧
      e.val ≤ 125 * m + 1 := by
  obtain ⟨m, hm, len, fail⟩ := rate_half_finite_failure D width hlen field
  have room : 125 * m + 1 ≤ Fintype.card I := by omega
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) 0) width (Nat.div_le_self _ _)
    (gridPt (ι := I) (125 * m + 1)) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := I) 0) width with
  | none => rw [ans] at cert; exact (fail.not_ge (cert.mpr trivial)).elim
  | some e =>
    refine ⟨m, e, hm, len, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤
      ((125 * m + 1 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast Fintype.card_pos)).mp cutoff

/-- At the rate-`1/2` saturation base `1024` (`d = 8`), closed lists exceed `|F|^2`
already at `509 * m + 1` errors (improving `SmoothReservedListBoundary`'s `510 * m + 1`). -/
theorem rate_half_exceeds_field_square (D : I ↪ F) [ReedSolomon.Smooth D] (width : ℕ)
    [NeZero width] (hlen : 1024 ≤ Fintype.card I) (field : Fintype.card F < 2 ^ 256) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card I = m * 1024 ∧
      ((Fintype.card F ^ 2 : ℕ) : ℕ∞) <
        Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) 0) width)
          (gridPt (ι := I) (509 * m + 1) : ℝ) := by
  have hp : ∃ b : ℕ, (1024 : ℕ) = 2 ^ b := ⟨10, rfl⟩
  obtain ⟨m, hm, hn, hdim⟩ := dimensions D 0 hp hlen (by decide)
  refine ⟨m, hm, hn, ?_⟩
  have hsq : Fintype.card F ^ 2 < (2 ^ 256) ^ 2 := Nat.pow_lt_pow_left field (by decide : 2 ≠ 0)
  have hbudget : 1024 * Fintype.card F ^ 2 < (flatSet 8 9 513).card :=
    (Nat.mul_le_mul_left 1024 hsq.le).trans_lt count_depth8
  have bad := smooth_half_dyadic_exceeds D (d := 8) (v := 9) (by decide) hm (NeZero.pos width)
    (by simpa only [show 4 * 2 ^ 8 = 1024 by decide] using hn)
    (by
      simpa only [show 4 * 2 ^ 8 = 1024 by decide, show 2 * 2 ^ 8 + 1 = 513 by decide]
        using hbudget)
  have hgrid : (((509 * m + 1 : ℕ) : ℝ) / Fintype.card I) =
      (gridPt (ι := I) (509 * m + 1) : ℝ) := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast]
  have hdim' : prizeDimension (ι := I) 0 = (2 * 2 ^ 8) * m := by
    simpa only [show 1024 / prizeDenominator 0 = 2 * 2 ^ 8 by decide] using hdim
  rw [hdim', ← hgrid]
  simpa only [show 2 * 2 ^ 8 - 3 = 509 by decide] using bad

end PrizeConsequences

#print axioms count_depth6
#print axioms count_depth6_130
#print axioms count_depth6_130_density
#print axioms count_depth8
#print axioms smooth_half_dyadic_exceeds
#print axioms rate_half_finite_failure
#print axioms rate_half_uniform_failure
#print axioms rate_half_longer_failure
#print axioms rate_half_no_base_attainment
#print axioms rate_half_first_failure_le
#print axioms rate_half_exceeds_field_square

end ProximityGap.CarbonListConstHalfBase256
