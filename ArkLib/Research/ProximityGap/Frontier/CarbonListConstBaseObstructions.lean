/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.SmoothBaseSubfieldObstruction
import ArkLib.Research.ProximityGap.Frontier.SmoothSignedListProfile
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-!
# Reciprocal-tree base-length list obstructions and dyadic cutoffs at rates 1/4, 1/8, and 1/16

In `SmoothBaseSubfieldObstruction`, base-length list attainment at `n = 256` (rates `1/4`
and `1/8`) and `n = 512` (rate `1/16`) was analyzed by fixing the root product together
with one extra elementary symmetric coefficient over `F` (or an embedded root-of-unity
subfield `K ↪ F`). Pigeonholing over that extra field coefficient costs a factor of `|F|`
(or `|K|`), capping the unconditional full-alphabet cutoffs `fieldLimit` at
`~1.47 × 10^50` (rate `1/4`), `~2.03 × 10^39` (rate `1/8`), and `~3.09 × 10^44`
(rate `1/16`) — below the two designated prize primes `P₁ ≈ 3.65 × 10^47` and
`P₂ ≈ 7.31 × 10^47` at rates `1/8` and `1/16`.

This module replaces the coefficient pigeonhole by the depth-`d` dyadic reciprocal norm
tree on `Fin (4 * 2^d)` (`d = 6` for `h = 256`, `d = 7` for `h = 512`). Fixing the
uniform leaf signature `flat d v` (`v = 4, 2, 2` at sizes `s = 65, 33, 33`) forces even
exponent sum and makes the squared locator value `L(1)^2` depend only on the `2 * 2^d`
product bucket. Pigeonholing therefore divides by only `4 * 2^d` (`256` or `512`),
completely eliminating the `|F|` factor and yielding two extra anchor agreements across
all smooth dyadic multiples `n = m * h`:

1. **All-rate smooth dyadic lift (`smooth_dyadic_flat_exceeds`)**: whenever
   `(4 * 2^d) * B < (flatSet d v (b + 1)).card` (`b + 3 ≤ 4 * 2^d`), every smooth domain
   of length `m * (4 * 2^d)` and every positive interleaving width exceeds budget `B` at
   `(4 * 2^d - b - 3) * m + 1` errors (`189 * m + 1`, `221 * m + 1`, `477 * m + 1`),
   improving `SmoothReservedListBoundary`'s `190 * m + 1`, `222 * m + 1`, `478 * m + 1`
   by `m` errors (`379/512`, `443/512`, `955/1024` for `n > h`, and `95/128`, `111/128`,
   `239/256` uniformly for `n ≥ h`).
2. **Base-length field and quadratic-extension obstructions (`reciprocal_field_cutoff_iff`,
   `reciprocal_base_predecessor_fails`, `quadratic_extension_predecessor_fails`,
   `attainment_requires_reciprocal`)**: using a 9-point windowed DP lower bound on
   `flatSet`, the ambient 128-bit field cutoffs rise by `4.37 × 10^20×` (rate `1/4`, to
   `~6.42 × 10^69 ≈ 2^231.9`), `9.09 × 10^16×` (rate `1/8`, to `~1.84 × 10^56 ≈ 2^186.9`),
   and `1.84 × 10^13×` (rate `1/16`, to `~5.68 × 10^57 ≈ 2^191.8`), while every quadratic
   extension `F / K` (`[F : K] = 2`, with no root-of-unity divisibility condition on `K`)
   is excluded up to `|K| ≤ 8.02 × 10^34`, `1.36 × 10^28`, and `7.54 × 10^28`.
3. **Designated prize primes (`First.dyadic_failures`, `Second.dyadic_failures`)**: both
   `PrizeShapePrimeP30.P` and `PrizeShapePrimeP30Second.P` lie strictly below all three
   cutoffs, refuting base-length attainment of `191/256`, `223/256`, and `479/512` and
   establishing `189 * m + 1`, `221 * m + 1`, `477 * m + 1` across every smooth dyadic
   evaluation domain over both prime fields.
-/

set_option autoImplicit false

namespace ProximityGap.CarbonListConstBaseObstructions

open Code Finset Polynomial ProximityPrize
open GrandChallenges SmoothPrizeCapacityTable SmoothReservedListBoundary
open QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open QuotientMaskPositions QuotientMaskNorms QuotientMaskLocator
open scoped NNReal ENNReal BigOperators

/-! ## 1. Nine-point windowed dynamic programming for low-rate uniform leaf signatures -/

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

/-- Starting subset size of the 9-point DP window around `2^d / rDiv`. -/
def wbase (rDiv d : ℕ) : ℕ := 2 ^ d / rDiv - 4

/-- Nine consecutive subset-size lower bounds starting at `wbase rDiv d`. -/
structure Win9Row where
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ)
deriving DecidableEq

/-- Read one of the nine window slots (`0` outside `0..8`). -/
def Win9Row.get (r : Win9Row) : ℕ → ℕ
  | 0 => r.c0 | 1 => r.c1 | 2 => r.c2 | 3 => r.c3 | 4 => r.c4
  | 5 => r.c5 | 6 => r.c6 | 7 => r.c7 | 8 => r.c8 | _ => 0

/-- Five leaf-sum rows (`v = 0, ..., 4`) stored eagerly as structure fields. -/
structure Win5Grid where
  (r0 r1 r2 r3 r4 : Win9Row)
deriving DecidableEq

/-- Read row `v` (`0..4`). -/
def Win5Grid.row (g : Win5Grid) : ℕ → Win9Row
  | 0 => g.r0 | 1 => g.r1 | 2 => g.r2 | 3 => g.r3 | 4 => g.r4
  | _ => .mk 0 0 0 0 0 0 0 0 0

/-- Convolve two 9-point window rows of `g` across the four root-pair choices. -/
def nextCell9 (rDiv d : ℕ) (g : Win5Grid) (v s : ℕ) : ℕ :=
  ∑ p : Choice × Fin 9,
    let a := occ p.1
    let bp := wbase rDiv d
    let s1 := bp + p.2.val
    if a ≤ v ∧ a + s1 + bp ≤ s ∧ s - a - s1 - bp < 9 then
      (g.row (v - a)).get p.2.val * (g.row (v - a)).get (s - a - s1 - bp)
    else 0

private def nextRow9 (rDiv d : ℕ) (g : Win5Grid) (v : ℕ) : Win9Row :=
  let b := wbase rDiv (d + 1)
  .mk (nextCell9 rDiv d g v b) (nextCell9 rDiv d g v (b + 1)) (nextCell9 rDiv d g v (b + 2))
    (nextCell9 rDiv d g v (b + 3)) (nextCell9 rDiv d g v (b + 4)) (nextCell9 rDiv d g v (b + 5))
    (nextCell9 rDiv d g v (b + 6)) (nextCell9 rDiv d g v (b + 7)) (nextCell9 rDiv d g v (b + 8))

/-- Advance the 5-row window table by one dyadic tree depth. -/
def stepGrid9 (rDiv d : ℕ) (g : Win5Grid) : Win5Grid :=
  .mk (nextRow9 rDiv d g 0) (nextRow9 rDiv d g 1) (nextRow9 rDiv d g 2)
    (nextRow9 rDiv d g 3) (nextRow9 rDiv d g 4)

/-- Every window entry of `g` lower-bounds the corresponding `flatSet` cardinality. -/
def GridValid9 (rDiv d : ℕ) (g : Win5Grid) : Prop :=
  ∀ v ≤ 4, ∀ i < 9, (g.row v).get i ≤ (flatSet d v (wbase rDiv d + i)).card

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

private theorem nextCell9_le {rDiv d : ℕ} {g : Win5Grid} (hg : GridValid9 rDiv d g)
    {v : ℕ} (hv : v ≤ 4) (s : ℕ) :
    nextCell9 rDiv d g v s ≤ (flatSet (d + 1) v s).card := by
  classical
  let active (p : Choice × Fin 9) : Prop :=
    occ p.1 ≤ v ∧
      occ p.1 + (wbase rDiv d + p.2.val) + wbase rDiv d ≤ s ∧
      s - occ p.1 - (wbase rDiv d + p.2.val) - wbase rDiv d < 9
  let subBlock (p : Choice × Fin 9) : Finset (Choice × Mask d × Mask d) :=
    if active p then
      ({p.1} : Finset Choice) ×ˢ
        (flatSet d (v - occ p.1) (wbase rDiv d + p.2.val) ×ˢ
          flatSet d (v - occ p.1) (s - occ p.1 - (wbase rDiv d + p.2.val)))
    else ∅
  have hterm (p : Choice × Fin 9) :
      (let a := occ p.1
       let bp := wbase rDiv d
       let s1 := bp + p.2.val
       if a ≤ v ∧ a + s1 + bp ≤ s ∧ s - a - s1 - bp < 9 then
         (g.row (v - a)).get p.2.val * (g.row (v - a)).get (s - a - s1 - bp)
       else 0) ≤ (subBlock p).card := by
    by_cases hp : active p
    · have ⟨_ha, hlo, hhi⟩ := hp
      have heq : wbase rDiv d +
          (s - occ p.1 - (wbase rDiv d + p.2.val) - wbase rDiv d) =
          s - occ p.1 - (wbase rDiv d + p.2.val) := by omega
      simp only [active, subBlock, _ha, hlo, hhi, and_self, ↓reduceIte, card_product,
        card_singleton, one_mul]
      conv_rhs => rw [← heq]
      exact Nat.mul_le_mul (hg (v - occ p.1) (by omega) p.2.val p.2.isLt)
        (hg (v - occ p.1) (by omega) _ hhi)
    · simp only [active, subBlock, hp, ↓reduceIte, card_empty, le_refl]
  have hdisj : ((univ : Finset (Choice × Fin 9)) : Set (Choice × Fin 9)).PairwiseDisjoint
      subBlock := by
    intro p _ q _ hpq
    refine disjoint_left.mpr fun m hmp hmq => hpq ?_
    by_cases ha : active p <;> by_cases hb : active q
    · simp only [subBlock, ha, hb, ↓reduceIte, mem_product, mem_singleton] at hmp hmq
      have hc : p.1 = q.1 := hmp.1.symm.trans hmq.1
      have hcnt1 : count d m.2.1 = wbase rDiv d + p.2.val :=
        (mem_filter.mp hmp.2.1).2.2
      have hcnt2 : count d m.2.1 = wbase rDiv d + q.2.val :=
        (mem_filter.mp hmq.2.1).2.2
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
    nextCell9 rDiv d g v s ≤ ∑ p : Choice × Fin 9, (subBlock p).card :=
      sum_le_sum fun p _ => hterm p
    _ = (univ.biUnion subBlock).card := (card_biUnion hdisj).symm
    _ ≤ (flatSet (d + 1) v s).card :=
      (card_le_card hsub : (univ.biUnion subBlock).card ≤ (flatSet (d + 1) v s).card)

private theorem stepGrid9_sound {rDiv d : ℕ} {g h : Win5Grid}
    (hg : GridValid9 rDiv d g) (heq : stepGrid9 rDiv d g = h) : GridValid9 rDiv (d + 1) h := by
  subst heq
  intro v hv i hi
  have hcell := nextCell9_le hg hv (wbase rDiv (d + 1) + i)
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa only [stepGrid9, Win5Grid.row, nextRow9, Win9Row.get, Nat.add_zero] using hcell

private def g0 : Win5Grid := .mk
  (.mk 1 0 0 0 0 0 0 0 0) (.mk 0 2 0 0 0 0 0 0 0) (.mk 0 0 1 0 0 0 0 0 0)
  (.mk 0 0 0 0 0 0 0 0 0) (.mk 0 0 0 0 0 0 0 0 0)

private def g1 : Win5Grid := .mk
  (.mk 1 0 0 0 0 0 0 0 0) (.mk 0 2 4 0 0 0 0 0 0) (.mk 0 0 1 8 1 0 0 0 0)
  (.mk 0 0 0 0 4 2 0 0 0) (.mk 0 0 0 0 0 0 1 0 0)

private def g2 : Win5Grid := .mk
  (.mk 1 0 0 0 0 0 0 0 0) (.mk 0 2 4 16 16 0 0 0 0) (.mk 0 0 1 8 33 48 66 16 1)
  (.mk 0 0 0 0 4 18 48 132 48) (.mk 0 0 0 0 0 0 1 16 66)

private def qg3 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0) (.mk 80 192 384 512 256 0 0 0 0)
  (.mk 33 176 514 1392 3013 4768 6918 7408 5958)
  (.mk 4 18 112 452 1648 4634 9476 16620 22256)
  (.mk 0 0 1 16 130 656 2277 5672 12487)

private def qg4 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0) (.mk 385024 491520 458752 262144 65536 0 0 0 0)
  (.mk 1411790 3576288 8152992 17131264 32989117 57835392 91170388 127197728 154404320)
  (.mk 685904 2333100 6813592 17833328 42690304 93555866 188190852 345063288 571579968)
  (.mk 80197 356832 1348850 4443888 13216206 36076592 90421791 207999400 432488425)

private def qg5 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0)
  (.mk 518617300992 304942678016 128849018880 34359738368 4294967296 0 0 0 0)
  (.mk 283457027324972 679639373944512 1503109026488688 3084867309476992 5902324552122121
    10118086339545856 16236023849715720 24228314057117504 33212424924420176)
  (.mk 402169443201216 1135515773501848 2952211209395184 7154323345095200 16287378671442368
    33873888490609170 65152988206972836 117532823386773216 197239659546476272)
  (.mk 155436070378448 510296688517536 1518922982326234 4180257899712880 10757589248831978
    25947682178475200 56747903387086705 115817740779355432 220973206726967653)

private def qg6 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0)
  (.mk 42012459627873503805440 11473874813847341105152 2287396265139984400384
    295147905179352825856 18446744073709551616 0 0 0 0)
  (.mk 9798642291489384306376170320920 23032773559707750814492195475840
    50217810805835151724373822717088 102637603870221873709601802111744
    197833993565102609111941887377617 337592955741912639728924643630592
    543362294956574296311603376531088 819473575912004328922324742705792
    1145957839565468343282516928271840)
  (.mk 45647814868571956173803043344128 126074667917864949981523909350192
    322751204652590843755213797916256 775992426990064001883862575923648
    1765502456209789071574613833781248 3573253700533474583299469940365986
    6791290926006644876898943792201028 12151530508011327543832266140294192
    20271480579021648519590049542260112)
  (.mk 36149879188177797503244962574948 111664148352626950500827181532480
    317031239405387553407672575960896 839089188641858662038906485350464
    2093281777181376506863386779295256 4833163105090110452283549927772992
    10086807517540773389999909729593449 19854045459708103481052949590299016
    36657980512658448336015318609340213)

private def eg3 : Win5Grid := .mk
  (.mk 1 0 0 0 0 0 0 0 0) (.mk 0 2 4 16 80 192 384 512 256)
  (.mk 0 0 1 8 33 176 514 1392 3013) (.mk 0 0 0 0 4 18 112 452 1648)
  (.mk 0 0 0 0 0 0 1 16 130)

private def eg4 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0) (.mk 80 448 1664 5632 17664 48128 116736 237568 385024)
  (.mk 33 176 1026 4208 16197 57952 189454 554480 1428174)
  (.mk 4 18 112 708 3440 15642 64132 242172 800752)
  (.mk 0 0 1 16 130 912 5221 25064 108495)

private def eg5 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0)
  (.mk 10641408 42270720 152305664 501743616 1517092864 4150788096 10397679616 23966253056
    50096766976)
  (.mk 8387022 39443808 168388016 663126272 2431750125 8146437888 25394300100 72735173152
    194356042704)
  (.mk 1810256 10005420 49311384 222584848 932808000 3639770874 12949781508 43142549592
    131475503488)
  (.mk 118085 770016 4418546 22862960 109145054 485914160 1994474079 7548132392 26806535545)

private def eg6 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0)
  (.mk 97903151373352960 369434463823724544 1286075833064095744 4175864554347036672
    12726426429525327872 34563845727985860608 88087404570721910784 209306658553276137472
    459072312555639668736)
  (.mk 168566572657656940 747615014991349696 3066178709280070480 11764150272313688192
    42619604597016039849 138580058539748828672 420916991892134815976 1201433714975706126144
    3193799597666713326896)
  (.mk 64105348940019648 320265213265564184 1462780409337733872 6213610283654972384
    24776990096263420736 92152653530600255826 308560323148685104420 971427262434105017760
    2865642851129578248816)
  (.mk 8046138662379056 45417855572062624 231755935533427930 1088467401670302064
    4776134425435639082 19711088587410438336 74403475139255590705 257097898924558956328
    835523949316430758565)

private def sg4 : Win5Grid := .mk
  (.mk 1 0 0 0 0 0 0 0 0) (.mk 0 2 4 16 80 448 1664 5632 17664)
  (.mk 0 0 1 8 33 176 1026 4208 16197) (.mk 0 0 0 0 4 18 112 708 3440)
  (.mk 0 0 0 0 0 0 1 16 130)

private def sg5 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0) (.mk 80 448 2688 12800 56576 240640 788480 2957312 10641408)
  (.mk 33 176 1026 6256 31557 149600 679694 2474992 9517518)
  (.mk 4 18 112 708 4464 24858 130692 647164 2650096)
  (.mk 0 0 1 16 130 912 6245 38888 217807)

private def sg6 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0)
  (.mk 27746304 158007296 809762816 3921674240 17952473088 72847196160 280041095168 986525466624
    3249092427776)
  (.mk 14250446 89311584 517426096 2723947776 13605073389 62279981824 261469806276 1038736465440
    3776241104336)
  (.mk 2252624 15649708 98825880 582601744 3147507008 16092484346 73997288452 320425923672
    1310264506752)
  (.mk 118085 921568 6374386 40708208 245012958 1362736688 7060580959 32992995368 147997774713)

private def sg7 : Win5Grid := .mk
  (.mk 0 0 0 0 0 0 0 0 0)
  (.mk 2891251654789693440 16066976310735405056 83015006859380654080 402027347341589086208
    1839248022170224295936 7436498453073032642560 28361225924095634309120
    101705325120293452120064 338812732091027402260480)
  (.mk 2089088267787496556 12806602981809975232 72209854493092171600 380909089178947106944
    1892198792782054903209 8547066543055213940224 35433204003042409258216
    138127860216854417538880 503914160927753653782832)
  (.mk 452202564370446272 3043782168119730712 18738047588928983792 106826644217866095584
    571988882164181048128 2870183118286747781458 12933508529710645835044
    54482323513061249871264 215208673115830093019760)
  (.mk 34333107930772016 255715536356757920 1723342700743507162 10679419714494589296
    61648387634872272170 335246547921444128960 1681769127848725104433 7630269815529289926440
    32623324908355670682277)

private theorem valid_g0 {rDiv : ℕ} (_hr : 0 < rDiv) : GridValid9 rDiv 0 g0 := by
  have hw : wbase rDiv 0 = 0 := by
    unfold wbase
    exact Nat.sub_eq_zero_of_le
      ((Nat.div_le_self (2 ^ 0) rDiv).trans (by decide : 2 ^ 0 ≤ 4))
  intro v hv i hi
  rw [hw, zero_add]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem valid_q1 : GridValid9 1 1 g1 := stepGrid9_sound (valid_g0 (by decide)) (by decide)
private theorem valid_q2 : GridValid9 1 2 g2 := stepGrid9_sound valid_q1 (by decide)
private theorem valid_qg3 : GridValid9 1 3 qg3 := stepGrid9_sound valid_q2 (by decide)
private theorem valid_qg4 : GridValid9 1 4 qg4 := stepGrid9_sound valid_qg3 (by decide)
private theorem valid_qg5 : GridValid9 1 5 qg5 := stepGrid9_sound valid_qg4 (by decide)
private theorem valid_qg6 : GridValid9 1 6 qg6 := stepGrid9_sound valid_qg5 (by decide)

private theorem valid_e1 : GridValid9 2 1 g1 := stepGrid9_sound (valid_g0 (by decide)) (by decide)
private theorem valid_e2 : GridValid9 2 2 g2 := stepGrid9_sound valid_e1 (by decide)
private theorem valid_eg3 : GridValid9 2 3 eg3 := stepGrid9_sound valid_e2 (by decide)
private theorem valid_eg4 : GridValid9 2 4 eg4 := stepGrid9_sound valid_eg3 (by decide)
private theorem valid_eg5 : GridValid9 2 5 eg5 := stepGrid9_sound valid_eg4 (by decide)
private theorem valid_eg6 : GridValid9 2 6 eg6 := stepGrid9_sound valid_eg5 (by decide)

private theorem valid_s1 : GridValid9 4 1 g1 := stepGrid9_sound (valid_g0 (by decide)) (by decide)
private theorem valid_s2 : GridValid9 4 2 g2 := stepGrid9_sound valid_s1 (by decide)
private theorem valid_sg3 : GridValid9 4 3 eg3 := stepGrid9_sound valid_s2 (by decide)
private theorem valid_sg4 : GridValid9 4 4 sg4 := stepGrid9_sound valid_sg3 (by decide)
private theorem valid_sg5 : GridValid9 4 5 sg5 := stepGrid9_sound valid_sg4 (by decide)
private theorem valid_sg6 : GridValid9 4 6 sg6 := stepGrid9_sound valid_sg5 (by decide)
private theorem valid_sg7 : GridValid9 4 7 sg7 := stepGrid9_sound valid_sg6 (by decide)

/-- At depth `6` (`h = 256`, rate `1/4`), `flat 6 4` at size `65` has at least
`4,833,163,105,090,110,452,283,549,927,772,992` subsets. -/
theorem count_quarter_base256 :
    4833163105090110452283549927772992 ≤ (flatSet 6 4 65).card :=
  valid_qg6 4 (by decide) 5 (by decide)

/-- At depth `6` (`h = 256`, rate `1/8`), `flat 6 2` at size `33` has at least
`138,580,058,539,748,828,672` subsets. -/
theorem count_eighth_base256 :
    138580058539748828672 ≤ (flatSet 6 2 33).card :=
  valid_eg6 2 (by decide) 5 (by decide)

/-- At depth `7` (`h = 512`, rate `1/16`), `flat 7 2` at size `33` has at least
`8,547,066,543,055,213,940,224` subsets. -/
theorem count_sixteenth_base512 :
    8547066543055213940224 ≤ (flatSet 7 2 33).card :=
  valid_sg7 2 (by decide) 5 (by decide)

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
  · exfalso
    have hv := congrArg Fin.val heq
    rw [hf, ht] at hv
    exact (oriented_props h false).2.2.1 (by omega)
  · exfalso
    have hv := congrArg Fin.val heq
    rw [ht, hf] at hv
    exact (oriented_props h false).2.2.1 (by omega)
  · rfl

private theorem genExp_injective {M k j : ℕ} [NeZero M] (h : NodeOK M k j) :
    Function.Injective (genExp M k j) := by
  induction k generalizing j with
  | zero => exact genOriented_inj h
  | succ k ih =>
    intro p₁ p₂ heq
    have hp₁ := genExp_props h p₁
    have hp₂ := genExp_props h p₂
    have hx : (genExp M (k + 1) j p₁).val = (genExp M (k + 1) j p₂).val :=
      congrArg Fin.val heq
    have hdiff : k + 1 - pDepth p₁ = k + 1 - pDepth p₂ :=
      eq_of_two_adic hp₁.2.2.1 (hx ▸ hp₂.2.2.1)
    have hdep : pDepth p₁ = pDepth p₂ := by
      have := hp₁.2.1
      have := hp₂.2.1
      omega
    rcases p₁ with b₁ | (q₁ | q₁) <;> rcases p₂ with b₂ | (q₂ | q₂)
    · exact congrArg Sum.inl (genOriented_inj h heq)
    · simp only [pDepth] at hdep; omega
    · simp only [pDepth] at hdep; omega
    · simp only [pDepth] at hdep; omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (ih (nodeOK_left h).1 heq)
    · exfalso
      obtain ⟨hL, h4L, _⟩ := nodeOK_left h
      obtain ⟨hR, h4R, _⟩ := nodeOK_right h
      have hiL := (genExp_props hL q₁).2.2.2
      have hiR := (genExp_props hR q₂).2.2.2
      simp only [pDepth] at hdep
      have hdep' : pDepth q₁ = pDepth q₂ := Nat.succ.inj hdep
      change (genExp M k (j / 2) q₁).val = (genExp M k ((M - j) / 2) q₂).val at hx
      rw [hx, hdep', hiR] at hiL
      omega
    · simp only [pDepth] at hdep; omega
    · exfalso
      obtain ⟨hL, h4L, _⟩ := nodeOK_left h
      obtain ⟨hR, h4R, _⟩ := nodeOK_right h
      have hiL := (genExp_props hL q₂).2.2.2
      have hiR := (genExp_props hR q₁).2.2.2
      simp only [pDepth] at hdep
      have hdep' : pDepth q₁ = pDepth q₂ := Nat.succ.inj hdep
      change (genExp M k ((M - j) / 2) q₁).val = (genExp M k (j / 2) q₂).val at hx
      rw [← hx, ← hdep', hiR] at hiL
      omega
    · exact congrArg (Sum.inr ∘ Sum.inr) (ih (nodeOK_right h).1 heq)

private instance (d : ℕ) : NeZero (4 * 2 ^ d) := ⟨by positivity⟩

private theorem root_nodeOK (d : ℕ) : NodeOK (4 * 2 ^ d) d (2 ^ d) := by
  have h2d : 0 < 2 ^ d := by positivity
  refine ⟨h2d, by omega, ⟨1, by ring⟩, dvd_refl _, ?_⟩
  intro hd
  have hle := Nat.le_of_dvd h2d hd
  rw [pow_succ'] at hle
  omega

/-- Embedding of the `4 * 2^d - 2` tree positions into `Fin (4 * 2^d)`. -/
def genOrdinary (d : ℕ) : Position d ↪ Fin (4 * 2 ^ d) :=
  ⟨genExp (4 * 2 ^ d) d (2 ^ d), genExp_injective (root_nodeOK d)⟩

private theorem genOrdinary_nonanchor (d : ℕ) (p : Position d) :
    genOrdinary d p ≠ ⟨0, by positivity⟩ ∧ (genOrdinary d p).val ≠ 2 * 2 ^ d := by
  obtain ⟨⟨hx0, _, hx2⟩, _⟩ := genExp_props (root_nodeOK d) p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv : (genOrdinary d p).val = 0 := congrArg Fin.val h
    simp only [genOrdinary, Function.Embedding.coeFn_mk] at hv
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

/-! ## 4. General all-rate smooth-domain dyadic lift -/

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

private theorem error_sub_eq_gen {M b m : ℕ} (hb : b + 3 ≤ M) (hm : 1 ≤ m) :
    M * m - ((b + 1) * m + (m - 1) + m) = (M - b - 3) * m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + (b + 3) := ⟨M - (b + 3), by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : k + (b + 3) - b - 3 = k := by omega
  have h2 : m' + 1 - 1 = m' := by omega
  rw [h1, h2]
  exact (Nat.eq_sub_of_add_eq (by
    ring : (k * (m' + 1) + 1) + ((b + 1) * (m' + 1) + m' + (m' + 1)) =
      (k + (b + 3)) * (m' + 1))).symm

private theorem cyclic_dyadic_flat_exceeds [Finite F] {d b v m B width : ℕ}
    (hd : d ≠ 0) (hb_pos : 0 < b) (hb_le : b + 3 ≤ 4 * 2 ^ d) (hm : 0 < m) (hw : 0 < width)
    (g : Fˣ) (hu : orderOf g = m * (4 * 2 ^ d))
    (hB : (4 * 2 ^ d) * B < (flatSet d v (b + 1)).card) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) (b * m) :
        Set (Fin (4 * 2 ^ d) × Fin m → F)))
      ((((4 * 2 ^ d - b - 3) * m + 1 : ℕ) : ℝ) / (m * (4 * 2 ^ d) : ℕ)) := by
  classical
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
  let S₀ := flatSet d v (b + 1)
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
  let c : F := (-1 : F) ^ (b + 1) * z ^ (genExpSum d m₀)
  have hshape (S : Finset (Fin (4 * 2 ^ d))) (hS : S ∈ family) :
      S.card = b + 1 ∧ posAnchor ∉ S ∧ negAnchor ∉ S := by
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
    ({vStar} : Finset F) (∅ : Finset F) family c b m hb_pos hshape hconst hanchor
    (by simp only [card_singleton, one_mul, Fintype.card_fin, le_refl])
    (by simp only [card_empty, zero_mul, Nat.zero_le])
    (by
      simp only [card_singleton, card_empty, one_mul, zero_mul, add_zero, Fintype.card_fin]
      omega)
  have hfam_card : family.card = G.card := card_image_of_injective _ (genSubset_injective d)
  have hpop : (B : ℕ∞) < family.card := by exact_mod_cast hfam_card.symm ▸ hv_card
  have hrad_eq :
      (((Fintype.card (Fin (4 * 2 ^ d) × Fin m) -
        ((b + 1) * Fintype.card (Fin m) + (Fintype.card (Fin m) - 1) + m) : ℕ) : ℝ) /
        Fintype.card (Fin (4 * 2 ^ d) × Fin m)) =
      ((((4 * 2 ^ d - b - 3) * m + 1 : ℕ) : ℝ) / (m * (4 * 2 ^ d) : ℕ)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [error_sub_eq_gen hb_le hm, Nat.mul_comm (4 * 2 ^ d) m]
  rw [hrad_eq, Fintype.card_fin] at hlow
  let rep (x : F) : Fin width → F := fun _ => x
  have hrep : Function.Injective rep := fun x y he => congrFun he ⟨0, hw⟩
  exact lt_of_lt_of_le (hpop.trans_le hlow) (Lambda_le_of_injective_comp (e := rep) hrep
    (C := (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) (b * m) :
      Set (Fin (4 * 2 ^ d) × Fin m → F)))
    (D := interleavedCodeSet (κ := Fin width)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) (b * m) :
        Set (Fin (4 * 2 ^ d) × Fin m → F)))
    (fun _ h _ => h) _)

/-- Any dyadic depth `d ≥ 1` and base degree `0 < b` (`b + 3 ≤ 4 * 2^d`) whose uniform
mode `flat d v` at size `b + 1` exceeds `(4 * 2^d) * B` forces list failure at
`(4 * 2^d - b - 3) * m + 1` errors on every smooth domain of length `m * (4 * 2^d)` and
every positive interleaving width. -/
theorem smooth_dyadic_flat_exceeds [Finite F] [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] {d b v m B width : ℕ}
    (hd : d ≠ 0) (hb_pos : 0 < b) (hb_le : b + 3 ≤ 4 * 2 ^ d) (hm : 0 < m) (hw : 0 < width)
    (hn : Fintype.card I = m * (4 * 2 ^ d))
    (hB : (4 * 2 ^ d) * B < (flatSet d v (b + 1)).card) :
    (B : ℕ∞) < Lambda (ListInterpolationBoundary.words D (b * m) width)
      ((((4 * 2 ^ d - b - 3) * m + 1 : ℕ) : ℝ) / Fintype.card I) := by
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
  exact (cyclic_dyadic_flat_exceeds hd hb_pos hb_le hm hw g.val hu hB).trans_le
    (SmoothSignedListProfile.list_le_of_scale e (ReedSolomon.Smooth.a D) scale
      (b * m) width _)

end FieldNorms

/-! ## 5. Low-rate base-length cutoffs, quadratic extensions, and prize primes -/

/-- Map the three low-rate rows (`1/4, 1/8, 1/16`) to `Fin 4` prize indices (`1, 2, 3`). -/
def prizeIdx (k : Fin 3) : Fin 4 := k.succ

/-- Reciprocal tree depths (`6, 6, 7`, giving base lengths `256, 256, 512`). -/
def lowTreeDepth : Fin 3 → ℕ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 6
  | ⟨_ + 2, _⟩ => 7

/-- Uniform leaf signature targets (`flat 6 4`, `flat 6 2`, `flat 7 2`). -/
def lowLeafTarget : Fin 3 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 2
  | ⟨_ + 2, _⟩ => 2

/-- Base Reed–Solomon message dimensions (`64, 32, 32`). -/
def lowBaseDeg : Fin 3 → ℕ
  | ⟨0, _⟩ => 64
  | ⟨1, _⟩ => 32
  | ⟨_ + 2, _⟩ => 32

/-- Certified 9-point DP window lower bounds on `flatSet` at rates `1/4, 1/8, 1/16`. -/
def reciprocalWindowCount : Fin 3 → ℕ
  | ⟨0, _⟩ => 4833163105090110452283549927772992
  | ⟨1, _⟩ => 138580058539748828672
  | ⟨_ + 2, _⟩ => 8547066543055213940224

/-- Improved finite-length error coefficients `189, 221, 477` (`189*m+1`, `221*m+1`, `477*m+1`). -/
def reciprocalErrorCoeff : Fin 3 → ℕ
  | ⟨0, _⟩ => 189
  | ⟨1, _⟩ => 221
  | ⟨_ + 2, _⟩ => 477

/-- Uniform relative failure radii `95/128, 111/128, 239/256` across `n ≥ failureLength`. -/
noncomputable def reciprocalUniformRadius : Fin 3 → ℝ≥0
  | ⟨0, _⟩ => 95 / 128
  | ⟨1, _⟩ => 111 / 128
  | ⟨_ + 2, _⟩ => 239 / 256

/-- Improved uniform failure radii `379/512, 443/512, 955/1024` across `n > failureLength`. -/
noncomputable def reciprocalLongerRadius : Fin 3 → ℝ≥0
  | ⟨0, _⟩ => 379 / 512
  | ⟨1, _⟩ => 443 / 512
  | ⟨_ + 2, _⟩ => 955 / 1024

/-- Ambient field-size cutoffs certified by the 9-point reciprocal-tree DP window
(`~6.42 × 10^69`, `~1.84 × 10^56`, `~5.68 × 10^57`). -/
def reciprocalFieldLimit : Fin 3 → ℕ
  | ⟨0, _⟩ => 6424375707480528248335684864073715990288701740698941814155443892649983
  | ⟨1, _⟩ => 184204493468546650955068706480349931717865088840548483071
  | ⟨_ + 2, _⟩ => 5680500065432795698234552625608348455184734439050693312511

/-- Base-subfield cutoffs for any quadratic extension `[F : K] = 2` (requiring no
divisibility condition on `|K| - 1`). -/
def reciprocalQuadSubfieldLimit : Fin 3 → ℕ
  | ⟨0, _⟩ => 80152203385063147297785797959897832
  | ⟨1, _⟩ => 13572195602353609277099175827
  | ⟨_ + 2, _⟩ => 75369092242329651785581365973

/-- Unified DP lower bound across the three low rates. -/
theorem windowCount_le_flatSet (k : Fin 3) :
    reciprocalWindowCount k ≤
      (flatSet (lowTreeDepth k) (lowLeafTarget k) (lowBaseDeg k + 1)).card := by
  fin_cases k
  · exact count_quarter_base256
  · exact count_eighth_base256
  · exact count_sixteenth_base512

/-- Exact equivalence between the 128-bit window budget inequality and
`q ≤ reciprocalFieldLimit k`. -/
theorem reciprocal_field_cutoff_iff (k : Fin 3) (q : ℕ) :
    failureLength (prizeIdx k) * (q / 2 ^ 128) < reciprocalWindowCount k ↔
      q ≤ reciprocalFieldLimit k := by
  have mono {v w : ℕ} (hle : v ≤ w) :
      failureLength (prizeIdx k) * (v / 2 ^ 128) ≤ failureLength (prizeIdx k) * (w / 2 ^ 128) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right hle)
  have below : failureLength (prizeIdx k) * (reciprocalFieldLimit k / 2 ^ 128) <
      reciprocalWindowCount k := by
    fin_cases k <;> decide
  have above : reciprocalWindowCount k ≤
      failureLength (prizeIdx k) * ((reciprocalFieldLimit k + 1) / 2 ^ 128) := by
    fin_cases k <;> decide
  exact ⟨fun bound => by by_contra! big; exact bound.not_ge (above.trans (mono big)),
    fun small => (mono small).trans_lt below⟩

/-- Every low-rate reciprocal field cutoff exceeds `SmoothBaseSubfieldObstruction.fieldLimit`
by more than `10^13×` (`4.37 × 10^20×`, `9.09 × 10^16×`, `1.84 × 10^13×`). -/
theorem reciprocalFieldLimit_gt_fieldLimit (k : Fin 3) :
    SmoothBaseSubfieldObstruction.fieldLimit (prizeIdx k) * 10 ^ 13 <
      reciprocalFieldLimit k := by
  fin_cases k <;> decide

section PrizeConsequences

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

/-- On every smooth domain of length `n = m * failureLength (prizeIdx k)` over a field of
size `|F| ≤ reciprocalFieldLimit k`, every positive interleaving width fails the 128-bit
list budget at `reciprocalErrorCoeff k * m + 1` errors (`189*m+1`, `221*m+1`, `477*m+1`). -/
theorem reciprocal_finite_failure (D : I ↪ F) [ReedSolomon.Smooth D] (k : Fin 3)
    (width : ℕ) [NeZero width] (hlen : failureLength (prizeIdx k) ≤ Fintype.card I)
    (field : Fintype.card F ≤ reciprocalFieldLimit k) :
    ∃ m : ℕ, 0 < m ∧ Fintype.card I = m * failureLength (prizeIdx k) ∧
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
        (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) (prizeIdx k)) width)
          (gridPt (ι := I) (reciprocalErrorCoeff k * m + 1) : ℝ) : ℝ≥0∞) := by
  have hpos_h : 0 < failureLength (prizeIdx k) := by fin_cases k <;> decide
  let _ : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos_h hlen)
  have hp : ∃ b : ℕ, failureLength (prizeIdx k) = 2 ^ b := by
    fin_cases k
    exacts [⟨8, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]
  have hdvd : prizeDenominator (prizeIdx k) ∣ failureLength (prizeIdx k) := by
    fin_cases k <;> decide
  obtain ⟨m, hm, hn, hdim⟩ := dimensions D (prizeIdx k) hp hlen hdvd
  refine ⟨m, hm, hn, ?_⟩
  have hh : 4 * 2 ^ lowTreeDepth k = failureLength (prizeIdx k) := by fin_cases k <;> decide
  have hbudget : (4 * 2 ^ lowTreeDepth k) * RankReview.budget F (prizeThreshold : ℝ≥0) <
      (flatSet (lowTreeDepth k) (lowLeafTarget k) (lowBaseDeg k + 1)).card := by
    rw [RankExecutable.prizeBudget, hh]
    exact ((reciprocal_field_cutoff_iff k (Fintype.card F)).mpr field).trans_le
      (windowCount_le_flatSet k)
  have hd : lowTreeDepth k ≠ 0 := by fin_cases k <;> decide
  have hb_pos : 0 < lowBaseDeg k := by fin_cases k <;> decide
  have hb_le : lowBaseDeg k + 3 ≤ 4 * 2 ^ lowTreeDepth k := by fin_cases k <;> decide
  have hn' : Fintype.card I = m * (4 * 2 ^ lowTreeDepth k) := by rw [hh]; exact hn
  have bad := smooth_dyadic_flat_exceeds D (d := lowTreeDepth k) (b := lowBaseDeg k)
    (v := lowLeafTarget k) hd hb_pos hb_le hm (NeZero.pos width) hn' hbudget
  have herr : 4 * 2 ^ lowTreeDepth k - lowBaseDeg k - 3 = reciprocalErrorCoeff k := by
    fin_cases k <;> decide
  have hdeg : failureLength (prizeIdx k) / prizeDenominator (prizeIdx k) = lowBaseDeg k := by
    fin_cases k <;> decide
  have hgrid : (((reciprocalErrorCoeff k * m + 1 : ℕ) : ℝ) / Fintype.card I) =
      (gridPt (ι := I) (reciprocalErrorCoeff k * m + 1) : ℝ) := by
    simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast]
  rw [hdim, hdeg, ← hgrid]
  rw [herr] at bad
  apply lt_of_not_ge
  intro safe
  exact bad.not_ge ((ListSupportRank.lambda_le_floor_iff (K := F) _ _ _).mp safe)

/-- Uniform relative failure radii `95/128`, `111/128`, `239/256` across all smooth lengths
`n ≥ failureLength` for `|F| ≤ reciprocalFieldLimit k`. -/
theorem reciprocal_uniform_failure (D : I ↪ F) [ReedSolomon.Smooth D] (k : Fin 3)
    (width : ℕ) [NeZero width] (hlen : failureLength (prizeIdx k) ≤ Fintype.card I)
    (field : Fintype.card F ≤ reciprocalFieldLimit k)
    {δ : ℝ≥0} (hδ : reciprocalUniformRadius k ≤ δ) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) (prizeIdx k)) width)
        (δ : ℝ) : ℝ≥0∞) := by
  obtain ⟨m, hm, len, fail⟩ := reciprocal_finite_failure D k width hlen field
  have hrad : (gridPt (ι := I) (reciprocalErrorCoeff k * m + 1) : ℝ) ≤ (δ : ℝ) := by
    apply le_trans _ (show ((reciprocalUniformRadius k : ℝ≥0) : ℝ) ≤ (δ : ℝ) by exact_mod_cast hδ)
    rcases k with ⟨_ | _ | _ | _, hk⟩
    · have hlen0 : Fintype.card I = m * 256 := len
      dsimp only [reciprocalErrorCoeff, reciprocalUniformRadius]
      simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hlen0]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (189 * m + 1) * 128 ≤ 95 * (m * 256) by omega)
    · have hlen1 : Fintype.card I = m * 256 := len
      dsimp only [reciprocalErrorCoeff, reciprocalUniformRadius]
      simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hlen1]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (221 * m + 1) * 128 ≤ 111 * (m * 256) by omega)
    · have hlen2 : Fintype.card I = m * 512 := len
      dsimp only [reciprocalErrorCoeff, reciprocalUniformRadius]
      simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hlen2]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (477 * m + 1) * 256 ≤ 239 * (m * 512) by omega)
    · omega
  exact fail.trans_le (by exact_mod_cast Lambda_mono hrad)

/-- On smooth domains strictly longer than `failureLength`, the uniform failure radii
tighten further from `381/512, 445/512, 957/1024` to `379/512, 443/512, 955/1024`. -/
theorem reciprocal_longer_failure (D : I ↪ F) [ReedSolomon.Smooth D] (k : Fin 3)
    (width : ℕ) [NeZero width] (hlen : failureLength (prizeIdx k) < Fintype.card I)
    (field : Fintype.card F ≤ reciprocalFieldLimit k) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) (prizeIdx k)) width)
        ((reciprocalLongerRadius k : ℝ≥0) : ℝ) : ℝ≥0∞) := by
  obtain ⟨m, hm, len, fail⟩ := reciprocal_finite_failure D k width hlen.le field
  have hrad : (gridPt (ι := I) (reciprocalErrorCoeff k * m + 1) : ℝ) ≤
      ((reciprocalLongerRadius k : ℝ≥0) : ℝ) := by
    rcases k with ⟨_ | _ | _ | _, hk⟩
    · have hlt0 : 256 < Fintype.card I := hlen
      have hlen0 : Fintype.card I = m * 256 := len
      have hmore : 2 ≤ m := by omega
      dsimp only [reciprocalErrorCoeff, reciprocalLongerRadius]
      simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hlen0]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (189 * m + 1) * 512 ≤ 379 * (m * 256) by omega)
    · have hlt1 : 256 < Fintype.card I := hlen
      have hlen1 : Fintype.card I = m * 256 := len
      have hmore : 2 ≤ m := by omega
      dsimp only [reciprocalErrorCoeff, reciprocalLongerRadius]
      simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hlen1]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (221 * m + 1) * 512 ≤ 443 * (m * 256) by omega)
    · have hlt2 : 512 < Fintype.card I := hlen
      have hlen2 : Fintype.card I = m * 512 := len
      have hmore : 2 ≤ m := by omega
      dsimp only [reciprocalErrorCoeff, reciprocalLongerRadius]
      simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, hlen2]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show (477 * m + 1) * 1024 ≤ 955 * (m * 512) by omega)
    · omega
  exact fail.trans_le (by exact_mod_cast Lambda_mono hrad)

/-- Sharpened base-length predecessor obstruction: every smooth domain of base length
`failureLength (prizeIdx k)` over `|F| ≤ reciprocalFieldLimit k` already fails at
`errorCoefficient (prizeIdx k)` (`190, 222, 478` errors). -/
theorem reciprocal_base_predecessor_fails (D : I ↪ F) [ReedSolomon.Smooth D]
    (k : Fin 3) (width : ℕ) [NeZero width]
    (hlen : Fintype.card I = failureLength (prizeIdx k))
    (field : Fintype.card F ≤ reciprocalFieldLimit k) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) (prizeIdx k)) width)
        (gridPt (ι := I) (SmoothReservedListBoundary.errorCoefficient (prizeIdx k)) : ℝ) :
          ℝ≥0∞) := by
  obtain ⟨m, hm, len, fail⟩ := reciprocal_finite_failure D k width hlen.ge field
  have hpos : 0 < failureLength (prizeIdx k) := by fin_cases k <;> decide
  have hm1 : m = 1 := by
    have h1 : m * failureLength (prizeIdx k) = 1 * failureLength (prizeIdx k) := by
      rw [one_mul, ← len, hlen]
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  have hcoeff : reciprocalErrorCoeff k * 1 + 1 =
      SmoothReservedListBoundary.errorCoefficient (prizeIdx k) := by
    fin_cases k <;> decide
  subst hm1
  rw [hcoeff] at fail
  exact fail

/-- Any quadratic extension `F / K` (`[F : K] = 2`) with `|K| ≤ reciprocalQuadSubfieldLimit k`
already fails at the base predecessor, with no root-of-unity divisibility hypothesis on `K`. -/
theorem quadratic_extension_predecessor_fails {K : Type} [Field K] [Fintype K] [Algebra K F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (k : Fin 3) (width : ℕ) [NeZero width]
    (hlen : Fintype.card I = failureLength (prizeIdx k))
    (hfin : Module.finrank K F = 2)
    (hsmall : Fintype.card K ≤ reciprocalQuadSubfieldLimit k) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F <
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) (prizeIdx k)) width)
        (gridPt (ι := I) (SmoothReservedListBoundary.errorCoefficient (prizeIdx k)) : ℝ) :
          ℝ≥0∞) := by
  have hcardF : Fintype.card F = Fintype.card K ^ 2 := by
    rw [← hfin]; exact Module.card_eq_pow_finrank
  have hsq : reciprocalQuadSubfieldLimit k ^ 2 ≤ reciprocalFieldLimit k := by
    fin_cases k <;> decide
  have hpow : Fintype.card K ^ 2 ≤ reciprocalFieldLimit k :=
    (Nat.pow_le_pow_left hsmall 2).trans hsq
  exact reciprocal_base_predecessor_fails D k width hlen (hcardF.le.trans hpow)

/-- Strengthened necessary conditions for attaining `failureRadius (prizeIdx k)` on a smooth
domain of length `≥ failureLength` with `|F| < 2^256`: the length must equal the base length,
`|F|` must exceed `reciprocalFieldLimit k`, every root-of-unity subfield must exceed
`subfieldLimit`, and every quadratic subfield must exceed `reciprocalQuadSubfieldLimit k`. -/
theorem attainment_requires_reciprocal (D : I ↪ F) [ReedSolomon.Smooth D] (k : Fin 3)
    (width : ℕ) [NeZero width] (hlen : failureLength (prizeIdx k) ≤ Fintype.card I)
    (field : Fintype.card F < 2 ^ 256)
    (accept : ∀ δ : ℝ≥0, δ < failureRadius (prizeIdx k) →
      (Lambda (ListInterpolationBoundary.words D (prizeDimension (ι := I) (prizeIdx k)) width)
        (δ : ℝ) : ℝ≥0∞) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) * Fintype.card F) :
    Fintype.card I = failureLength (prizeIdx k) ∧
      reciprocalFieldLimit k < Fintype.card F ∧
      (∀ (K : Type) [Field K] [Fintype K], (K →+* F) →
        failureLength (prizeIdx k) ∣ Fintype.card K - 1 →
        SmoothBaseSubfieldObstruction.subfieldLimit (prizeIdx k) < Fintype.card K) ∧
      (∀ (K : Type) [Field K] [Fintype K] [Algebra K F],
        Module.finrank K F = 2 → reciprocalQuadSubfieldLimit k < Fintype.card K) := by
  have hpos_h : 0 < failureLength (prizeIdx k) := by fin_cases k <;> decide
  let _ : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos_h hlen)
  obtain ⟨len, _, hsub⟩ :=
    SmoothBaseSubfieldObstruction.attainment_requires D (prizeIdx k) width hlen field accept
  have smaller :
      gridPt (ι := I) (SmoothReservedListBoundary.errorCoefficient (prizeIdx k)) <
        failureRadius (prizeIdx k) := by
    rw [gridPt, len]
    generalize prizeIdx k = i
    fin_cases i <;>
      norm_num [SmoothReservedListBoundary.errorCoefficient, failureLength, failureRadius]
  have safe := accept _ smaller
  refine ⟨len, lt_of_not_ge (fun small =>
      (reciprocal_base_predecessor_fails D k width len small).not_ge safe), hsub, ?_⟩
  intro K _ _ _ hfin
  exact lt_of_not_ge fun small =>
    (quadratic_extension_predecessor_fails D k width len hfin small).not_ge safe

/-- Operational support-rank list answer upper bound `reciprocalErrorCoeff k * m + 1`
(`189*m+1`, `221*m+1`, `477*m+1`) across all smooth dyadic lengths when
`|F| ≤ reciprocalFieldLimit k`. -/
theorem reciprocal_first_failure_le (D : I ↪ F) [ReedSolomon.Smooth D] (k : Fin 3)
    (width : ℕ) [NeZero width] (hlen : failureLength (prizeIdx k) ≤ Fintype.card I)
    (field : Fintype.card F ≤ reciprocalFieldLimit k) :
    ∃ (m : ℕ) (e : Fin (Fintype.card I + 1)), 0 < m ∧
      Fintype.card I = m * failureLength (prizeIdx k) ∧
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) (prizeIdx k)) width = some e ∧
      e.val ≤ reciprocalErrorCoeff k * m + 1 := by
  obtain ⟨m, hm, len, fail⟩ := reciprocal_finite_failure D k width hlen field
  have hpos_h : 0 < failureLength (prizeIdx k) := by fin_cases k <;> decide
  have hpos_I : 0 < Fintype.card I := lt_of_lt_of_le hpos_h hlen
  let _ : Nonempty I := Fintype.card_pos_iff.mp hpos_I
  have room : reciprocalErrorCoeff k * m + 1 ≤ Fintype.card I := by
    rw [len]
    have hstep : reciprocalErrorCoeff k + 1 ≤ failureLength (prizeIdx k) := by
      fin_cases k <;> decide
    have hmul := Nat.mul_le_mul_right m hstep
    rw [Nat.add_mul, one_mul, Nat.mul_comm (failureLength (prizeIdx k))] at hmul
    omega
  have cert := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0)
    (prizeDimension (ι := I) (prizeIdx k)) width (Nat.div_le_self _ _)
    (gridPt (ι := I) (reciprocalErrorCoeff k * m + 1)) (gridPt_le_one room)
  cases ans : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := I) (prizeIdx k)) width with
  | none => rw [ans] at cert; exact (fail.not_ge (cert.mpr trivial)).elim
  | some e =>
    refine ⟨m, e, hm, len, rfl, ?_⟩
    rw [ans] at cert
    have cutoff := le_of_not_gt fun h => fail.not_ge (cert.mpr h)
    change (e.val : ℝ≥0) / Fintype.card I ≤
      ((reciprocalErrorCoeff k * m + 1 : ℕ) : ℝ≥0) / Fintype.card I at cutoff
    exact_mod_cast (div_le_div_iff_of_pos_right (show (0 : ℝ≥0) < Fintype.card I by
      exact_mod_cast hpos_I)).mp cutoff

end PrizeConsequences

namespace First

open ArkLib.ProximityGap.PrizeShapePrimeP30

local instance : Fact P.Prime := ⟨prime_P⟩

/-- The first designated prime `P = 2^30 * (2^128 + 192) + 1` satisfies
`P ≤ reciprocalFieldLimit k` at all three low rates (`1/4, 1/8, 1/16`), so every smooth
domain of length `m * failureLength (prizeIdx k)` over `ZMod P` fails at or before
`reciprocalErrorCoeff k * m + 1` errors (refuting base-length attainment of `191/256`,
`223/256`, and `479/512` over `ZMod P`). -/
theorem dyadic_failures {I : Type} [Fintype I] (D : I ↪ ZMod P) [ReedSolomon.Smooth D]
    (k : Fin 3) (width : ℕ) [NeZero width]
    (hlen : failureLength (prizeIdx k) ≤ Fintype.card I) :
    ∃ (m : ℕ) (e : Fin (Fintype.card I + 1)), 0 < m ∧
      Fintype.card I = m * failureLength (prizeIdx k) ∧
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) (prizeIdx k)) width = some e ∧
      e.val ≤ reciprocalErrorCoeff k * m + 1 := by
  refine reciprocal_first_failure_le D k width hlen ?_
  rw [ZMod.card P]
  fin_cases k <;> decide

end First

namespace Second

open ArkLib.ProximityGap.PrizeShapePrimeP30Second

local instance : Fact P.Prime := ⟨prime_P⟩

/-- The second designated prime `P = 2^30 * (2 * 2^128 + 13) + 1` likewise satisfies
`P ≤ reciprocalFieldLimit k` at all three low rates (`1/4, 1/8, 1/16`), yielding
`reciprocalErrorCoeff k * m + 1` across every smooth dyadic domain over `ZMod P`. -/
theorem dyadic_failures {I : Type} [Fintype I] (D : I ↪ ZMod P) [ReedSolomon.Smooth D]
    (k : Fin 3) (width : ℕ) [NeZero width]
    (hlen : failureLength (prizeIdx k) ≤ Fintype.card I) :
    ∃ (m : ℕ) (e : Fin (Fintype.card I + 1)), 0 < m ∧
      Fintype.card I = m * failureLength (prizeIdx k) ∧
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) (prizeIdx k)) width = some e ∧
      e.val ≤ reciprocalErrorCoeff k * m + 1 := by
  refine reciprocal_first_failure_le D k width hlen ?_
  rw [ZMod.card P]
  fin_cases k <;> decide

end Second

#print axioms count_quarter_base256
#print axioms count_eighth_base256
#print axioms count_sixteenth_base512
#print axioms smooth_dyadic_flat_exceeds
#print axioms reciprocal_field_cutoff_iff
#print axioms reciprocalFieldLimit_gt_fieldLimit
#print axioms reciprocal_finite_failure
#print axioms reciprocal_uniform_failure
#print axioms reciprocal_longer_failure
#print axioms reciprocal_base_predecessor_fails
#print axioms quadratic_extension_predecessor_fails
#print axioms attainment_requires_reciprocal
#print axioms reciprocal_first_failure_le
#print axioms First.dyadic_failures
#print axioms Second.dyadic_failures

end ProximityGap.CarbonListConstBaseObstructions
