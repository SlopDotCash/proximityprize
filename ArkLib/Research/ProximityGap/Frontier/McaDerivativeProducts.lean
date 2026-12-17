/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaMixedGraph
import Mathlib.Tactic.Ring

/-!
# Two derivative products in the half-rate calculation

Checks the arithmetic of mca-derivative-products.md, given the ranks,
division losses and mixed coefficients. The geometric inputs and the
terminal section existence are separate written arguments.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ProximityGap.McaDerivativeProducts

open McaReservedDegree (Triple k n bls hess grad plus dot fits multiplicity roundUp)
open McaMixedGraph (scale top frozen graph locator border coeff)

/-- The quadratic contribution of the two product coordinates agrees
with the formula obtained by integrating the projected slices. -/
theorem projection_identity (E U R : ℚ) :
    E^2 + (E-R)*(E+(E+U)/2)/2 + (E-R)*(E-U-R)/6 =
      E^2/3 + (3*E-R)^2/6 + (3*E-R)*(E+U)/12 - E*(E+U)/6 := by
  ring

/-- A denominator derivative or a transition to the next auxiliary
product increases the extra weight by at most one per step. -/
theorem terminal_weight {i r x y : ℕ} (hi : i < k)
    (h : 3*r+x+2*y ≤ i+3) : 3*r+x+2*y ≤ k+4 := by omega

def A : ℕ := 729192939
def H : ℕ := 4201
def P : Triple := (H,146,62)
def heights : List ℕ :=
  [6840,6495,6177,5928,5710,5506,5343,5197,5061,4949,4850,4757,4680,4610,4547,4494,
   4447,4404,4369,4337,4310,4287,4267,4251,4238,4227,4219,4213,4208,4205,4203]

def loss (i : ℕ) :=
  let w := 32+i
  let d := (w+2)/3
  let h := heights[i]! - d
  let v := 146-d
  let W := 62-w
  ((List.range (W+1)).map fun x =>
    multiplicity W 16 x * (v-x+1) * (2*h+2-v-x) / 2).sum

def net (m N J R loss : ℕ) :=
  m*A*N - ((k-1)*J + n*R + loss)

def primary (h debit : ℕ) :=
  net 108 ((h+1)*884193-76223796) ((h+1)*76223796-7634823882)
    ((h+1)*26680298-1528122590) ((A-(k-1))*debit)

theorem primary_positive :
    primary H 0 = 125083331926 ∧
    primary H 0 < 108*((H+1)*884193-76223796) ∧
    (List.range 31).all (fun i => decide (701703844386 ≤ primary heights[i]! (loss i))) =
      true := by decide

theorem intermediate :
    0 < net 150 23799671107 2852172746056 994954644106
      3475028409729903868 ∧
    0 < net 240 284834605789 54642794359116 18975882103971
      118479678687118303300 ∧
    0 < net 450 16021001571323 5784906904812750 1983743853705742
      19512397858191789043264 ∧
    0 < net 1500 8873205487820079 10684245963139453904 3652539270501106154
      46866598747236828995026372 ∧
    0 < net 2600 232356527037857891 486285429950010912226 165004789365896160692
      2229933174273484530779845552 ∧
    0 < net 2600 208906912613851767 435509739468254287828 149252989617755322519
      1974724008374986297710037512 ∧
    0 < net 2800 228045059674369999 511857179909942718938 175528019942777278712
      2318293966929730524360648568 ∧
    0 < net 7100 34232480638862051248 194859717881370982388934 66851255842135017474921
      825424672935431706065316863364 ∧
    0 < net 4000 2297476171991891329 7367496309966684543314 2528347819118032104028
      30833571475666526013880273296 ∧
    0 < net 9000 150579066596579379331 1086589897996924591459516 372676295140376333392934
      4666112015526266484043959629400 ∧
    0 < net 13000 2080876965447473408114 21692980691883056838224660 7436250224553697790782151
      94237114948401094183350969318068 := by decide

def den := 4320*A^2
def B1 := hess (H,146,31) (7300,203,87)
def P3 := plus frozen (hess (399,9,3) (14600000,17656,7332))
def pool := top B1 P3

def later : List Triple :=
  [scale 540 (grad (H,146,64)), frozen, B1, hess (H,62,19) (14000,325,139),
   plus frozen (hess (2300,44,14) (65000,611,261)),
   plus frozen (hess (2300,30,9) (300000,2037,870)),
   plus frozen (hess (2300,23,7) (800000,3531,1560)),
   plus frozen (hess (2300,20,7) (800000,3531,1492)),
   plus frozen (hess (2300,10,7) (650000,3802,1607)),
   plus frozen (hess (2300,19,3) (2700000,9643,4004)),
   plus frozen (hess (2300,9,3) (1800000,5432,2260)),
   plus frozen (hess (2300,9,3) (4600000,12223,5076)), P3,
   plus frozen (hess (2300,21,3) (1500000,2720,1300)),
   plus frozen (hess (2300,22,3) (1500000,2720,1300)),
   plus frozen (hess (700,10,7) (2100000,2720,980))]

theorem pool_bounds :
    let one : Triple := (146,H-146,0)
    let two : Triple := (2*64*146-64^2, 2*64*(H-146),
      2*H*146-146^2-2*H*64+64^2)
    fits (scale (4320*(2*k*n+A)*A) one) (scale (coeff A) frozen) = true ∧
    fits (scale (2160*border A) two) (scale (coeff A) frozen) = true ∧
    later.all (fun v => fits v pool) = true ∧
    pool.2.2*coeff A ≥ frozen.2.2*coeff A + 14*10^35*den := by decide

/-- With common denominator 2592 these are the first three coefficients
and the sum against the final caps (184,34,57). The row index is e-32. -/
def mixed : List (Triple × ℕ) :=
  [((30212405832,1029430173240,11415433450256),0),
   ((32345802288,1096478628768,11751834013440),0),
   ((34554519600,1165529835000,12087592267132),0),
   ((36838802208,1238486005008,12444932450528),0),
   ((39198894552,1314233629416,12809188855680),0),
   ((41635041072,1392166344240,13173134062792),0),
   ((44147486208,1473849601704,13553226233324),0),
   ((46736474400,1558309790880,13938068209632),0),
   ((49402250088,1645256083680,14324374572004),0),
   ((52145057712,1735758934272,14722201808336),0),
   ((54965141712,1829305938600,15125790072516),0),
   ((57862746528,1925490025152,15530986096576),0),
   ((60838116600,2025259167960,15945879469832),0),
   ((63891496368,2128019641776,16364624239752),0),
   ((67023130272,2233877939784,16787756049388),0),
   ((70233262752,2343281019120,17218459149920),0),
   ((73522138248,2455957994832,17653996102956),0),
   ((76890001200,2571780085200,18092981482552),0),
   ((80337096048,2691364183992,18539648858300),0),
   ((83863667232,2814193416384,18989667990528),0),
   ((87469959192,2940644981160,19445376602176),0),
   ((91156216368,3070695203712,19906143933536),0),
   ((109130489514,3313037338416,19450752791148),209930622872931),
   ((109130489514,3309988374000,19432008250668),209791845355203),
   ((109130489514,3307511090412,19416778311528),209679088622049),
   ((109130489514,3305414927376,19403891439948),209583679078611),
   ((109130489514,3303890445168,19394519169708),209514290319747),
   ((112655411388,3382417428984,19192654799226),253292227602138),
   ((116147575566,3457128094884,18988183780380),297578833799679),
   ((119606437728,3528166969224,18782101244502),342419765247792),
   ((123031453554,3595266956448,18573115303476),387830017428687)]

def price (i : ℕ) :=
  let e := 32+i
  let w := if e < 54 then e else max 58 e
  let (row, extra) := mixed[i]!
  let q := den*(k+4)^3
  let edge := hess (H,146,w) (heights[i]!,146,62)
  let active := plus (scale q row) (scale (2592*border A) edge)
  let common := scale (2592*coeff A) pool
  let unit := top active common
  let z := H*unit.1 + 146*unit.2.1 + e*active.2.2 + (62-e)*common.2.2 + q*extra
  40*H + roundUp z (2592*den)

def noLarge := 40*H + roundUp (coeff A * dot P pool) den
def budget : ℕ := 154093407946446601496394075237470082239
def reduced : ℕ := 146465588158569385049700647444652525415

theorem ceilings :
    noLarge ≤ reduced ∧
    (List.range 31).all (fun i => decide (price i ≤ budget)) = true ∧
    (List.range 28).all (fun i => decide (price i ≤ reduced)) = true ∧
    price 27 = reduced ∧ price 30 = budget := by decide

def six (d h v w : ℕ) :=
  let l := (2300,d,6)
  roundUp (dot l (hess l (h,v,w))*coeff A) den

def fees : List ℕ :=
  [locator + graph 3 13 60000000 6800 3000 720,
   graph 3 20 100000000 5440 2960 720,
   locator + graph 4 14 60000000 6800 3000 720,
   graph 4 20 140000000 8160 4200 1080,
   locator + graph 5 15 12000000 4080 1788 432,
   graph 5 20 24000000 5440 2520 720,
   locator + six 15 1500000 1496 616,
   six 20 2300000 2312 1020]

theorem fees_fit :
    fees.foldl max 0 = 9965998119053522738536406484626319130 ∧
    reduced + fees.foldl max 0 ≤ budget + 3*14*10^35 ∧
    2^128*budget < bls ∧ n+1-A = 344548886 := by decide

theorem tolerance {p labels : ℕ} (hp : bls ≤ p)
    (h : labels ≤ budget ∨ labels + 3*14*10^35 ≤ reduced + fees.foldl max 0) :
    2^128*labels < p := by
  have hb : labels ≤ budget := by
    rcases h with h | h
    · exact h
    · exact Nat.le_of_add_le_add_right (h.trans fees_fit.2.1)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (lt_of_lt_of_le fees_fit.2.2.1 hp)

#print axioms projection_identity
#print axioms terminal_weight
#print axioms primary_positive
#print axioms intermediate
#print axioms pool_bounds
#print axioms ceilings
#print axioms fees_fit
#print axioms tolerance

end ProximityGap.McaDerivativeProducts
