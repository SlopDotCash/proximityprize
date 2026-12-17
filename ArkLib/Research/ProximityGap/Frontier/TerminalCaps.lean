/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Terminal products at half and quarter rates

We use the supplied ranks, moments and quotient losses from terminal_caps.py.
The first derivative argument starts from the local degree and order bounds.
The geometric inputs and the resulting list size bound remain external.
-/

namespace ProximityGap.TerminalCaps

open TelescopingQuotient

/-- Given the summed first derivative bounds for every retained word, either
the contact allowance can be reduced uniformly, or the fixed product has
large degree. The latter conclusion costs no second derivative. -/
theorem first_derivative_alternative {I : Sort _} {A D delta u : Nat}
    (s h : I → Nat) (hd : 4 ≤ D) (ha : D ≤ A) (hu : u < A - D + 4)
    (order : ∀ i, s i + D ≤ delta + 4 + h i)
    (degree : ∀ i, 4 * h i + D ≤ delta + 4) :
    (∀ i, s i ≤ delta + (A - D + 4 - u)) ∨ D - 4 + 4 * (A - u) ≤ delta := by
  by_cases big : D - 4 + 4 * (A - u) ≤ delta
  · exact Or.inr big
  left
  intro i
  have hi := order i
  have hdg := degree i
  omega

#print axioms first_derivative_alternative

private def n : Nat := 2 ^ 30

/-- The current primary profile, including the two power-map parameters. -/
structure Profile where
  k : Nat
  A : Nat
  m : Nat
  W : Nat
  v : Nat
  ell : Nat
  b : Nat

def half : Profile := ⟨n / 2, 724060862, 2330, 1714, 3100, 39, 47⟩
def quarter : Profile := ⟨n / 4, 475550311, 2330, 2302, 4093, 44, 46⟩

/-- Verify the least strict interpolation cutoff and the contact margin. -/
def primary (p : Profile) (rank jets moment L contact floor : Nat) : Bool :=
  let D := p.k - 1
  let target := D * moment + n * rank
  let d := p.v / p.ell
  let w := p.W / p.ell
  let J := 10 * p.v + p.b * p.W
  decide (6 ≤ p.k ∧ p.k < p.A ∧ p.A < n ∧ p.A - D < n / 4 ∧
    n - p.A + 1 = floor ∧ 4 ≤ p.ell ∧ p.ell ≤ p.m ∧
    p.ell ^ 3 ≤ 54 * (p.ell - 3) ^ 2 ∧ 10 ≤ p.b ∧ 2 ≤ 2 * p.v / p.ell ∧
    10 + 4 * p.b ≤ 10 * d + p.b * w ∧ p.ell * J < bls ∧ p.v + 2 * p.W + 1 < bls ∧
    p.m < bls ∧ n < bls ∧ p.k * (d + 1) < bls ∧ d ≤ 150 ∧
    150 * p.A + 300 * p.k * n < n ^ 2 * p.A ∧ n * (p.A - D) + 9 ≤ n ^ 2 ∧
    1 < jets ∧ moment ≤ p.v * jets ∧ D * p.v < L ∧
    (L - 1) * (jets - 1) ≤ target ∧ target < L * (jets - 1) ∧
    L + (p.ell - 1) * (p.A - D) + contact = p.m * p.A)

theorem primary_checks :
    primary half 22329036131972218 36220386918001 68665078229162129
      1679714333948 234256374 349680963 = true ∧
    primary quarter 61091653426076323 154282688077504 387326781282713776
      1099079269756 47016066 598191514 = true := by decide +kernel

#print axioms primary_checks

/-- Auxiliary support bounds on multiplicity, weight, total and last degree. -/
structure Support where
  m : Nat
  W : Nat
  v : Nat
  c : Nat

def halfLinear : Support := ⟨18811, 13438, 25048, 2434⟩
def isolated : Support := ⟨120000, 85722, 159787, 15524⟩
def halfHigher : Support := ⟨2500, 1786, 3329, 232⟩
def quarterLinear : Support := ⟨38000, 36850, 67201, 6440⟩
def quarterHigher : Support := ⟨26000, 25213, 45979, 3379⟩
def light : Support := ⟨1000, 970, 1768, 141⟩

/-- For an ordinary cut both thresholds vanish. A low-contact branch only
reduces the allowance by 'prev'. The first failed threshold 'next' forces
a degree excess. A positive 'freq' specifies the separate frequency test. -/
structure Cut where
  d : Nat
  w : Nat
  q : Nat
  prev : Nat
  next : Nat
  freq : Nat
  gap : Nat
  excess : Nat
  loss : Nat
  margin : Nat

-- Boundary tests may lie outside the realizable region, e.g. (3,12,2) covers q ≥ 3.
private def cutOK (p : Profile) (surplus : Nat) (c : Cut) : Bool :=
  let D := p.k - 1
  let delta := p.A - D
  let gamma := delta + 4
  let lower := D - 4 + 4 * (p.A - c.next) +
    (if c.q = 2 then 5 * (D - 4 - c.next) else 0)
  let root := c.freq + n / 2 - 2 * delta
  let rad := n ^ 2 + 4 - 4 * n * delta
  decide (c.q ≤ c.d ∧ 4 * c.q ≤ c.w ∧ c.w ≤ 4 * c.d ∧
    c.prev < gamma ∧ c.gap < D ∧
    (if c.freq = 0 then c.gap = gamma - c.prev else
      c.gap = c.freq + c.w ∧ (2 * root) ^ 2 ≤ rad ∧ rad < (2 * root + 2) ^ 2) ∧
    (if c.next = 0 then c.excess = 0 else
      c.prev < c.next ∧ c.next < gamma ∧ c.excess = lower - (D * c.d - c.w)) ∧
    c.loss + c.margin = surplus ∧ 0 < c.margin)

/-- Check every supplied loss separately against the recomputed surplus.
Adding the costs on the right prevents truncated subtraction. -/
def source (p : Profile) (a : Support) (rank jets moment weight surplus : Nat)
    (cuts : List Cut) : Bool :=
  let D := p.k - 1
  decide (D * a.v ≤ a.m * (p.A - 1) ∧ a.v + 2 * a.W + 1 < bls ∧ a.m < bls ∧
    a.c ≤ a.v ∧ 4 * a.c ≤ a.W ∧ 1 < jets ∧ moment ≤ a.v * jets ∧
    weight ≤ a.W * jets ∧ D * moment + n * rank + surplus = a.m * p.A * jets + weight ∧
    0 < cuts.length) && cuts.all (cutOK p surplus)

theorem halfLinear_checks :
    source half halfLinear 5486638185688319484262 1096017745976791794
      16705815289142315417126 11626289286260848211411 68001077992765412108317092845
      [⟨24, 4, 1, 0, 0, 0, 187189955, 0,
         63718362975838072299845608774, 4282715016927339808471484071⟩,
       ⟨21, 5, 1, 0, 0, 0, 187189955, 0,
         64788779252675256935575487577, 3212298740090155172741605268⟩,
       ⟨17, 6, 1, 0, 0, 0, 187189955, 0,
         66382704316323364802993970088, 1618373676442047305323122757⟩,
       ⟨9, 7, 1, 0, 0, 132867580, 132867587, 0,
         50366934827889799823177708778, 17634143164875612285139384067⟩,
       ⟨12, 7, 1, 0, 0, 0, 187189955, 0,
         67044898833136369815546269471, 956179159629042292770823374⟩,
       ⟨5, 8, 1, 0, 0, 0, 187189955, 0,
         67380649906806723377668454851, 620428085958688730648637994⟩,
       ⟨3, 9, 1, 0, 0, 0, 187189955, 0,
         61974083422028167255602075973, 6026994570737244852715016872⟩] = true :=
  by decide +kernel

#print axioms halfLinear_checks

theorem isolated_checks :
    source half isolated 369178881464485363038825510 11561179085725878474000
      1124131334565424429003733175 782360677130367193611959850 4603456890265345529869606183657185
      [⟨11, 7, 1, 0, 0, 0, 187189955, 0,
         4603456156502389973778503791099478, 733762955556091102392557707⟩] = true :=
  by decide +kernel

#print axioms isolated_checks

theorem halfHigher_checks :
    source half halfHigher 28985683250789122 43640678503045
      88560964937125330 61056179232324354 327321970583165110385196
      [⟨2, 8, 2, 0, 0, 0, 187189955, 0,
         323866655716458478919035, 3455314866706631466161⟩] = true :=
  by decide +kernel

#print axioms halfHigher_checks

theorem quarterLinear_checks :
    source quarter quarterLinear 1057308157415099418677308 164603967543261917010
      6757387722449996109026409 4784439310391100511090521 25345349791413117529798669009634
      [⟨28, 4, 1, 0, 0, 0, 207114860, 0,
         24940570149815863184759306342745, 404779641597254345039362666889⟩,
       ⟨26, 5, 1, 0, 0, 0, 207114860, 0,
         24868112935794932324638043591665, 477236855618185205160625417969⟩,
       ⟨23, 6, 1, 0, 0, 0, 207114860, 0,
         25229283476513083941913626345710, 116066314900033587885042663924⟩,
       ⟨20, 7, 1, 0, 0, 0, 207114860, 0,
         25246411003200437462471779347495, 98938788212680067326889662139⟩,
       ⟨16, 8, 1, 0, 0, 0, 207114860, 0,
         25285630478143117383616485253330, 59719313270000146182183756304⟩,
       ⟨11, 9, 1, 0, 0, 0, 207114860, 0,
         25110577086793543323251567657460, 234772704619574206547101352174⟩,
       ⟨3, 10, 1, 1000000, 0, 0, 206114860, 0,
         25273979977504389352129990539295, 71369813908728177668678470339⟩,
       ⟨3, 10, 1, 0, 1000000, 0, 207114860, 1361330340,
         23880150839880369595523564290750, 1465198951532747934275104718884⟩,
       ⟨4, 10, 1, 0, 0, 0, 207114860, 0,
         25095743519005612622419533675955, 249606272407504907379135333679⟩] = true :=
  by decide +kernel

#print axioms quarterLinear_checks

theorem quarterHigher_checks :
    source quarter quarterHigher 103935979647561527012199 23682930962197300673
      666150130199711473896122 468222233248441327891356 2404333599829696756658513452870
      [⟨2, 8, 2, 0, 0, 133956720, 133956728, 0,
         1809855491277309656086803340852, 594478108552387100571710112018⟩,
       ⟨12, 8, 2, 0, 100000, 0, 207114860, 290688498,
         2404333156530785255951173685901, 443298911500707339766969⟩,
       ⟨12, 8, 2, 100000, 500000, 0, 207014860, 287088498,
         2403649187538501085994284976510, 684412291195670664228476360⟩,
       ⟨12, 8, 2, 500000, 2000000, 0, 206614860, 273588498,
         2400792678828894567997368685719, 3540921000802188661144767151⟩,
       ⟨12, 8, 2, 2000000, 6000000, 0, 205114860, 237588498,
         2388149504072939658082725960249, 16184095756757098575787492621⟩,
       ⟨12, 8, 2, 6000000, 14000000, 0, 201114860, 165588498,
         2351076129711410462869895584600, 53257470118286293788617868270⟩,
       ⟨12, 8, 2, 14000000, 0, 0, 193114860, 0,
         2278242723128502233870700001221, 126090876701194522787813451649⟩,
       ⟨5, 9, 2, 0, 15000000, 0, 207114860, 2035636684,
         2263799777244921575535157607541, 140533822584775181123355845329⟩,
       ⟨5, 9, 2, 15000000, 0, 0, 192114860, 0,
         2312535411781940127633921913640, 91798188047756629024591539230⟩,
       ⟨3, 10, 2, 0, 0, 0, 207114860, 0,
         2367160342283672670592483557429, 37173257546024086066029895441⟩] = true :=
  by decide +kernel

#print axioms quarterHigher_checks

theorem light_checks :
    source quarter light 351403309824167 2075344576151
      2243827113430589 1580623733366105 7291577216080003333502
      [⟨3, 12, 2, 0, 0, 0, 207114860, 0,
         6819851782451567964190, 471725433628435369312⟩] = true :=
  by decide +kernel

#print axioms light_checks

/-- Numerator of the off-exceptional charge, before multiplication by (n/A)^3.
The denominator is the product of the five power-map weights. -/
def outside (p : Profile) : Nat × Nat :=
  let b := p.b
  let k := p.k
  let J := 10 * p.v + b * p.W
  let w := 10 + 4 * b
  let M := 10 * (10 + b) * (10 + 2 * b) * (10 + 3 * b) * w
  let U := (2 * J + p.ell - 1) / p.ell
  let V := 2 * p.v / p.ell
  let E := w + k * (b + U)
  let D := w + k * (b + 2 * J)
  let R := w + k * (b + 2 * U)
  let C := E ^ 2 * (E + 3 * k * (U + b))
  let z := J ^ 3 * (D ^ 2 + J * D + J ^ 2) + U ^ 2 * (C + U * (R ^ 2 + U * R + U ^ 2))
    + w * (U * C + V * U ^ 2 * R ^ 2) + M * V * (V + 1) * (2 * k * V) ^ 2
  (if p.k = n / 2 then 2 * z else z, M)

def chamber (s t : Nat) : Bool :=
  decide (2 ≤ s ∧ 4 ≤ t ∧ 2 * t - 7 ≤ 2 * (s - 1))

/-- Deletion multiplier in units of 1/288. -/
def deletion (s t : Nat) (a : Support) : Nat :=
  let E := 2 * (s - 1)
  let F := 2 * t - 7
  F ^ 2 * (12 * F * (s * a.W + a.v * t) + (36 * E - 25 * F) * t * a.W)

def dominates (a b : Support) : Bool := decide (b.W ≤ a.W ∧ b.v ≤ a.v)

theorem support_order :
    dominates halfLinear halfHigher = true ∧
    dominates quarterLinear quarterHigher = true ∧ dominates quarterHigher light = true ∧
    chamber 11 7 = true := by decide +kernel

#print axioms support_order

/-- Numerator and denominator of the total charge for a specified terminal cell.
The isolated support is charged only for an empty product at half rate. -/
private def total (p : Profile) (d w num den : Nat) : Nat × Nat :=
  let isHalf := p.k == n / 2
  let s := p.v / p.ell - d
  let t := p.W / p.ell - w
  let a := if d = 0 then (if isHalf then halfLinear else quarterLinear)
    else if isHalf then halfHigher else if w < 8 then quarterHigher else light
  let j := deletion s t a + if isHalf && d == 0 then deletion 11 7 isolated else 0
  let extra := (1 + p.W / p.ell) * n ^ 2 * (if isHalf then 1 else 2)
  let (z, M) := outside p
  let scale := 288 * den
  let B := p.k * n
  let cost := z * n ^ 3 * p.A * scale + M *
    (j * B ^ 3 * p.A * den + 288 * num * B ^ 4 + scale * extra * p.A ^ 4)
  (cost, M * scale * p.A ^ 4)

/-- Check an exact upward rounding and strict slack against the smallest budget. -/
def charge (p : Profile) (d w num den ceiling : Nat) : Bool :=
  let (cost, divisor) := total p d w num den
  chamber (p.v / p.ell - d) (p.W / p.ell - w) &&
    decide ((ceiling - 1) * divisor < cost ∧ cost ≤ ceiling * divisor ∧ ceiling < bls)

theorem half_charges :
    charge half 0 0 0 1 60097364070401077660960910685416773995 = true ∧
    charge half 10 7 2752 9 140688615949157267284810367128683597780 = true :=
  by decide +kernel

theorem quarter_charges :
    charge quarter 0 0 0 1 124825262241301636028978862628275774848 = true ∧
    charge quarter 10 9 639615168295 603979776 152110766359737817350012749405437194255 = true :=
  by decide +kernel

#print axioms half_charges
#print axioms quarter_charges

-- Clear the denominators in the volume formulas by 60 · 5!. The three
-- coefficient rows are 60 · (-1)^(i+1) · choose(j,i)/i for i = 1,...,j.
private def adjusted (j : Nat) (main : Int) (f : Int → Int) : Int :=
  if j = 3 then
    20 * (60 * main - 110 * f 0 + 180 * f 1 - 90 * f 2 + 20 * f 3)
  else if j = 4 then
    5 * (60 * main - 125 * f 0 + 240 * f 1 - 180 * f 2 + 80 * f 3 - 15 * f 4)
  else
    60 * main - 137 * f 0 + 300 * f 1 - 300 * f 2 + 200 * f 3 - 75 * f 4 + 12 * f 5

/-- Normalized volume times 7200, for j = 3, 4, 5. -/
def volume (j : Nat) (d w : Int) : Int :=
  let D := max (d - 1) 1
  let W := w - 3
  let main := if j = 3 then 4 * D * W ^ 3
    else if j = 4 then d * W ^ 4 + 4 * w * D * W ^ 3
    else d * (2 * w + 1) * W ^ 4 + 4 * w * (w + 1) * D * W ^ 3
  adjusted j main fun i =>
    let z := (max 0 (W - i * D)) ^ 4
    let b := w - i * d
    if j = 3 then z else if j = 4 then b * z else b * (b + 1) * z

/-- The first (j = 4) or second (j = 5) directional correction times 7200. -/
def correction (j : Nat) (d w : Int) : Int :=
  let D := d - 2
  let W := if j = 4 then w - 7 else w - 8
  let a := d - 1
  let b := w - 4
  if D ≤ 0 ∨ W ≤ 0 then 0 else
  let main := if j = 4 then a * W ^ 4 + 4 * b * D * W ^ 3
    else (d * b + a * w) * W ^ 4 + 4 * w * b * D * W ^ 3
  adjusted j main fun i =>
    let t := (b - i * a) * (max 0 (W - i * D)) ^ 4
    if j = 4 then t else (w - i * d) * t

def linear (p : Profile) (d w : Nat) : Nat :=
  let direct := n * (volume 3 d w).toNat
  if w < 7 ∨ (p.k = n / 2 ∧ w = 7 ∧ (d = 9 ∨ d = 10)) then direct
  else max direct (p.A * (volume 4 d w - correction 4 d w).toNat)

private def cell (p : Profile) (ceiling d w multiplier : Nat) : Bool :=
  let (cost, divisor) := total p d w multiplier (7200 * n)
  chamber (p.v / p.ell - d) (p.W / p.ell - w) && decide (cost ≤ ceiling * divisor)

private def row (p : Profile) (ceiling w top : Nat) : Bool :=
  (List.range (top + 1)).all fun d =>
    decide (4 * d < w) || cell p ceiling d w (linear p d w)

-- At the only surviving quadratic weight nine the split weights must
-- be four and five up to order. Their minimal degrees are one and two.
private def quadratic (ceiling d : Nat) : Bool :=
  cell quarter ceiling d 9 (n * (volume 5 d 9 - correction 5 d 9).toNat) &&
  (List.range (d - 2)).all fun i =>
    cell quarter ceiling d 9 (linear quarter (i + 1) 4 + linear quarter (d - 1 - i) 5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem half_survivors :
    let C := 140688615949157267284810367128683597780
    linear half 10 7 * 9 = 2752 * (7200 * n) ∧
    row half C 4 23 = true ∧ row half C 5 20 = true ∧ row half C 6 16 = true ∧
    row half C 7 10 = true ∧ row half C 8 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem quarter_survivors :
    let C := 152110766359737817350012749405437194255
    linear quarter 10 9 * 603979776 = 639615168295 * (7200 * n) ∧
    row quarter C 4 27 = true ∧ row quarter C 5 25 = true ∧ row quarter C 6 22 = true ∧
    row quarter C 7 19 = true ∧ row quarter C 8 15 = true ∧ row quarter C 9 10 = true ∧
    quadratic C 3 = true ∧ quadratic C 4 = true := by decide +kernel

#print axioms half_survivors
#print axioms quarter_survivors

end ProximityGap.TerminalCaps
