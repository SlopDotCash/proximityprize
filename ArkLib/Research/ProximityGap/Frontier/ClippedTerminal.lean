/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TerminalCaps

/-!
# Clipping the terminal product certificates

Inputs from clipped_terminal.py are the support data, ranks, moments and
quotient losses. Lean checks the primary interpolation margins, every cut and
the charge over the listed terminal ranges, including both split weights.
The clipping theorem, input counts, applicability of the ranges and geometric
bounds remain external. See docs/research/proximity-gap/clipped-terminal.md.
-/

namespace ProximityGap.ClippedTerminal

open TerminalCaps (Profile Support Cut chamber deletion dominates linear volume correction outside)

private def n : Nat := 2 ^ 30

def half : Profile := { TerminalCaps.half with A := 723904425 }
def quarter : Profile := { TerminalCaps.quarter with A := 475526461 }

/-- A support with the additional inequality alpha * t + beta * x ≤ cap. -/
structure Clipped where
  support : Support
  alpha : Nat
  beta : Nat
  cap : Nat

private def admissible (s : Clipped) : Bool :=
  decide (0 < s.alpha ∧ 0 < s.beta ∧ s.alpha * s.support.v ≤ s.cap)

/-- Use the least strict cutoff to check the original primary constraints.
At the larger chosen cutoff the contact slack vanishes and the interpolation
margin is positive. -/
def primary (p : Profile) (alpha beta cap rank jets moment weight L margin width floor : Nat) :
    Bool :=
  let D := p.k - 1
  let target := D * moment + n * rank
  let least := target / (jets - 1) + 1
  admissible ⟨⟨p.m, p.W, p.v, p.W / 4⟩, alpha, beta, cap⟩ &&
    TerminalCaps.primary p rank jets moment least (L - least) floor &&
    decide (least ≤ L ∧ L + (p.ell - 1) * (p.A - D) = p.m * p.A ∧
      0 < width ∧ D * p.v + width = L ∧ 0 < margin ∧ target + margin = L * (jets - 1) ∧
      weight ≤ p.W * jets)

theorem primary_checks :
    primary half 3 2 10985 22284970819705743 35744119536330 67234741119461908
      48273397470573636 1679590036718 10785113083112235074802 15290212618 349837400 = true ∧
    primary quarter 1 4 11152 61063715673992077 154025847131545 386367966823372597
      279826394167005418 1099071740872 3929526484041835511285 365423557 598215364 = true :=
  by decide +kernel

#print axioms primary_checks

/-- Check the surplus and every supplied cut against the same clipped input. -/
def source (p : Profile) (s : Clipped) (rank jets moment weight surplus : Nat)
    (cuts : List Cut) : Bool :=
  admissible s && TerminalCaps.source p s.support rank jets moment weight surplus cuts

def halfLinear : Clipped := ⟨⟨32000, 23168, 43136, 4272⟩, 3, 2, 151072⟩

theorem halfLinear_checks :
    source half halfLinear 139059807402112466713740 16412613171905210726
      426769868450609781872238 299477188079966217777471
      1762566622590181721839645246893
      [⟨24, 4, 1, 0, 0, 0, 187033518, 0,
         1632199809293249388092498186173, 130366813296932333747147060720⟩,
       ⟨21, 5, 1, 0, 0, 0, 187033518, 0,
         1663973611391398570568958764495, 98593011198783151270686482398⟩,
       ⟨17, 6, 1, 0, 0, 0, 187033518, 0,
         1710191818533068948200964281720, 52374804057112773638680965173⟩,
       ⟨9, 7, 1, 0, 0, 132838923, 132838930, 0,
         1305773788546923459203139685389, 456792834043258262636505561504⟩,
       ⟨12, 7, 1, 0, 0, 0, 187033518, 0,
         1732892440849726873793433912185, 29674181740454848046211334708⟩,
       ⟨5, 8, 1, 0, 0, 0, 187033518, 0,
         1745890919149093693438433382835, 16675703441088028401211864058⟩,
       ⟨3, 9, 1, 0, 0, 0, 187033518, 0,
         1607240609618504634807462167113, 155326012971677087032183079780⟩] = true :=
  by decide +kernel

#print axioms halfLinear_checks

def isolated : Clipped := ⟨⟨120000, 86880, 161760, 16020⟩, 3, 2, 566520⟩

theorem isolated_checks :
    source half isolated 386426073293356742425750290 12162655220022207105637
      1185978231248811204165896341 832259354585574098705147613
      4912942639185778687547043274782002
      [⟨11, 7, 1, 0, 0, 0, 187033518, 0,
         4912942404307767441493358194470041, 234878011246053685080311961⟩] = true :=
  by decide +kernel

#print axioms isolated_checks

def halfHigher : Clipped := ⟨⟨4000, 2896, 5392, 378⟩, 3, 2, 18884⟩

theorem halfHigher_checks :
    source half halfHigher 506248334715062012 478512448039739
      1557262433472190744 1082871612806327132
      5960203658865021651589460
      [⟨2, 8, 2, 0, 0, 0, 187033518, 0,
         5816490189356359423736360, 143713469508662227853100⟩] = true :=
  by decide +kernel

#print axioms halfHigher_checks

def quarterLinear : Clipped := ⟨⟨130000, 126100, 230230, 21970⟩, 1, 4, 629200⟩

theorem quarterLinear_checks :
    source quarter quarterLinear 1694885695620242891737229212 77230952026840177502304
      10854954415031165414664190603 7680115817227320747189687157
      40572690598108936701425308266415104
      [⟨28, 4, 1, 0, 0, 0, 207091010, 0,
         39994283300306771121067401295512905, 578407297802165580357906970902199⟩,
       ⟨26, 5, 1, 0, 0, 0, 207091010, 0,
         39883447835193043355864227684246140, 689242762915893345561080582168964⟩,
       ⟨23, 6, 1, 0, 0, 0, 207091010, 0,
         40467322848161507283759057708637255, 105367749947429417666250557777849⟩,
       ⟨20, 7, 1, 0, 0, 0, 207091010, 0,
         40499409307906446794950839536281955, 73281290202489906474468730133149⟩,
       ⟨16, 8, 1, 0, 0, 0, 207091010, 0,
         40566745005616536924086709211449255, 5945592492399777338599054965849⟩,
       ⟨11, 9, 1, 0, 0, 0, 207091010, 0,
         40289577508932563827063619085360160, 283113089176372874361689181054944⟩,
       ⟨3, 10, 1, 1000000, 0, 0, 206091010, 0,
         40554602471245721143822665725590330, 18088126863215557602642540824774⟩,
       ⟨3, 10, 1, 0, 1000000, 0, 207091010, 1361234940,
         38311668635789951438595973817845050, 2261021962318985262829334448570054⟩,
       ⟨4, 10, 1, 0, 0, 0, 207091010, 0,
         40268659023324718795375425043003570, 304031574784217906049883223411534⟩] = true :=
  by decide +kernel

#print axioms quarterLinear_checks

def compact : Clipped := ⟨⟨32000, 31040, 56672, 5408⟩, 1, 4, 154880⟩

theorem compact_checks :
    source quarter compact 377262993519061531776221 69833115229610555797
      2416045525163906513887649 1709364963845925312320981
      9004479736161581519891159102582
      [⟨29, 4, 1, 0, 0, 0, 207091010, 0,
         8663028185181271132347194394735, 341451550980310387543964707847⟩,
       ⟨4, 11, 1, 0, 0, 0, 207091010, 0,
         8187823975615874942032019772800, 816655760545706577859139329782⟩] = true :=
  by decide +kernel

#print axioms compact_checks

def quarterHigher : Clipped := ⟨⟨34000, 32606, 60214, 4165⟩, 1, 4, 164612⟩

theorem quarterHigher_checks :
    source quarter quarterHigher 494120440429497101616712 85949189981752938733
      3158930044659707090073205 2194464451486545221679303
      11091276047161501393189435475340
      [⟨2, 8, 2, 0, 0, 133958916, 133958924, 0,
         8293827982885411342535186883924, 2797448064276090050654248591416⟩,
       ⟨12, 8, 2, 0, 100000, 0, 207091010, 290593098,
         11091275531199141413121358199377, 515962359980068077275963⟩,
       ⟨12, 8, 2, 100000, 500000, 0, 206991010, 286993098,
         11088018550699919929501482578649, 3257496461581463687952896691⟩,
       ⟨12, 8, 2, 500000, 2000000, 0, 206591010, 273493098,
         11074460706076447222639692202986, 16815341085054170549743272354⟩,
       ⟨12, 8, 2, 2000000, 6000000, 0, 205091010, 237493098,
         11015127281550045378585118687143, 76148765611456014604316788197⟩,
       ⟨12, 8, 2, 6000000, 14000000, 0, 201091010, 165493098,
         10842170611751455482200028442471, 249105435410045910989407032869⟩,
       ⟨12, 8, 2, 14000000, 0, 0, 193091010, 0,
         10502614334657988259860252628560, 588661712503513133329182846780⟩,
       ⟨5, 9, 2, 0, 15000000, 0, 207091010, 2035541284,
         10468584491969563693732453037500, 622691555191937699456982437840⟩,
       ⟨5, 9, 2, 15000000, 0, 0, 192091010, 0,
         10653185859624491996142216085194, 438090187537009397047219390146⟩,
       ⟨3, 10, 2, 0, 0, 0, 207091010, 0,
         10933857375992369158191310061498, 157418671169132234998125413842⟩] = true :=
  by decide +kernel

#print axioms quarterHigher_checks

def light : Clipped := ⟨⟨1000, 970, 1768, 141⟩, 1, 4, 4857⟩

theorem light_checks :
    source quarter light 351327392422797 2073511100804
      2240830564382756 1578905837817461
      7256109899236481485753
      [⟨3, 12, 2, 0, 0, 0, 207091010, 0,
         6817852615942622305660, 438257283293859180093⟩] = true :=
  by decide +kernel

#print axioms light_checks

/-- The higher support pays for all compact and light deletions. The last
quarter-rate deletion uses the larger linear support only in the small box. -/
theorem support_order :
    dominates halfLinear.support halfHigher.support = true ∧
    dominates quarterHigher.support compact.support = true ∧
    dominates quarterHigher.support light.support = true ∧
    chamber 11 7 = true ∧ chamber 28 10 = true := by decide +kernel

#print axioms support_order

/-- The two ordinary compact cuts suffice outside the last linear box. -/
theorem compact_cases {d w : Nat} (hw : 4 ≤ w) (hd : w ≤ 3 * d + 1) :
    (d ≤ 28 ∧ w ≤ 10) ∨ (29 ≤ d ∧ 4 ≤ w) ∨ (4 ≤ d ∧ 11 ≤ w) := by omega

#print axioms compact_cases

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

-- The scale of the residual multiplier is 7200*n. Deletion has scale 288.
-- The half-rate isolated term is rounded together with ordinary deletions.
private def ordinary (p : Profile) (d w multiplier : Nat) : Nat :=
  let isHalf := p.k == n / 2
  let a := if isHalf then (if d = 0 then halfLinear else halfHigher)
    else if w < 8 then quarterHigher else light
  let j := deletion (p.v / p.ell - d) (p.W / p.ell - w) a.support +
    if isHalf && d == 0 then deletion 11 7 isolated.support else 0
  let extra := (1 + p.W / p.ell) * n ^ 2 * (if isHalf then 1 else 2)
  let (z, M) := outside p
  let den := 7200 * n
  let scale := 288 * den
  let B := p.k * n
  let cost := z * n ^ 3 * p.A * scale + M *
    (j * B ^ 3 * p.A * den + 288 * multiplier * B ^ 4 + scale * extra * p.A ^ 4)
  ceilDiv cost (M * scale * p.A ^ 4)

-- Separately round the larger support used at most once at quarter rate.
private def lastQuarter : Nat :=
  ceilDiv (deletion 28 10 quarterLinear.support * (quarter.k * n) ^ 3) (288 * quarter.A ^ 3)

private def valid (p : Profile) (d w : Nat) : Bool :=
  chamber (p.v / p.ell - d) (p.W / p.ell - w) &&
    decide (0 < (outside p).2 ∧ 0 < p.A)

def halfCeiling : Nat := 142646392774446340601052274468349220893
def quarterCeiling : Nat := 152835787743331639543199233601077711228

theorem half_charges :
    valid half 0 0 = true ∧ valid half 10 7 = true ∧
    ordinary half 0 0 0 = 92849179276906777628581038436991635696 ∧
    ordinary half 0 0 0 < halfCeiling ∧
    linear half 10 7 * 9 = 2752 * (7200 * n) ∧
    ordinary half 10 7 (linear half 10 7) = halfCeiling ∧
    halfCeiling < TelescopingQuotient.bls := by decide +kernel

theorem quarter_charges :
    valid quarter 0 0 = true ∧ valid quarter 19 7 = true ∧
    ordinary quarter 0 0 0 = 111683174484133221994849936450073207690 ∧
    ordinary quarter 0 0 0 + lastQuarter = 112068861936113445682292823747838881415 ∧
    ordinary quarter 0 0 0 + lastQuarter < quarterCeiling ∧
    linear quarter 19 7 * 9 = 6208 * (7200 * n) ∧
    ordinary quarter 19 7 (linear quarter 19 7) = quarterCeiling ∧
    quarterCeiling < TelescopingQuotient.bls := by decide +kernel

#print axioms half_charges
#print axioms quarter_charges

private def cell (p : Profile) (ceiling d w multiplier : Nat) : Bool :=
  valid p d w && decide (ordinary p d w multiplier ≤ ceiling)

private def row (p : Profile) (ceiling w top : Nat) : Bool :=
  (List.range (top + 1)).all fun d =>
    decide (4 * d < w) || cell p ceiling d w (linear p d w)

-- The only quadratic row has weight nine. Up to order the split weights
-- are four and five, with minimal degrees one and two.
private def quadratic (d : Nat) : Bool :=
  cell quarter quarterCeiling d 9 (n * (volume 5 d 9 - correction 5 d 9).toNat) &&
  (List.range (d - 2)).all fun i =>
    cell quarter quarterCeiling d 9 (linear quarter (i + 1) 4 + linear quarter (d - 1 - i) 5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem half_survivors :
    row half halfCeiling 4 23 = true ∧ row half halfCeiling 5 20 = true ∧
    row half halfCeiling 6 16 = true ∧ row half halfCeiling 7 10 = true ∧
    row half halfCeiling 8 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem quarter_survivors :
    row quarter quarterCeiling 4 27 = true ∧ row quarter quarterCeiling 5 25 = true ∧
    row quarter quarterCeiling 6 22 = true ∧ row quarter quarterCeiling 7 19 = true ∧
    row quarter quarterCeiling 8 15 = true ∧ row quarter quarterCeiling 9 10 = true ∧
    quadratic 3 = true ∧ quadratic 4 = true := by decide +kernel

#print axioms half_survivors
#print axioms quarter_survivors

end ProximityGap.ClippedTerminal
