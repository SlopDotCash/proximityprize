/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfListMarkedComparison

/-!
# Retaining the actual grade in a boundary height cut

The Newton supporting inequality and the two complementary excess comparisons
used by `joint-boundary-list.md`. The finite production certificates below are
replayed by `scripts/probes/probe_joint_boundary_list.py`. Chart ranks, Newton
state realizability, proper sections and the operational LIST reduction remain
written. The endpoint depends on those additional arguments.
-/

set_option autoImplicit false

namespace ProximityGap.JointBoundaryList

open Finset

/-- The thirteen-root coefficient contains a monomial of degree 21 and positive
length 8. Degree 22 and derivative weight 8 then leave only three actual grades. -/
theorem reserved_grade (mu : ℤ) (hlo : 2 * 21 + 8 ≤ mu) (hhi : mu ≤ 2 * 22 + 8) :
    mu = 50 ∨ mu = 51 ∨ mu = 52 := by omega

/-- A single Newton supporting plane pays all local costs. No sign condition
on the local cost or contact functions is needed. -/
theorem newton_cost_bound {ι : Type*} (sites : Finset ι)
    (cost g h c : ι → ℚ) (o s E C : ℚ) (hs : 0 ≤ s)
    (hcost : ∀ a ∈ sites, cost a ≤ o + s * g a)
    (hnewton : ∀ a ∈ sites, 16 * g a ≤ 162 + 38 * h a + c a)
    (hh : ∑ a ∈ sites, h a ≤ E) (hc : ∑ a ∈ sites, c a ≤ C) :
    16*∑ a ∈ sites, cost a ≤
      (sites.card : ℚ) * (16 * o + 162 * s) + 38 * s * E + s * C := by
  have hlocal : ∀ a ∈ sites,
      16 * cost a ≤ 16 * o + 162 * s + 38 * s * h a + s * c a := by
    intro a ha
    have h1 := hcost a ha
    have h2 := mul_le_mul_of_nonneg_left (hnewton a ha) hs
    nlinarith only [h1, h2]
  have total := sum_le_sum hlocal
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at total
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 38 * s by positivity)
  have h2 := mul_le_mul_of_nonneg_left hc hs
  nlinarith only [total, h1, h2]

/-- The low-excess comparison, retaining the discarded singleton's full degree.
Its hypotheses are the explicit Newton and failed-interpolation inequalities,
not an assumed list bound. -/
theorem excludes_reserved {ι : Type*} (sites : Finset ι)
    (cost g h c : ι → ℚ) (o s Y L D e cutoff : ℚ)
    (hs : 0 ≤ s) (hprice : 16 * Y ≤ 38 * s) (he : e ≤ cutoff)
    (hcost : ∀ a ∈ sites, cost a ≤ o + s * g a)
    (hnewton : ∀ a ∈ sites, 16 * g a ≤ 162 + 38 * h a + c a)
    (hh : ∑ a ∈ sites, h a ≤ e + D)
    (hc : ∑ a ∈ sites, c a ≤ 156 * D)
    (hstrict : (sites.card : ℚ) * (16 * o + 162 * s) + 156 * D * s +
      (38 * s - 16 * Y) * (cutoff + D) < 16 * L) :
    ¬ (L + (e + D) * Y ≤ ∑ a ∈ sites, cost a) := by
  have hb := newton_cost_bound sites cost g h c o s (e + D) (156 * D)
    hs hcost hnewton hh hc
  have he' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hprice)
  intro hfailed
  nlinarith only [hb, he', hstrict, hfailed]

/-- Each factor has one actual grade. The high-excess cut and the reserved
comparison may therefore use a cutoff selected separately at that grade. -/
theorem excess_split (left sigma N M e cutoff : ℚ)
    (high : cutoff < e → N * M < left + sigma * e)
    (low : e ≤ cutoff → False)
    (failed : left + sigma * e ≤ N * M) : False := by
  by_cases he : e ≤ cutoff
  · exact low he
  · exact (not_lt_of_ge failed) (high (lt_of_not_ge he))

#print axioms reserved_grade
#print axioms newton_cost_bound
#print axioms excludes_reserved
#print axioms excess_split


def cutCost0 (r : ℕ) : ℤ :=
  match r with
  | 0 => 15046943674948523050268975
  | 1 => 15268574846551261667233374
  | 2 => 15484350675816750000349479
  | 3 => 15693255396367804570229302
  | 4 => 15894281516075777779949463
  | 5 => 16086439832998667020844244
  | 6 => 16268764843071860422099815
  | 7 => 16440316389863669237225681
  | 8 => 16600180675462955557459943
  | 9 => 16747471347740995855569704
  | 10 => 16881330729073893815857375
  | 11 => 17000930872441414699330486
  | 12 => 17105473466540666252889216
  | 13 => 17194191190746595241486417
  | 14 => 17266355936035954331595537
  | 15 => 17321292758570377857489786
  | 16 => 17358394585307086150725371
  | 17 => 17377135002899080586591944
  | 18 => 17377078370713721836545385
  | 19 => 17357887312412708869428519
  | 20 => 17319327607125371888801242
  | 21 => 17261270459071460225534704
  | 22 => 17183692069991572632478542
  | 23 => 17086672884724589709749269
  | 24 => 16970479538396549310381516
  | 25 => 16835621448383948985340357
  | 26 => 16682596520808890092943751
  | 27 => 16511893893186185187357075
  | 28 => 16324061742557927844833072
  | 29 => 16119699465359593943389371
  | _ => 15899448567820959089095771

def cutCost1 (r : ℕ) : ℤ :=
  match r with
  | 0 => 15055809394723332360316952
  | 1 => 15277037524446268368360671
  | 2 => 15492437574989131898168158
  | 3 => 15700989731392444453984417
  | 4 => 15901682554602917717478773
  | 5 => 16093523254704987483314626
  | 6 => 16275543208171391221567442
  | 7 => 16446799592843411015996889
  | 8 => 16606376361631590948520785
  | 9 => 16753385290490792145399380
  | 10 => 16886967167927819241297417
  | 11 => 17006292813382697511067310
  | 12 => 17110562948587564591369622
  | 13 => 17199009519896904262768897
  | 14 => 17270903886699085006618785
  | 15 => 17325570742566229241148056
  | 16 => 17362402788248159787016647
  | 17 => 17380873488165713504220978
  | 18 => 17380547150838578484739677
  | 19 => 17361086388044100136241555
  | 20 => 17322256978273899691374357
  | 21 => 17263930125721340106806408
  | 22 => 17186082032153327885285226
  | 23 => 17088793142408742341096524
  | 24 => 16972330660236033017677892
  | 25 => 16837223350427292531975224
  | 26 => 16683976798694980128300571
  | 27 => 16513077784643690962792661
  | 28 => 16325072265716863310468320
  | 29 => 16120557552881822122148607
  | _ => 15900173196849638727994714

def cutCost2 (r : ℕ) : ℤ :=
  match r with
  | 0 => 1013125996478392803947529
  | 1 => 1024906121281605458228153
  | 2 => 1036512774831266190275623
  | 3 => 1047885960694241292767814
  | 4 => 1058963789497204255019934
  | 5 => 1069682630792973725672537
  | 6 => 1079977174978960656536187
  | 7 => 1089780480900615128535368
  | 8 => 1099024250560186079889255
  | 9 => 1107639265642669272898950
  | 10 => 1115555940245783218531360
  | 11 => 1122705040407459998056822
  | 12 => 1129018572109556614962918
  | 13 => 1134429471652921700442883
  | 14 => 1138874780679336087245973
  | 15 => 1142302265116636226478424
  | 16 => 1144666490468222146224533
  | 17 => 1145928961586673435958914
  | 18 => 1146058087600104378498333
  | 19 => 1145029001753141239707182
  | 20 => 1142823357621916117884868
  | 21 => 1139429993089810681326152
  | 22 => 1134847111985105858170047
  | 23 => 1129077171906448949793017
  | 24 => 1122128275973981599846842
  | 25 => 1114014072530481567533939
  | 26 => 1104753364123264104853148
  | 27 => 1094369653203577503977908
  | 28 => 1082890736906204412390308
  | 29 => 1070348146699893292917824
  | _ => 1056776610898444628619263

def cutCost (r g : ℕ) : ℤ :=
  match r with
  | 0 => cutCost0 g
  | 1 => cutCost1 g
  | _ => cutCost2 g

def cutLeft (r : ℕ) : ℤ :=
  match r with
  | 0 => 18634852221454687301462620808043540
  | 1 => 18636556219859157874739830837695761
  | _ => 1229849292559942804628192853104967

def cutSigma (r : ℕ) : ℤ :=
  match r with
  | 0 => 58099917025373205832352
  | 1 => 56751394584748456218752
  | _ => 1573072822102245890274

def cutMax (r : ℕ) : ℤ :=
  match r with
  | 0 => 17377135002899080586591944
  | 1 => 17380873488165713504220978
  | _ => 1146058087600104378498333

def cutoff (r : ℕ) : ℤ :=
  match r with
  | 0 => 407993913
  | 1 => 458395468
  | _ => 458471356

/-- All 93 local integer-contact costs obey their cutoff maximum. -/
theorem cut_local (r g : ℕ) (hr : r ≤ 2) (hg : g ≤ 30) :
    cutCost r g ≤ cutMax r := by
  interval_cases r <;> interval_cases g <;>
    norm_num [cutCost, cutCost0, cutCost1, cutCost2, cutMax]

/-- Exact floor division and strict positivity at the first integer excess.
The preceding integer fails this fixed unpriced numerical comparison. -/
theorem cut_numbers (r : ℕ) (hr : r ≤ 2) :
    0 < cutSigma r ∧
    cutoff r = (1073741824 * cutMax r - cutLeft r) / cutSigma r + 1 ∧
    0 < cutLeft r + cutoff r * cutSigma r - 1073741824 * cutMax r ∧
    cutLeft r + (cutoff r - 1) * cutSigma r - 1073741824 * cutMax r ≤ 0 := by
  interval_cases r <;> norm_num [cutLeft, cutSigma, cutMax, cutoff]

/-- The independently computed actual-grade cutoff excludes every larger excess. -/
theorem high_excess (r : ℕ) (hr : r ≤ 2) (e : ℚ) (he : (cutoff r : ℚ) ≤ e) :
    (1073741824 * cutMax r : ℚ) < cutLeft r + e * cutSigma r := by
  have hs : (0 : ℚ) < cutSigma r := by exact_mod_cast (cut_numbers r hr).1
  have hbase : (0 : ℚ) < cutLeft r + (cutoff r : ℚ) * cutSigma r-
      1073741824 * cutMax r := by exact_mod_cast (cut_numbers r hr).2.2.1
  nlinarith

def directLeft (r : ℕ) : ℚ :=
  match r with
  | 0 => 25520867229898838770336132093598188
  | 1 => 25534787362949473849303417312098982
  | _ => 25548707942638375035661314071047251

def directY (r : ℕ) : ℚ :=
  match r with
  | 0 => 1275262831892025996234657
  | 1 => 1275260993635861265872812
  | _ => 1275259155347566852153457

def directSlope (r : ℕ) : ℚ :=
  match r with
  | 0 => 831238821710541878008289
  | 1 => 831238517701176139867044
  | _ => 831238213642905324931477

def directOffset (r : ℕ) : ℚ :=
  match r with
  | 0 => 10613276334603464539282997
  | 1 => 10626249745960851004590018
  | _ => 10639223310190985106145854

def directMargin (r : ℕ) : ℚ :=
  match r with
  | 0 => 1224263087388482064748102772499724
  | 1 => 660530240558986135170077823740104
  | _ => 659587312270988801623530279946434

/-- All actual-grade cutoffs lie inside the inherited ungraded interval, and
all direct prices and margins meet the generic reserved-comparison theorem. -/
theorem direct_numbers (r : ℕ) (hr : r ≤ 2) :
    0 ≤ cutoff r ∧ cutoff r ≤ 525439390 ∧
    0 ≤ directSlope r ∧ 16 * directY r ≤ 38 * directSlope r ∧
    0 < directMargin r ∧
    16 * directLeft r - (1073741824 * (16 * directOffset r + 162 * directSlope r)+
      156 * 536870911 * directSlope r+
      (38 * directSlope r - 16 * directY r) * ((cutoff r : ℚ) + 536870911)) =
        directMargin r := by
  interval_cases r <;>
    norm_num [cutoff, directLeft, directY, directSlope, directOffset, directMargin]

/-- The reserved low-excess branch, for each of its three actual grades. -/
theorem no_reserved_failure {ι : Type*} (r : ℕ) (hr : r ≤ 2)
    (sites : Finset ι) (hn : sites.card = 1073741824)
    (cost g h c : ι → ℚ) (e : ℚ) (he : e ≤ cutoff r)
    (hcost : ∀ a ∈ sites, cost a ≤ directOffset r + directSlope r * g a)
    (hnewton : ∀ a ∈ sites, 16 * g a ≤ 162 + 38 * h a + c a)
    (hh : ∑ a ∈ sites, h a ≤ e + 536870911)
    (hc : ∑ a ∈ sites, c a ≤ 156 * 536870911) :
    ¬ (directLeft r + (e + 536870911) * directY r ≤ ∑ a ∈ sites, cost a) := by
  obtain ⟨_, _, hs, hp, hm, heq⟩ := direct_numbers r hr
  apply excludes_reserved sites cost g h c (directOffset r) (directSlope r)
    (directY r) (directLeft r) 536870911 e (cutoff r) hs hp he hcost hnewton hh hc
  rw [hn]
  norm_num only [Nat.cast_ofNat]
  linarith

def markedCost (r : ℕ) : ℚ :=
  match r with
  | 0 => 1019760960994166826208474
  | 1 => 1031043387022275962576348
  | 2 => 1042177099774029798370208
  | 3 => 1053102280305868331405174
  | 4 => 1063757156330629642499115
  | 5 => 1074078146657824150610419
  | 6 => 1083999907814208433472922
  | 7 => 1093455359629767477965499
  | 8 => 1102375944397175739450915
  | 9 => 1110692052943313432139225
  | 10 => 1118333570707774771039233
  | 11 => 1125230600483283604074607
  | 12 => 1131314368853255295400804
  | 13 => 1136516084097511978827168
  | 14 => 1140769440085116209820300
  | 15 => 1144020775907909586886401
  | 16 => 1146223396798204119904183
  | 17 => 1147337638201073908103420
  | 18 => 1147330838463263390388865
  | 19 => 1146177152837996467002552
  | 20 => 1143857343215114212588449
  | 21 => 1140359435615113887087226
  | 22 => 1135680895345093898919497
  | 23 => 1129823508342516191713389
  | 24 => 1122794766444629486676820
  | 25 => 1114607760607906329207136
  | 26 => 1105280783408239739471326
  | 27 => 1094836868258634033118542
  | 28 => 1083303377707101409748520
  | 29 => 1070711436615139332712456
  | 30 => 1057095388892282965665553
  | _ => 1042492165701206097968925

def markedPrice : ℚ := -6799737810517714555

def markedMax : ℚ := 1147337638201073908103420

def markedTilted : ℚ := 1147453233743852709250855

def markedY : ℚ := 56479624605338449014541

def markedOrderPrice : ℚ := 55915470497189893931875

def markedSource (A e : ℚ) : ℚ :=
  1933481144720107956716372135248451 +
    (A - 722283000) * 4361783392476792795445370 + e * markedY

/-- All 32 costs, including both contacts attaining the negative debit price. -/
theorem marked_local (g : ℕ) (hg : g ≤ 31) :
    markedCost g ≤ markedMax ∧ markedCost g - markedPrice * g ≤ markedTilted := by
  interval_cases g <;> norm_num [markedCost, markedMax, markedPrice, markedTilted]

theorem marked_admissible :
    markedPrice < 0 ∧ 0 ≤ markedOrderPrice + markedPrice ∧
    markedOrderPrice + markedPrice ≤ markedY ∧
    markedCost 17 - markedPrice * 17 = markedTilted ∧
    markedCost 18 - markedPrice * 18 = markedTilted := by
  norm_num [markedPrice, markedOrderPrice, markedY, markedCost, markedTilted]

def markedMargin (A e : ℚ) : ℚ := markedSource A e -
  ((1073741824 - A) * markedMax + A * markedTilted+
    (markedOrderPrice + markedPrice) * (23 * 536870911 - 8 + A - 536870911 + 4 + e))

/-- The marked source and its local order loss are priced on the same set. -/
theorem marked_formula (A e : ℚ) :
    markedMargin A e = 725103345832262989672640687211 +
      (A - 722283000) * 4305759126174634618080615 + e * 570953845959072797221 := by
  unfold markedMargin markedSource markedMax markedTilted markedOrderPrice markedPrice markedY
  ring

theorem marked_positive (A e : ℚ) (hA : 722283000 ≤ A) (he : 0 ≤ e) :
    0 < markedMargin A e := by
  rw [marked_formula]
  nlinarith

/-- Arithmetic only; the operational implication is the written geometric proof. -/
theorem endpoint_and_budget :
    2 ^ 30 - 722283000 = (351458824 : ℕ) ∧
    351458824 = (351448824 : ℕ) + 10000 ∧
    351458824 = (351449266 : ℕ) + 9558 ∧
    (42811397440944656309656790259924165170 : ℕ) <
      146759943553630590310599705471681762236 ∧
    (135716351763242027709850028243660800000 : ℕ) <
      146759943553630590310599705471681762236 := by norm_num

#print axioms cut_local
#print axioms cut_numbers
#print axioms high_excess
#print axioms direct_numbers
#print axioms no_reserved_failure
#print axioms marked_local
#print axioms marked_admissible
#print axioms marked_formula
#print axioms marked_positive
#print axioms endpoint_and_budget

end ProximityGap.JointBoundaryList
