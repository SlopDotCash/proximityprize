/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfListMarkedComparison

/-!
# Retained coefficient and boundary certificates

Exact finite comparisons for `retained-boundary-list.md`. The contact geometry,
Newton-state realizability, interpolation and LIST assembly remain written.
These declarations alone do not assert an operational LIST or MCA endpoint.
-/
set_option autoImplicit false

namespace ProximityGap.RetainedBoundaryList
open Finset

/-- A retained coefficient supplies a second lower bound on actual grade. -/
theorem retained_grade (d r a s mu : ℤ) (hs : s ≤ a)
    (hd : 3 * d ≤ mu) (hterm : 3 * (r + a) + 2 * r ≤ mu) :
    max (3 * d) (3 * (r + s) + 2 * r) ≤ mu := by omega

/-- Summed local prices, with their full content-height budget, exclude failure. -/
theorem coefficient_exclusion {ι : Type*} (sites : Finset ι)
    (debit pay : ι → ℚ) (M Y c B f e : ℚ)
    (hM : 0 < M) (hY : 0 ≤ Y)
    (hloc : ∀ a ∈ sites, M * debit a ≤ Y * (c + pay a))
    (hpay : ∑ a ∈ sites, pay a ≤ B + M * e)
    (hstrict : Y * ((sites.card : ℚ) * c + B) < M * f) :
    ¬ (f + e * Y ≤ ∑ a ∈ sites, debit a) := by
  have hh := sum_le_sum hloc
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hh
  have hp := mul_le_mul_of_nonneg_left hpay hY
  intro hf
  have hm := mul_le_mul_of_nonneg_left hf (le_of_lt hM)
  nlinarith only [hh, hp, hm, hstrict]

/-- The exact three-way test used for a quadratic price on a marking frequency. -/
theorem quadratic_nonnegative (C T Q x : ℚ) (hQ : 0 < Q)
    (hC : 0 ≤ C) (h1 : 0 ≤ C + T + Q)
    (hdisc : 0 ≤ T ∨ T ≤ -2 * Q ∨ T * T ≤ 4 * Q * C)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ C + T * x + Q * x * x := by
  rcases hdisc with hT | hT | hT
  · have ht := mul_nonneg hT hx
    have hq := mul_nonneg (le_of_lt hQ) (sq_nonneg x)
    nlinarith
  · have hp := mul_nonneg (sub_nonneg.mpr hx1)
      (show 0 ≤ -T - Q * (1 + x) by nlinarith)
    nlinarith
  · have hs := sq_nonneg (2 * Q * x + T)
    have hh : 0 ≤ 4 * Q * (C + T * x + Q * x * x) := by nlinarith
    nlinarith

#print axioms retained_grade
#print axioms coefficient_exclusion
#print axioms quadratic_nonnegative

def debit0 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 4643465945930965291779
  | 2 => 9286860986301422161889
  | 3 => 13930194720291521537229
  | 4 => 18573467147067098348265
  | 5 => 23216668665740329357654
  | 6 => 27859808876332309786800
  | 7 => 32502878178763292900357
  | 8 => 37145886172260713957450
  | 9 => 41788832855990579109593
  | 10 => 46431708629003846800045
  | 11 => 51074523091383186401284
  | 12 => 55717266643002004250668
  | 13 => 60359948883134965805735
  | 14 => 65002569810933818693972
  | 15 => 69645119825417103988108
  | 16 => 74287608526714694208062
  | 17 => 78930026314653203050201
  | 18 => 83572382788539956381764
  | 19 => 88214677947541361411561
  | 20 => 92856902190629193704381
  | 21 => 97499065117980474856145
  | 22 => 102141157129360478410720
  | 23 => 106783187824138226380018
  | 24 => 111425157201480297530645
  | 25 => 116067055662782728565136
  | 26 => 120708892805783832413566
  | 27 => 125350659032687715073895
  | 28 => 129992363940439467083385
  | 29 => 134634007528205838883617
  | 30 => 139275580199792086360291
  | 31 => 143917091550527516185003
  | 32 => 148558531985040139056804
  | 33 => 153199911097851381589835
  | 34 => 157841228888113304527705
  | 35 => 162482475762069723699660
  | _ => 167123661312626460320887

def credit0 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 39302345
  | 5 => 78604690
  | 6 => 117907035
  | 7 => 196511725
  | 8 => 314418760
  | 9 => 471628140
  | 10 => 668139865
  | 11 => 903953935
  | 12 => 1116475750
  | 13 => 1430894510
  | 14 => 1777333450
  | 15 => 2091752210
  | 16 => 2484775660
  | 17 => 2956403800
  | 18 => 3743881985
  | 19 => 4278119200
  | 20 => 4938962425
  | 21 => 5615830215
  | 22 => 6260677825
  | 23 => 6968120035
  | 24 => 7928817690
  | 25 => 8637691185
  | 26 => 9598388840
  | 27 => 10559086495
  | 28 => 11519784150
  | 29 => 12305831050
  | 30 => 13502357250
  | _ => 14288404150

def debit1 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 5495869025058987483697
  | 2 => 10991651888004385069658
  | 3 => 16487360778530981852029
  | 4 => 21982995695765015562854
  | 5 => 27478544451132925707192
  | 6 => 32974019232101430897847
  | 7 => 38469407848120064883191
  | 8 => 43964722488956543244687
  | 9 => 49459963153737380312968
  | 10 => 54955117653492958375563
  | 11 => 60450198176086556166302
  | 12 => 65945192530895460817980
  | 13 => 71440112907760242080938
  | 14 => 76934959305483492199752
  | 15 => 82429719535347513361797
  | 16 => 87924405785288366151135
  | 17 => 93419005864611163499429
  | 18 => 98913531962904669889988
  | 19 => 104407984079296236807880
  | 20 => 109902350024996064563401
  | 21 => 115396641988012923368542
  | 22 => 120890847777254848526520
  | 23 => 126384979582708185276025
  | 24 => 131879037403500561909224
  | 25 => 137373009050770149177490
  | 26 => 142866906712272990143642
  | 27 => 148360718197170350416001
  | 28 => 153854455695521212729543
  | 29 => 159348119206453482273466
  | 30 => 164841696540707618860973
  | 31 => 170335199886437879740034
  | 32 => 175828617052733573210591
  | 33 => 181321960229726247377621
  | 34 => 186815229416217941540419
  | 35 => 192308412423203268463927
  | _ => 197801521438908978639663

def credit1 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 46248960
  | 5 => 92497920
  | 6 => 138746880
  | 7 => 184995840
  | 8 => 277493760
  | 9 => 416240640
  | 10 => 524151497
  | 11 => 662898377
  | 12 => 847894217
  | 13 => 1125387977
  | 14 => 1495379657
  | 15 => 1927033234
  | 16 => 2297024919
  | 17 => 2759514519
  | 18 => 3297024914
  | 19 => 3759514519
  | 20 => 4314502034
  | 21 => 4961987479
  | 22 => 5609462770
  | 23 => 6285720050
  | 24 => 6933205490
  | 25 => 7701960690
  | 26 => 8441944050
  | 27 => 9303197170
  | 28 => 10135678450
  | 29 => 11089429490
  | 30 => 12043180530
  | 31 => 12996931570
  | 32 => 13950682610
  | _ => 14875661810

def debit2 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 175473061071276264693700
  | 2 => 350944955260891981507734
  | 3 => 526415471738667339227429
  | 4 => 701884821327951213439625
  | 5 => 877352793206372793747735
  | 6 => 1052819598186881665958224
  | 7 => 1228285236262082033553511
  | 8 => 1403749496625222043857768
  | 9 => 1579212590076224478648086
  | 10 => 1754674305813554622869927
  | 11 => 1930134854629327413420647
  | 12 => 2105594236516148140539839
  | 13 => 2281052240690692279642785
  | 14 => 2456509077926863943334293
  | 15 => 2631964537449148321866361
  | 16 => 2807418830026235099401133
  | 17 => 2982871955650730653134298
  | 18 => 3158323703560142396084855
  | 19 => 3333774284507543949864442
  | 20 => 3509223487740846991169424
  | 21 => 3684671524005316582925220
  | 22 => 3860118393290963876309045
  | 23 => 4035563884861318244151913
  | 24 => 4211008209446029108129153
  | 25 => 4386451156316433999508650
  | 26 => 4561892936191776124695461
  | 27 => 4737333549064665170867526
  | 28 => 4912772784222055943815845
  | 29 => 5088210852370174297795514
  | 30 => 5263647542801183564188149
  | 31 => 5439083066213502596086052
  | 32 => 5614517422599742168208551
  | 33 => 5789950401270281886416369
  | 34 => 5965382212905323693640092
  | 35 => 6140812646823056068386294
  | _ => 6316241913698475140545678

def credit2 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 32557366
  | 3 => 65114732
  | 4 => 97672098
  | 5 => 130229464
  | 6 => 195344196
  | 7 => 293016294
  | 8 => 390688392
  | 9 => 520917856
  | 10 => 683704686
  | 11 => 879048882
  | 12 => 1139507810
  | 13 => 1399966738
  | 14 => 1725540398
  | 15 => 2116228790
  | 16 => 2572031914
  | 17 => 3181343522
  | 18 => 3572031914
  | 19 => 4092949770
  | 20 => 4678982358
  | 21 => 5330129678
  | 22 => 6069670750
  | 23 => 6785932802
  | 24 => 7567309586
  | 25 => 8404522756
  | 26 => 9251014272
  | 27 => 10153342174
  | 28 => 11055670076
  | 29 => 11967276324
  | 30 => 12934718958
  | 31 => 13902161592
  | 32 => 14869604226
  | 33 => 15837046860
  | _ => 16813767840

def debit3 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 4400842644554090181656
  | 2 => 8801626521262030536176
  | 3 => 13202351629406837395303
  | 4 => 17603010279953138383833
  | 5 => 22003610161213043170557
  | 6 => 26404143584859686582284
  | 7 => 30804618238496725507798
  | 8 => 35205034121407316965661
  | 9 => 39605383546681492072767
  | 10 => 44005674200506114618230
  | 11 => 48405898396679604793581
  | 12 => 52806063820680491721469
  | 13 => 57206170471792073106074
  | 14 => 61606210665229429135170
  | 15 => 66006192085054532107987
  | 16 => 70406107047190733120482
  | 17 => 74805963234991787958046
  | 18 => 79205760647741135009260
  | 19 => 83605491602778548994379
  | 20 => 88005163782041465229733
  | 21 => 92404769503577811138281
  | 22 => 96804316448616923714172
  | 23 => 101203804616442382029154
  | 24 => 105603226326518300680541
  | 25 => 110002589258657932625781
  | 26 => 114401885733033426920440
  | 27 => 118801123428750056430422
  | 28 => 123200302345091540909392
  | 29 => 127599414803645980059435
  | 30 => 131998468482102799220011
  | 31 => 136397455702758014268085
  | 32 => 140796384142593188721137
  | 33 => 145195253800892183013482
  | 34 => 149594057001366727062980
  | 35 => 153992801419582773448716
  | 36 => 158391479379959849941190
  | _ => 162790098557356165605945

def credit3 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 32359676
  | 3 => 64719352
  | 4 => 97079028
  | 5 => 129438704
  | 6 => 194158056
  | 7 => 291237084
  | 8 => 388316112
  | 9 => 517754816
  | 10 => 679553196
  | 11 => 873711252
  | 12 => 1132588660
  | 13 => 1391466068
  | 14 => 1715062828
  | 15 => 2103378940
  | 16 => 2556414404
  | 17 => 3168098292
  | 18 => 3556414404
  | 19 => 4074169220
  | 20 => 4656643388
  | 21 => 5303836908
  | 22 => 6044959500
  | 23 => 6756872372
  | 24 => 7533504596
  | 25 => 8371706216
  | 26 => 9213057792
  | 27 => 10115978764
  | 28 => 11018899736
  | 29 => 11924970664
  | 30 => 12892610988
  | 31 => 13860251312
  | 32 => 14827891636
  | 33 => 15795531960
  | _ => 16766322240

def debit (r g : ℕ) : ℤ :=
  match r with
  | 0 => debit0 g
  | 1 => debit1 g
  | 2 => debit2 g
  | _ => debit3 g

def credit (r g : ℕ) : ℤ :=
  match r with
  | 0 => credit0 g
  | 1 => credit1 g
  | 2 => credit2 g
  | _ => credit3 g

def mass (r : ℕ) : ℤ :=
  match r with
  | 0 => 7024697560970943372805
  | 1 => 8485583155363887097836
  | 2 => 269444456832688547253886
  | _ => 6797975432887943956937

def intercept (r : ℕ) : ℤ :=
  match r with
  | 0 => 8279671030
  | 1 => 8637153587
  | 2 => 8344939267
  | _ => 8289146829

def sourceValue (r : ℕ) : ℤ :=
  match r with
  | 0 => 93893377609832249753504801586359
  | 1 => 110988775142895601910021730410159
  | 2 => 3544637839587885399066021300189510
  | _ => 88849156717327912860844063626479

def totalBill (r : ℕ) : ℤ :=
  match r with
  | 0 => 13340032160618839370
  | 1 => 13073791265913784910
  | 2 => 13155294968321105248
  | _ => 13069916131682636736

def margin (r : ℕ) : ℤ :=
  match r with
  | 0 => 26148631
  | 1 => 5896141
  | 2 => 61357
  | _ => 27647

def sourceZ (r : ℕ) : ℤ :=
  match r with
  | 0 => 7029996126828586260856
  | 1 => 8491838240487749463909
  | 2 => 269545244960524345378731
  | _ => 6803507110724476293273

def sourceT (r : ℕ) : ℤ :=
  match r with
  | 0 => 578857424322911090100426503
  | 1 => 709806297475044194436640485
  | 2 => 44863458383944244781849099377
  | _ => 568016102870134881868380624

def sourceU (r : ℕ) : ℤ :=
  match r with
  | 0 => 441950397455527780155943155
  | 1 => 560075500687172211576113196
  | 2 => 35520613195076362650441457285
  | _ => 421000862822434365492719734

def multT (r : ℕ) : ℤ :=
  match r with
  | 0 => 578317528011768484801526673
  | 1 => 709155410293708806793844332
  | 2 => 44842500381858689476029512589
  | _ => 567449883811236473203871948

def multU (r : ℕ) : ℤ :=
  match r with
  | 0 => 441556072691914154385198334
  | 1 => 559588350312754960837746374
  | 2 => 35504942582336093753598812267
  | _ => 420593538671608309729147518

def sourceRank (r : ℕ) : ℤ :=
  match r with
  | 0 => 182435054485579113044748115
  | 1 => 215531677839979669172299744
  | 2 => 13778746913252256566499627997
  | _ => 172745797533480472903379091

def multRank (r : ℕ) : ℤ :=
  match r with
  | 0 => 182348232113795207211937492
  | 1 => 215433671111599884459580528
  | 2 => 13775600078728206637764389591
  | _ => 172654592541016780388873823

def contactCap (r : ℕ) : ℕ :=
  match r with
  | 0 => 31
  | 1 => 33
  | 2 => 34
  | _ => 34

def sourceOrder (r : ℕ) : ℤ :=
  match r with
  | 0 => 100000
  | 1 => 100000
  | 2 => 200000
  | _ => 100000

def weight (r : ℕ) : ℤ :=
  match r with
  | 0 => 11
  | 1 => 11
  | 2 => 11
  | _ => 12

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- All compressed local inequalities, including the hardest highest-grade rows. -/
theorem local_tables (r g : ℕ) (hr : r ≤ 3) (hg : g ≤ contactCap r) :
    0 ≤ debit r g ∧
    1000000000 * debit r g ≤ mass r * (intercept r + credit r g) := by
  interval_cases r <;> norm_num [contactCap] at hg <;> interval_cases g <;>
    norm_num [debit, debit0, debit1, debit2, debit3, credit,
      credit0, credit1, credit2, credit3, mass, intercept]

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- The four source expressions and positive integer margins are evaluated. -/
theorem coefficient_numbers (r : ℕ) (hr : r ≤ 3) :
    sourceValue r = sourceOrder r * 722250000 * (sourceZ r - mass r)-
      536870911 * (sourceT r - multT r) + sourceU r - multU r+
      (25 * 536870911 - weight r) * mass r - 1073741824 * (sourceRank r - multRank r) ∧
    0 < mass r ∧ 0 < margin r ∧
    margin r * 1000000000 * mass r ≤
      1000000000 * sourceValue r - mass r * totalBill r := by
  interval_cases r <;> norm_num [mass, intercept, sourceValue, totalBill, margin,
    sourceZ, sourceT, sourceU, multT, multU, sourceRank, multRank, sourceOrder, weight]

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Each group pays its true coefficient-height allowance. -/
theorem coefficient_price_allowances :
    20 * 39302345 ≤ (1000000000 : ℤ) ∧
    6 * 330428850 ≤ (2000000000 : ℤ) ∧
    20 * 46248960 ≤ (1000000000 : ℤ) ∧
    4 * 246657737 + 308329788 ≤ (2000000000 : ℤ) ∧
    30 * 32557366 ≤ (1000000000 : ℤ) ∧
    30 * 32359676 ≤ (1000000000 : ℤ) ∧
    14 * 64766628 ≤ (1000000000 : ℤ) ∧
    6 * 323833141 ≤ (2000000000 : ℤ) := by norm_num

#print axioms local_tables
#print axioms coefficient_numbers
#print axioms coefficient_price_allowances

def primarySurplus (r : ℕ) : ℤ :=
  match r with
  | 0 => 60476465874111452229185089113767603801583147006
  | 1 => 60476465874111452229185089113767603801583147006
  | 2 => 59808578730671862231808071235072957604548152997
  | 3 => 285849776102676107112192494179204275672847413050
  | 4 => 58418099334265386760760885110131746765186041589
  | _ => 58418099334265386760760885110131746765186041589

def primaryMass (r : ℕ) : ℤ :=
  match r with
  | 0 => 321726057235653171853070405572208385776
  | 1 => 325419483058720824738537104832918491360
  | 2 => 318821397284790611783094481057941856974
  | 3 => 1524638881067435909338560165320058977240
  | 4 => 313544061574694457746675601332830068040
  | _ => 311921441727658227162565587677950185088

def primaryMargin (r : ℕ) : ℤ :=
  match r with
  | 0 => 2595939
  | 1 => 462472
  | 2 => 2213645
  | 3 => 2107780
  | 4 => 936346
  | _ => 1905562

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Strict initial cuts at the new marking, with all integer roundings retained. -/
theorem primary_numbers (r : ℕ) (hr : r ≤ 5) :
    0 < primaryMass r ∧ 0 < primaryMargin r ∧
    (185379093 + primaryMargin r - 1) * primaryMass r < primarySurplus r := by
  interval_cases r <;> norm_num [primaryMass, primaryMargin, primarySurplus]

#print axioms primary_numbers

def momentCredit (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 35714285
  | 3 => 71428570
  | 4 => 107142855
  | 5 => 142857140
  | 6 => 214285710
  | 7 => 321428565
  | 8 => 464285705
  | 9 => 642857130
  | 10 => 857142840
  | 11 => 1107142835
  | 12 => 1392857115
  | 13 => 1749999965
  | 14 => 2178571385
  | 15 => 2678571375
  | 16 => 3178571385
  | 17 => 3678571375
  | 18 => 4249999935
  | 19 => 4892857065
  | 20 => 5607142765
  | 21 => 6357142770
  | 22 => 7142857040
  | 23 => 7964285615
  | 24 => 8821428455
  | 25 => 9714285600
  | 26 => 10642857010
  | 27 => 11607142725
  | 28 => 12571428440
  | 29 => 13535714155
  | 30 => 14499999870
  | _ => 15499999850

def momentC (r : ℕ) : ℤ :=
  match r with
  | 0 => 983887993
  | _ => 975387089

def momentT (r : ℕ) : ℤ :=
  match r with
  | 0 => 1524458918
  | _ => 1545600791

def momentQ (r : ℕ) : ℤ :=
  match r with
  | 0 => 12991653250
  | _ => 12979012281

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Both new quadratic certificates pass at every compressed Newton contact. -/
theorem moment_numbers (r g : ℕ) (hr : r ≤ 1) (hg : g ≤ 31) :
    0 < momentQ r ∧ 0 ≤ momentC r + momentCredit g ∧
    0 ≤ momentC r + momentCredit g + (momentT r - 1000000000 * g) + momentQ r ∧
    (0 ≤ momentT r - 1000000000 * g ∨
      momentT r - 1000000000 * g ≤ -2 * momentQ r ∨
      (momentT r - 1000000000 * g) ^ 2 ≤ 4 * momentQ r * (momentC r + momentCredit g)) := by
  interval_cases r <;> interval_cases g <;>
    norm_num [momentC, momentT, momentQ, momentCredit]

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- The retained fifteen-root coefficient forces grade 85, and pays its height. -/
theorem moment_grade_and_height :
    max (3 * 23) (3 * (8 + 15) + 2 * 8) = (85 : ℤ) ∧
    28 * 35714285 ≤ (1000000000 : ℤ) := by norm_num

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Endpoint conversion and the unchanged regular-population reserve. -/
theorem endpoint_arithmetic :
    1073741824 - 722250000 = (351491824 : ℤ) ∧
    351491824 - 351458824 = (33000 : ℤ) ∧
    135716351763242027709850028243660800000 <
      (146759943553630590310599705471681762236 : ℤ) := by norm_num

#print axioms moment_numbers
#print axioms moment_grade_and_height
#print axioms endpoint_arithmetic

def meanContact (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 4
  | 6 => 5
  | 7 => 5
  | 8 => 6
  | 9 => 6
  | 10 => 7
  | 11 => 7
  | 12 => 8
  | 13 => 8
  | 14 => 9
  | 15 => 9
  | 16 => 10
  | 17 => 10
  | 18 => 11
  | 19 => 11
  | 20 => 12
  | 21 => 12
  | 22 => 13
  | 23 => 13
  | 24 => 14
  | 25 => 14
  | 26 => 15
  | 27 => 15
  | 28 => 16
  | 29 => 16
  | 30 => 17
  | 31 => 17
  | 32 => 18
  | 33 => 18
  | 34 => 19
  | 35 => 19
  | 36 => 20
  | 37 => 20
  | 38 => 21
  | 39 => 21
  | 40 => 22
  | 41 => 22
  | 42 => 23
  | 43 => 23
  | 44 => 24
  | 45 => 24
  | 46 => 25
  | 47 => 25
  | 48 => 26
  | 49 => 26
  | 50 => 27
  | 51 => 27
  | 52 => 28
  | 53 => 28
  | 54 => 29
  | 55 => 29
  | 56 => 30
  | _ => 31

def meanFull (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 1
  | 14 => 0
  | 15 => 1
  | 16 => 0
  | 17 => 1
  | 18 => 0
  | 19 => 1
  | 20 => 0
  | 21 => 1
  | 22 => 0
  | 23 => 1
  | 24 => 0
  | 25 => 1
  | 26 => 0
  | 27 => 1
  | 28 => 0
  | 29 => 1
  | 30 => 0
  | 31 => 1
  | 32 => 0
  | 33 => 1
  | 34 => 0
  | 35 => 1
  | 36 => 0
  | 37 => 1
  | 38 => 0
  | 39 => 1
  | 40 => 0
  | 41 => 1
  | 42 => 0
  | 43 => 1
  | 44 => 0
  | 45 => 1
  | 46 => 0
  | 47 => 1
  | 48 => 0
  | 49 => 1
  | 50 => 0
  | 51 => 1
  | 52 => 0
  | 53 => 1
  | 54 => 0
  | 55 => 1
  | 56 => 0
  | _ => 1

def meanCredit0 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 25741478
  | 3 => 51482956
  | 4 => 77224434
  | 5 => 463346604
  | 6 => 128707390
  | 7 => 489088082
  | 8 => 205931824
  | 9 => 540571038
  | 10 => 308897736
  | 11 => 617795472
  | 12 => 437605126
  | 13 => 720761384
  | 14 => 592053994
  | 15 => 849468774
  | 16 => 797985818
  | 17 => 1029659120
  | 18 => 1055400598
  | 19 => 1261332422
  | 20 => 1287073900
  | 21 => 1467264246
  | 22 => 1595971636
  | 23 => 1750420504
  | 24 => 1956352328
  | 25 => 2085059718
  | 26 => 2368215976
  | 27 => 2471181888
  | 28 => 2831562580
  | 29 => 2908787014
  | 30 => 3346392140
  | 31 => 3397875096
  | 32 => 3912704656
  | 33 => 3938446134
  | 34 => 4681031354
  | 35 => 4530500128
  | 36 => 5298826826
  | 37 => 5376051260
  | 38 => 5968105254
  | 39 => 6019588210
  | 40 => 6688866638
  | 41 => 6714608116
  | 42 => 7560159248
  | 43 => 7461110978
  | 44 => 8332403588
  | 45 => 8358145066
  | 46 => 9255179154
  | 47 => 9156130884
  | 48 => 10078906450
  | 49 => 10130389406
  | 50 => 11053164972
  | 51 => 10954116702
  | 52 => 12027423494
  | 53 => 11928375224
  | 54 => 13001682016
  | 55 => 12902633746
  | 56 => 13876892268
  | _ => 14803585476

def meanCredit1 (r : ℕ) : ℤ :=
  match r with
  | 0 => 0
  | 1 => 0
  | 2 => 26837348
  | 3 => 53674696
  | 4 => 80512044
  | 5 => 483072264
  | 6 => 134186740
  | 7 => 509909612
  | 8 => 214698784
  | 9 => 563584308
  | 10 => 322048176
  | 11 => 644096352
  | 12 => 456234916
  | 13 => 751445744
  | 14 => 617259004
  | 15 => 885632484
  | 16 => 831957788
  | 17 => 1073493920
  | 18 => 1100331268
  | 19 => 1315030052
  | 20 => 1341867400
  | 21 => 1529728836
  | 22 => 1663915576
  | 23 => 1824939664
  | 24 => 2039638448
  | 25 => 2173825188
  | 26 => 2469036016
  | 27 => 2576385408
  | 28 => 2952108280
  | 29 => 3032620324
  | 30 => 3488855240
  | 31 => 3542529936
  | 32 => 4079276896
  | 33 => 4106114244
  | 34 => 4837740764
  | 35 => 4723373248
  | 36 => 5481837116
  | 37 => 5562349160
  | 38 => 6179608164
  | 39 => 6233282860
  | 40 => 6931053908
  | 41 => 6957891256
  | 42 => 7796867168
  | 43 => 7736174348
  | 44 => 8601987608
  | 45 => 8628824956
  | 46 => 9521475564
  | 47 => 9460782744
  | 48 => 10380270700
  | 49 => 10433945396
  | 50 => 11353433352
  | 51 => 11292740532
  | 52 => 12326596004
  | 53 => 12265903184
  | 54 => 13299758656
  | 55 => 13239065836
  | 56 => 14212228488
  | _ => 15178373016

def meanC (r : ℕ) : ℤ :=
  match r with
  | 0 => 8254944260
  | _ => 2163679720

def meanT (r : ℕ) : ℤ :=
  match r with
  | 0 => -18960556622
  | _ => -1325600637

def meanQ (r : ℕ) : ℤ :=
  match r with
  | 0 => 28067927423
  | _ => 14956008316

def meanB (r : ℕ) : ℤ :=
  match r with
  | 0 => 73306789
  | _ => 27539585

def meanCredit (r g : ℕ) : ℤ :=
  match r with
  | 0 => meanCredit0 g
  | _ => meanCredit1 g

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Full-fibre indicators are retained in the nineteen-root moment certificate. -/
theorem mean_moment_numbers (r i : ℕ) (hr : r ≤ 1) (hi : i ≤ 57) :
    0 < meanQ r ∧ 0 ≤ meanC r + meanCredit r i ∧
    0 ≤ meanC r + meanCredit r i + meanT r - 1000000000 * meanContact i+
      meanB r * meanFull i + meanQ r ∧
    (0 ≤ meanT r - 1000000000 * meanContact i + meanB r * meanFull i ∨
      meanT r - 1000000000 * meanContact i + meanB r * meanFull i ≤ -2 * meanQ r ∨
      (meanT r - 1000000000 * meanContact i + meanB r * meanFull i) ^ 2 ≤
        4 * meanQ r * (meanC r + meanCredit r i)) := by
  interval_cases r <;> interval_cases i <;>
    norm_num [meanC, meanT, meanQ, meanB, meanContact, meanFull,
      meanCredit, meanCredit0, meanCredit1]

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Both full-fibre prices fit the exact available coefficient height. -/
theorem mean_height_prices :
    36 * 25741478 + 73306789 ≤ (1000000000 : ℤ) ∧
    36 * 26837348 + 27539585 ≤ (1000000000 : ℤ) ∧
    max (3 * 25) (3 * (6 + 19) + 2 * 6) = (87 : ℤ) := by norm_num

#print axioms mean_moment_numbers
#print axioms mean_height_prices

def heightCost0 (r : ℕ) : ℤ :=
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

def heightCost1 (r : ℕ) : ℤ :=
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

def heightCost2 (r : ℕ) : ℤ :=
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

def heightCost (r g : ℕ) : ℤ :=
  match r with
  | 0 => heightCost0 g
  | 1 => heightCost1 g
  | _ => heightCost2 g

def heightLeft (r : ℕ) : ℤ :=
  match r with
  | 0 => 18632697262368042663114088644843540
  | 1 => 18634397884816334293052610834495761
  | _ => 1229709761726191279183352549918967

def heightSigma (r : ℕ) : ℤ :=
  match r with
  | 0 => 58099917025373205832352
  | 1 => 56751394584748456218752
  | _ => 1573072822102245890274

def heightMass (r : ℕ) : ℤ :=
  match r with
  | 0 => 918690117012112292257377
  | 1 => 918689794090071912767527
  | _ => 56480049234426813362524

def heightOrderPrice (r : ℕ) : ℤ :=
  match r with
  | 0 => 860590199986739086425025
  | 1 => 861938399505323456548775
  | _ => 54906976412324567472250

def heightPrice (r : ℕ) : ℤ :=
  match r with
  | 0 => -56632185358750046559
  | 1 => -326337327135019481301
  | _ => 129126013430942539419

def heightMax (r : ℕ) : ℤ :=
  match r with
  | 0 => 17377135002899080586591944
  | 1 => 17380873488165713504220978
  | _ => 1146058087600104378498333

def heightTilt (r : ℕ) : ℤ :=
  match r with
  | 0 => 17378097750050179337383447
  | 1 => 17386421222727008835403095
  | _ => 1143733819358347412788791

def heightCut (r : ℕ) : ℤ :=
  match r with
  | 0 => 444925392
  | 1 => 495199247
  | _ => 506322113

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Every height-cut contact is checked before the signed price is applied. -/
theorem height_costs (r g : ℕ) (hr : r ≤ 2) (hg : g ≤ 30) :
    heightCost r g ≤ heightMax r ∧
    heightCost r g - heightPrice r * g ≤ heightTilt r := by
  interval_cases r <;> interval_cases g <;>
    norm_num [heightCost, heightCost0, heightCost1, heightCost2,
      heightPrice, heightMax, heightTilt]

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Negative debit prices are admitted only with a nonnegative total price.
Both sides of each first excluded integer excess are evaluated. -/
theorem height_cutoffs (r : ℕ) (hr : r ≤ 2) :
    0 ≤ heightOrderPrice r + heightPrice r ∧
    heightOrderPrice r + heightPrice r < heightMass r ∧
    heightLeft r - 351491824 * heightMax r - 722250000 * heightTilt r-
      11996539127 * heightPrice r + (heightSigma r - heightPrice r) * heightCut r > 0 ∧
    heightLeft r - 351491824 * heightMax r - 722250000 * heightTilt r-
      11996539127 * heightPrice r + (heightSigma r - heightPrice r) * (heightCut r - 1) ≤ 0 := by
  interval_cases r <;> norm_num [heightLeft, heightSigma, heightMass,
    heightOrderPrice, heightPrice, heightMax, heightTilt, heightCut]

def reservedLeft (r : ℕ) : ℤ :=
  match r with
  | 0 => 25518465881738150149931887747598188
  | 1 => 25532369908907397943833867998598982
  | _ => 25546274382433407624389635925047251

def reservedMass (r : ℕ) : ℤ :=
  match r with
  | 0 => 1275262831892025996234657
  | 1 => 1275260993635861265872812
  | _ => 1275259155347566852153457

def reservedSlope (r : ℕ) : ℤ :=
  match r with
  | 0 => 831238821710541878008289
  | 1 => 831238517701176139867044
  | _ => 831238213642905324931477

def reservedOffset (r : ℕ) : ℤ :=
  match r with
  | 0 => 10613276334603464539282997
  | 1 => 10626249745960851004590018
  | _ => 10639223310190985106145854

def reservedSurplus (r : ℕ) : ℤ :=
  match r with
  | 0 => 772841591401948736879722154464594
  | 1 => 210278445652342321432668730192384
  | _ => 85539848999148568877598297850236

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- The sharp Newton plane closes each complementary low-excess range. -/
theorem reserved_numbers (r : ℕ) (hr : r ≤ 2) :
    0 ≤ reservedSlope r ∧ reservedSlope r ≤ reservedMass r ∧
    16 * reservedMass r ≤ 38 * reservedSlope r ∧ 0 < reservedSurplus r ∧
    reservedSurplus r = 16 * reservedLeft r - 156 * 536870911 * reservedSlope r-
      1073741824 * (16 * reservedOffset r + 162 * reservedSlope r)-
      (38 * reservedSlope r - 16 * reservedMass r) * (heightCut r + 536870911) := by
  interval_cases r <;> norm_num [reservedSlope, reservedMass, reservedSurplus,
    reservedLeft, reservedOffset, heightCut]

#print axioms height_costs
#print axioms height_cutoffs
#print axioms reserved_numbers

set_option maxHeartbeats 2400000 in
-- Reduce all rows of the finite production table in this declaration.
/-- Exact limits of the two selected squarefree coefficient supports.
These are limits of these fixed comparisons, not counterexamples to list safety. -/
theorem fixed_support_boundaries :
    0 < 1000000000 * (sourceValue 2 - 820 * sourceOrder 2 * (sourceZ 2 - mass 2))-
      mass 2 * totalBill 2 ∧
    1000000000 * (sourceValue 2 - 821 * sourceOrder 2 * (sourceZ 2 - mass 2))-
      mass 2 * totalBill 2 ≤ 0 ∧
    0 < 1000000000 * (sourceValue 3 - 339 * sourceOrder 3 * (sourceZ 3 - mass 3))-
      mass 3 * totalBill 3 ∧
    1000000000 * (sourceValue 3 - 340 * sourceOrder 3 * (sourceZ 3 - mass 3))-
      mass 3 * totalBill 3 ≤ 0 ∧
    1000000000 * (sourceValue 2 - 13740 * sourceOrder 2 * (sourceZ 2 - mass 2))-
      mass 2 * totalBill 2 < 0 ∧
    1000000000 * (sourceValue 3 - 13740 * sourceOrder 3 * (sourceZ 3 - mass 3))-
      mass 3 * totalBill 3 < 0 := by
  norm_num [sourceValue, sourceOrder, sourceZ, mass, totalBill]

#print axioms fixed_support_boundaries

end ProximityGap.RetainedBoundaryList
