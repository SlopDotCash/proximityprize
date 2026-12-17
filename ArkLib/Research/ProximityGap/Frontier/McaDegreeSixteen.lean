/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaReservedDegree

/-! # Half-rate MCA with separate signed comparisons in degree sixteen

The population, moment, rank, prefix and terminal tables come from
`probe_mca_degree_sixteen.py`. Check their dimension and budget implications,
including the binding signed comparison. The remaining rank and geometric
inputs are described in `mca-degree-sixteen.md`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace ProximityGap.McaDegreeSixteen
open McaReservedDegree (k n bls Triple)

def marks : ℕ := 728881595

def primaryData : ℕ × ℕ × ℕ × ℕ :=
  (5940293160, 549401603786, 193059038844, 56936998982698)

/-- Population, first moment, local rank, multiplicity, order and division debt. -/
def dimensions : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(109385557891051419, 348326974059009400788, 121965074486138941805,
    4000, 11, 3749585643362217179),
   (968430287375625577, 3120234152613095916216, 1057115475596687994165,
    4000, 6, 63291721216254278422),
   (850063684485171419, 2722827676368465640788, 936290107963166221805,
    4000, 5, 54617269483136417581),
   (1835132584570104677, 5883174872165089265200, 2018034018685240332869,
    4000, 1, 130321886547381439709),
   (850063684485171419, 2722827676368465640788, 936290107963166221805,
    4000, 12, 48777077451873971934),
   (850063684485171419, 2722827676368465640788, 936290107963166221805,
    4000, 34, 30465536944391892309),
   (565187481948971419, 1809558175480213240788, 623088172010463421805,
    4000, 46, 12410997350270648658),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 89, 253578818693912350579),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 98, 186619408913389902500),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 101, 161648164014552664115),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 103, 150158096949861143682),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 104, 142469424187252455580),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 107, 120097079253943112780),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 120, 20327180288243651602),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 105, 135512666088744717939),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 108, 115226082046807084596),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 121, 18411236109374039417),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 105, 131155180882851928241),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 108, 112120574996198823801),
   (7370355279327174125, 47124144545030459497220, 16301560981070814711118,
    8000, 121, 17224702114281035087)]

theorem dimensions_checked :
    (let (N, J, R, s) := primaryData
     116 * marks * N = (k - 1) * J + n * R + s ∧ 0 < s) ∧
    (116 * marks - 1) / (k - 1) = 157 ∧
    (4000 * marks - 1) / (k - 1) = 5430 ∧
    (8000 * marks - 1) / (k - 1) = 10861 ∧
    dimensions.length = 20 ∧
    dimensions.all (fun (N, J, R, m, b, loss) =>
      decide (0 < b ∧ (k - 1) * J + n * R + (marks - (k - 1)) * ((b - 1) * N + loss)
        < m * marks * N)) = true := by decide

/-- Direct signed test for index six, degree and height sixteen, last exponent two,
site order twelve. Decreasing marks by one reverses this particular comparison. -/
def critical (A : ℕ) : Prop :=
  let K := 70187725171613784556
  let M := 70660795555791074115 - K
  let D := k - 1
  let ΔJ := 355984437266104374742180 - 352945613948220497822202
  let ΔR := 119055283869818394464706 - 118017357445563630708508
  144 * M ≤ K ∧ D * ΔJ + n * ΔR <
    M * (7950 * A - 144 * (A - D)) + (K - 144 * M) * 16 * D

theorem adjacent : critical marks ∧ ¬ critical (marks - 1) := by
  unfold critical
  decide

/-- Index endpoints and the rounded pre-terminal maximum for each case. -/
def prefixes : List Triple :=
  [(0, 0, 126624002591326666161510614984557162912),
   (34, 45, 124311826654534753638402829132786019560),
   (46, 52, 130261998500375075363303456760599109749),
   (53, 56, 136355279803605471951629951290233876212),
   (57, 59, 141861653379106559964292017155139424925),
   (60, 62, 122385897003501568609351083983661745996),
   (60, 62, 130015777332853842748681570260276372739),
   (60, 62, 137419726241085712813797815978844085840),
   (63, 64, 124568838805504508559105500053873111690),
   (63, 64, 132745335644221646271141721219015017168),
   (63, 64, 140989741487591920221918992914059675326),
   (65, 67, 129889777765290362161618187113155433927),
   (65, 67, 140423229782855736491288928736338632137),
   (65, 67, 148025020100861717557327665226150156035)]

def reserve : ℕ := 1238539323830046917141779910217477094

/-- Index and charge for each individual terminal option, including omission. -/
def fees : List (ℕ × ℕ) :=
  [(0, 0),
   (3, 111499428131957400178114529048885958),
   (3, 637843686694509072102849961792601760),
   (4, 444174257757705828120240101785388358),
   (4, 1028381100766104618547986636884161350),
   (4, 1742983051713461670411776821848261120),
   (5, 5876603832927089738402065317642010758),
   (5, 16707899851104359356585016425137415800),
   (5, 5640948705378371650117559708823743400),
   (6, 3685466383550161833385412612932047167),
   (6, 19313137798878999038216189062743966969),
   (6, 13267005539194345800771524223816975092),
   (7, 12877474131969101999438376356948015880),
   (8, 13611284259822966316702654455570926648)]

def base (e : ℕ) := (if e ≤ 62 then 141861654 else 148025021) * 10 ^ 30
def extra : ℕ := 11881902 * 10 ^ 30

theorem prefixes_checked :
    prefixes.length = 14 ∧
    prefixes.all (fun (i, j, cost) => decide
      (i ≤ j ∧ j ≤ 67 ∧ cost ≤ base i ∧ cost ≤ base j)) = true := by decide

theorem fees_checked :
    fees.all (fun x => fees.all fun y => decide
      ((x.1 + y.1 ≤ 8 → x.2 + y.2 ≤ (x.1 + y.1) * reserve + extra) ∧
       (x.1 + y.1 ≤ 4 → x.2 + y.2 ≤ (x.1 + y.1) * reserve))) = true := by decide

theorem limits :
    2 ^ 128 * (base 0 + extra) < bls ∧ 2 ^ 128 * base 63 < bls ∧
    n + 1 - marks = 344860230 := by decide

/-- The integral prefix and disjoint terminal charges imply the tolerance.
The premise on labels is the written geometric and allocation bound. -/
theorem tolerance {e p labels : ℕ} {x y : ℕ × ℕ} (hp : bls ≤ p)
    (hx : x ∈ fees) (hy : y ∈ fees) (hw : x.1 + y.1 ≤ 8) (he : e + x.1 + y.1 ≤ 67)
    (h : labels + (x.1 + y.1) * reserve ≤ base e + (x.2 + y.2)) :
    2 ^ 128 * labels < p := by
  have fee := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fees_checked x hx) y hy)
  by_cases hsmall : e ≤ 62
  · have hf := fee.1 hw
    rw [show base e = base 0 by simp [base, hsmall]] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show labels ≤ base 0 + extra by omega))
      (lt_of_lt_of_le limits.1 hp)
  · have hf := fee.2 (by omega)
    rw [show base e = base 63 by simp [base, hsmall]] at h
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show labels ≤ base 63 by omega))
      (lt_of_lt_of_le limits.2.1 hp)

end ProximityGap.McaDegreeSixteen
