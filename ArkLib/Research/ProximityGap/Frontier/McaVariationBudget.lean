/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaThirdBudget

/-! # Budget comparisons for arbitrary multiplicity

The input moments, strip maxima and direct-count maxima are computed
in probe_mca_higher_variation.py. These checks do not assume an MCA
inequality, nor do they prove that the supplied maxima are exhaustive.
-/

set_option autoImplicit false

namespace ProximityGap.McaVariationBudget

private def n : ℕ := 2 ^ 30
private def p : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513

structure Profile where
  m : ℕ
  w : ℕ
  v : ℕ
  h : ℕ
  count : ℕ
  moment : ℕ
  rank : ℕ
  loss : ℕ

structure Body where
  h : ℕ
  v : ℕ
  q : ℕ

def fits (A k : ℕ) (r : Profile) : Bool :=
  decide (r.m > 0 ∧ r.m * A < p ∧ r.h < p ∧ r.h ≥ r.v ∧ r.v + 1 ≥ r.m + r.w ∧
    r.v = (r.m * A - 1) / (k - 1) ∧
    (k - 1) * r.moment + n * r.rank + r.loss < r.m * A * r.count)

def admissible (A k : ℕ) (b : Body) : Bool :=
  decide (b.h ≥ b.v ∧ b.v ≥ b.q ∧ b.q ≥ 6 ∧ b.q % 6 = 0 ∧ b.h * k ≥ n - A + 1)

def volume (b : Body) : ℕ :=
  (360 * (2 * b.h * b.v - b.v ^ 2) * b.q ^ 3 + 85 * b.q ^ 5 -
    330 * b.h * b.q ^ 4 + 215) / 216

def charge (k : ℕ) (b : Body) (r : Profile) : ℕ :=
  let dilation := max ((r.h + b.h - 1) / b.h)
    (max ((r.v + b.v - 1) / b.v) ((r.w + b.q - 1) / b.q))
  4 * dilation * volume b * k ^ 3

/-- The denominator here is A squared. A three-dimensional component
uses four times k cubed and two surface estimates. -/
def exceptional (A k : ℕ) (b : Body) : ℕ :=
  let u := k * n
  let j := b.h * (2 * b.v - b.q) - b.v ^ 2
  let P₂ := 3 * b.q ^ 2 * j + 7 * b.q ^ 4 / 8
  let P₁ := 3 * b.q * j + b.q ^ 3
  let P₀ := 2 * b.h * b.v - b.v ^ 2
  let B₁ := 2 * u + A
  let B₂ := 3 * u ^ 2 + A * B₁
  (5 * b.h * A ^ 2 + (volume b + P₂) * (4 * k ^ 3 * A ^ 2 + 2 * B₂) +
    P₁ * B₂ + P₀ * B₁ * A + A ^ 2 - 1) / A ^ 2

/-- At rate 1/4, the arithmetic for the stated moments and maxima. -/
theorem quarter :
    let A := 486600000
    let k := n / 4
    let primary : Profile := ⟨60, 46, 108, 1730,
      492390566, 31427147012,
      5531526287, 0⟩
    let early : Profile := ⟨119, 92, 215, 3460,
      14003869636, 1780760433320,
      304863460232, 5232988277767025190⟩
    let mid : Profile := ⟨1800, 1404, 3262, 120000,
      23951826457664560, 46416163489839843700,
      7641590100455749782, 292858079790891322546840710⟩
    let short : Profile := ⟨12000, 9720, 21752, 192000,
      79056120311598168180, 1018741526513360417774778,
      170203103959572820702067, 5341075170535484945607569814225⟩
    let tall : Profile := ⟨6000, 4710, 10876, 5400000,
      136780480217659799071, 886750331904399818255400,
      144106538812065184494631, 6483233195839952642051249897475⟩
    let ten : Profile := ⟨30000, 23550, 54381, 300000000,
      4745768665585574414649836, 153863292898780336197640767180,
      24980402665048477666338467280, 1153463915039971879916054824948857405⟩
    let base : Body := ⟨primary.h, primary.v, primary.w + 2⟩
    let stage : Body := ⟨640, 34, 12⟩
    let last : Body := ⟨640, 34, 12⟩
    let fixed := exceptional A k base + charge k base early + charge k stage mid
    let finish := max (charge k last short) (charge k last tall)
    let direct := 138747915886680278705241436737195500000
    let small : Body := ⟨640, 10, 6⟩
    let total := fixed + max direct (max finish (charge k small ten))
    admissible A k small = true ∧
    [base, stage, last].all (admissible A k) = true ∧
    [primary, early, mid, short, tall, ten].all (fits A k) = true ∧
    7 * primary.h < k ∧ k < A ∧ A < n ∧ n - A + 1 = 587141825 ∧
    total ≤ p / 2 ^ 128 := by
  decide +kernel

/-- At rate 1/8, the arithmetic for the stated moments and maxima. -/
theorem eighth :
    let A := 323370000
    let k := n / 8
    let primary : Profile := ⟨56, 52, 134, 3202,
      1645892763, 128816422512,
      11656018696, 0⟩
    let early : Profile := ⟨111, 108, 267, 6300,
      51647932522, 8102922783116,
      696593724118, 17622719123527594379⟩
    let mid : Profile := ⟨1200, 1180, 2891, 45000,
      4686848259511888, 7954318632991682158,
      669861271257975265, 29165463089198034143230947⟩
    let peel : Profile := ⟨2000, 1910, 4818, 200000,
      151319455041165026, 427910224841100232198,
      35822776713889944988, 1883428512282626707146811479⟩
    let short : Profile := ⟨30000, 29850, 72278, 630000,
      25431021005507894952548, 1075094494461463877225549792,
      91894823880257826253422960, 3722993161415461976493713182500953⟩
    let tall : Profile := ⟨36000, 34632, 86734, 72000000,
      5884355685073048938645557, 300555784714333122119177342956,
      24818523376134448554602906937, 1507950620253615405209012525469950259⟩
    let base : Body := ⟨primary.h, primary.v, primary.w + 2⟩
    let stage : Body := ⟨1150, 41, 18⟩
    let last : Body := ⟨500, 28, 12⟩
    let fixed := exceptional A k base + charge k base early + charge k stage mid
    let finish := max (charge k last short) (charge k last tall)
    let direct := 143858501739248086767430866950300111292
    let two := 2 * 25038191427481496124344453690062365408
    let total := fixed + charge k last peel + max finish (max direct two)
    [base, stage, last].all (admissible A k) = true ∧
    [primary, early, mid, peel, short, tall].all (fits A k) = true ∧
    7 * primary.h < k ∧ k < A ∧ A < n ∧ n - A + 1 = 750371825 ∧
    total ≤ p / 2 ^ 128 := by
  decide +kernel

/-- At rate 1/16, the arithmetic for the stated moments and maxima. -/
theorem sixteenth :
    let A := 214950000
    let k := n / 16
    let primary : Profile := ⟨66, 76, 211, 5156,
      12434617546, 1516630210134,
      69501616712, 0⟩
    let early : Profile := ⟨131, 150, 419, 9700,
      333611061030, 80712079724120,
      3621705576754, 72987274097793108090⟩
    let mid : Profile := ⟨1000, 1160, 3203, 80000,
      9135740772148601, 16928082390134032838,
      737107960310779500, 34750825412262374493985257⟩
    let short : Profile := ⟨12000, 14280, 38436, 384000,
      933474920925723813756, 20691043640364322529176810,
      915408292190865259571250, 36277271066407422040529797327491⟩
    let tall : Profile := ⟨12000, 13800, 38436, 3120000,
      7267250498023490649896, 161876277517063907799182610,
      6962380834942508760811250, 405399687080705463053157257879847⟩
    let base : Body := ⟨primary.h, primary.v, primary.w + 2⟩
    let stage : Body := ⟨2200, 85, 24⟩
    let last : Body := ⟨1300, 48, 12⟩
    let fixed := exceptional A k base + charge k base early + charge k stage mid
    let finish := max (charge k last short) (charge k last tall)
    let direct := 147640054996119646719374707320895870278
    let total := fixed + finish + direct
    [base, stage, last].all (admissible A k) = true ∧
    [primary, early, mid, short, tall].all (fits A k) = true ∧
    7 * primary.h < k ∧ k < A ∧ A < n ∧ n - A + 1 = 858791825 ∧
    total ≤ p / 2 ^ 128 := by
  decide +kernel

#print axioms quarter
#print axioms eighth
#print axioms sixteenth

end ProximityGap.McaVariationBudget
