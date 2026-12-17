/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaReservedDegree

/-! # Half-rate costs with partial restoration

Verify the primary and twenty auxiliary dimension tests from their
population data. Check the terminal allocation with separate rounding
on the residual index. Population counts and geometric estimates are
inputs, as detailed in mca-partial-restoration.md. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace ProximityGap.McaPartialBudget
open McaReservedDegree (k n bls Triple)

def A : ℕ := 728885000
def γ := A - (k - 1)

/-- Each tuple gives the population, first moment and local image bound. -/
def space0 : Triple :=
  (109385557891051419, 348326974059009400788, 121965074486138941805)

def space1 : Triple :=
  (968430287375625577, 3120234152613095916216, 1057115475596687994165)

def space2 : Triple :=
  (850063684485171419, 2722827676368465640788, 936290107963166221805)

def space3 : Triple :=
  (1818642773108251419, 5827943979388523800788, 2001176690202355741805)

def space4 : Triple :=
  (565187481948971419, 1809558175480213240788, 623088172010463421805)

def space5 : Triple :=
  (7370355279327174125, 47124144545030459497220, 16301560981070814711118)

def check (x : Triple) (m μ loss : ℕ) : Bool :=
  let (N, J, R) := x
  decide ((k - 1) * J + n * R + γ * ((μ - 1) * N + loss) < m * A * N)

def tests : List Bool :=
  [check space0 4000 12 3749592253400741554,
   check space1 4000 6 63292173941948693624,
   check space2 4000 5 54617498064385786249,
   check space3 4000 1 128744614287258526307,
   check space2 4000 12 48777275604149838960,
   check space2 4000 34 30465629113653903741,
   check space4 4000 46 12411007289694828044,
   check space5 8000 89 253579869242859409421,
   check space5 8000 98 186620297688277107860,
   check space5 8000 101 161648986330395371704,
   check space5 8000 103 150158883474937449468,
   check space5 8000 104 142470183886090028975,
   check space5 8000 107 120097725222743759295,
   check space5 8000 121 20327351326792490503,
   check space5 8000 105 135513399641724073133,
   check space5 8000 108 115226706856524785018,
   check space5 8000 121 18411387413192332232,
   check space5 8000 106 131155896602051918294,
   check space5 8000 108 112121185345226574874,
   check space5 8000 121 17224841261857761269]

theorem dimensions :
    116 * A * 5904837450 =
      (k - 1) * 546112619096 + n * 191913814944 + 34558782465688 ∧
    (116 * A - 1) / (k - 1) = 157 ∧ (4000 * A - 1) / (k - 1) = 5430 ∧
    (8000 * A - 1) / (k - 1) = 10861 ∧ tests.length = 20 ∧ tests.all id = true := by
  decide

/-- Endpoints and largest pre-terminal ceiling in each range and height class. -/
def ranges : List Triple :=
  [(0, 0, 126456933169449012730400845907611245877),
   (34, 45, 123976655553357468053081748429326359894),
   (46, 52, 129837559636552220156817588804475170697),
   (53, 56, 135866919908621510386816496958880003261),
   (57, 59, 141317728920500663136945040781770718852),
   (60, 62, 122270792552693842540303047078319481757),
   (60, 62, 129522334261802826848318481925763285612),
   (60, 62, 136088290901777357217530103185362153312),
   (63, 64, 124456332602690352094852266488858484856),
   (63, 64, 132149003344274481431421021050797688163),
   (63, 64, 140433690015371590651215682940850667161),
   (65, 67, 128914818662958523394521205291397619232),
   (65, 67, 139780925794068821158313376102501965733),
   (65, 67, 147426354696257017504130618134777592684)]

def base (e : ℕ) := (if e ≤ 62 then 141317729 else 147426355) * 10 ^ 30

theorem prefix_caps :
    ranges.all (fun r => decide (r.1 ≤ r.2.1 ∧ r.2.1 ≤ 67 ∧
      r.2.2 ≤ base r.1 ∧ r.2.2 ≤ base r.2.1)) = true := by decide

def reserve : ℕ := 1237673240533611102117169693745037253

def fees : List (ℕ × ℕ) :=
  [(0, 0),
   (3, 111499428131957400178114529048885958),
   (3, 637843686694509072102849961792601760),
   (4, 444174257757705828120240101785388358),
   (4, 1028381100766104618547986636884161350),
   (4, 1742983051713461670411776821848261120),
   (5, 5876603832927089738402065317642010758),
   (5, 14165966369723556033622037301075275400),
   (5, 5640948705378371650117559708823743400),
   (6, 3685466383549953054443095493313036557),
   (6, 18365947143090220117496335275258464921),
   (6, 13267005539193594234729149911963460798),
   (7, 12877474131968372500061855457484898559),
   (8, 13611284259822195247525622354431416657)]

def bonus (e : ℕ) := if e ≤ 62 then 10939908 * 10 ^ 30 else 0

theorem fees_checked :
    fees.all (fun x => fees.all fun y => decide
      ((x.1 + y.1 ≤ 8 → x.2 + y.2 ≤ (x.1 + y.1) * reserve + bonus 0) ∧
       (x.1 + y.1 ≤ 4 → x.2 + y.2 ≤ (x.1 + y.1) * reserve))) = true := by decide

theorem fee_bound {e : ℕ} {x y : ℕ × ℕ} (hx : x ∈ fees) (hy : y ∈ fees)
    (hw : x.1 + y.1 ≤ 8) (he : e + x.1 + y.1 ≤ 67) :
    x.2 + y.2 ≤ (x.1 + y.1) * reserve + bonus e := by
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fees_checked x hx) y hy)
  by_cases hl : e ≤ 62
  · rw [show bonus e = bonus 0 by simp [bonus, hl]]
    exact h.1 hw
  · exact (h.2 (by omega)).trans (Nat.le_add_right _ _)

theorem limits :
    2 ^ 128 * (base 0 + bonus 0) < bls ∧ 2 ^ 128 * (base 63 + bonus 63) < bls ∧
    n + 1 - A = 344856825 := by decide

/-- Given the pre-terminal charge and the reserved indices, conclude
the strict comparison with the sponsor prime. -/
theorem tolerance {e p labels : ℕ} {x y : ℕ × ℕ} (hp : bls ≤ p)
    (hx : x ∈ fees) (hy : y ∈ fees) (hw : x.1 + y.1 ≤ 8) (he : e + x.1 + y.1 ≤ 67)
    (h : labels + (x.1 + y.1) * reserve ≤ base e + (x.2 + y.2)) :
    2 ^ 128 * labels < p := by
  have hf := fee_bound hx hy hw he
  have hl : labels ≤ base e + bonus e := by omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) (lt_of_lt_of_le ?_ hp)
  by_cases hsmall : e ≤ 62
  · simpa only [base, bonus, hsmall, Nat.zero_le, ↓reduceIte] using limits.1
  · simpa only [base, bonus, hsmall, show ¬63 ≤ (62 : ℕ) by decide, ↓reduceIte]
      using limits.2.1

end ProximityGap.McaPartialBudget
