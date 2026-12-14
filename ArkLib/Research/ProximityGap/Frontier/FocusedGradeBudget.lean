/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LadderCeiling
import ArkLib.Research.ProximityGap.Frontier.ListTransferBudget

/-! # Focused grade comparisons at 722,394,512 agreements

The inputs from focused-grades.md are the residual decomposition, cofactor
section and shifted mass bounds, criticality on escape, a monomial attaining
the retained degree, and the terminal section counts. This file checks the
numerical contradictions and their coverage, conditional on those inputs.
-/
set_option autoImplicit false
namespace ProximityGap.FocusedGradeBudget

open ListTransferBudget

def gamma : Nat := 722394512 - 536870911 + 4

structure Test where
  w : Nat
  d : Nat
  e : Nat
  surplus : Nat
  mass : Nat
  sectionCap : Nat
  deriving DecidableEq

def t0 : Test :=
  ⟨8, 36, 0, 12086187736557337948260944734100449218,
    65095354039389491735129156451, 2281382651507136114318323071081943192⟩
def t1 : Test :=
  ⟨9, 34, 0, 12086187736557337948260944734100449218,
    64466781755840806413466287183, 2281382651507136114318323071081943192⟩
def t2 : Test :=
  ⟨10, 31, 0, 12086187736557337948260944734100449218,
    64547949261847907335094959462, 2499629361872277051228758387089510400⟩
def t3 : Test :=
  ⟨11, 27, 0, 12086187736557337948260944734100449218,
    65018044395387362901933701426, 2562709726728940438234032583755752335⟩
def t4 : Test :=
  ⟨12, 23, 0, 12086187736557337948260944734100449218,
    64677491981933594765877187341, 2562709726728940438234032583755752335⟩
def t5 : Test :=
  ⟨13, 22, 0, 12086187736557337948260944734100449218,
    61676111369813736310451256279, 2562709726728940438234032583755752335⟩
def t6 : Test :=
  ⟨11, 24, 22, 64498616991894365369449440741300429536024917605,
    346332560189163889415806178776929849246, 38336123374553810471148578733424640000⟩
def t7 : Test :=
  ⟨11, 25, 18, 64472392152096982606671314048279306860386286333,
    346463710148898007214487870126394589409, 39974884372342046431679567046901760000⟩
def t8 : Test :=
  ⟨11, 26, 12, 75767610939259760093403485033894059492798289172903,
    408398623702975275471592783856841540284602, 135153440317941844588525878261245607936⟩
def t9 : Test :=
  ⟨12, 22, 8, 74596571972625079144961322152196419094244743859827,
    402084248443352228290557146481378928358267, 144455397703840668965442258159011652950⟩

def degrees : List Test := [t0, t1, t2, t3, t4, t5]
def tests : List Test := degrees ++ [t6, t7, t8, t9]

def passes (t : Test) : Bool := decide (t.sectionCap < target ∧ gamma * t.mass < t.surplus)

theorem comparisons : tests.all passes = true ∧ 55 * gamma = 19 * 536870911 + 3250966 ∧
    536870911 ≤ 3 * gamma ∧ 2^30 - 722394512 + 1 = 351347313 := by decide +kernel

def appliesTo (t : Test) (w d mu : Nat) : Prop :=
  (t.e = 0 ∧ t.w ≤ w ∧ t.d ≤ d) ∨ (w = t.w ∧ d = t.d ∧ 3 * d + t.e ≤ mu)

/-- The inside count and shifted mass can depend on the chosen test. -/
def Cofactors (w d mu pop : Nat) : Prop :=
  ∀ t ∈ tests, appliesTo t w d mu →
    ∃ inside mass : Nat, inside ≤ t.sectionCap ∧ mass ≤ t.mass ∧
      (inside < pop → t.surplus ≤ gamma * mass)

theorem excludes {w d mu pop : Nat} (h : target ≤ pop) (hc : Cofactors w d mu pop) :
    ∀ t ∈ tests, ¬ appliesTo t w d mu := by
  intro t ht ha
  obtain ⟨inside, mass, hi, hm, crit⟩ := hc t ht ha
  have hp : t.sectionCap < target ∧ gamma * t.mass < t.surplus :=
    of_decide_eq_true (List.all_eq_true.mp comparisons.1 t ht)
  have esc := Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le hp.1 h)
  exact Nat.not_le_of_lt hp.2 (Nat.le_trans (crit esc) (Nat.mul_le_mul_left gamma hm))

def keep (c : Nat × Nat × Nat) : Bool :=
  degrees.all fun t => decide (¬ (t.e = 0 ∧ t.w ≤ c.2.1 ∧ t.d ≤ c.2.2))

def live := LadderCeiling.cases.filter keep

def largest : Nat := 7757159263955670273527207422825267248

/-- The fallback equals the target so the coverage check rejects missing rows. -/
def charge (q w d : Nat) : Nat :=
  if q = 1 ∧ w = 8 ∧ 21 ≤ d ∧ d ≤ 35 then 182568899566693091476070331610453347
  else if q = 1 ∧ w = 9 ∧ d = 24 then largest
  else if q = 1 ∧ w = 9 ∧ 25 ≤ d ∧ d ≤ 33 then 91206750957855077202252978487910400
  else if q = 1 ∧ w = 10 ∧ 22 ≤ d ∧ d ≤ 25 then 3483333523781768938314996249002120584
  else if q = 2 ∧ w = 10 ∧ 22 ≤ d ∧ d ≤ 25 then 6966667047563537876629992498004241117
  else if q = 1 ∧ w = 10 ∧ 26 ≤ d ∧ d ≤ 30 then 110224504993219313308713841701068800
  else if q = 2 ∧ w = 10 ∧ 26 ≤ d ∧ d ≤ 30 then 220449009986438626617427683402137600
  else if 1 ≤ q ∧ q ≤ 2 ∧ w = 11 ∧ 22 ≤ d ∧ d ≤ 26 then 2652512529845211356183108136625766452
  else if 1 ≤ q ∧ q ≤ 2 ∧ w = 12 ∧ d = 22 then 2843267528633303010229784037129453612
  else target

def valid (c : Nat × Nat × Nat) : Bool :=
  decide (charge c.1 c.2.1 c.2.2 ≤ largest ∧ c.1 ≤ 2 ∧ (c.2.1 = 12 → c.2.2 = 22))

set_option maxRecDepth 10000 in
theorem census : live.length = 55 ∧ live.all valid = true ∧ largest < target := by
  decide +kernel

theorem reduce {q w d mu : Nat} (hc : (q,w,d) ∈ LadderCeiling.cases)
    (hf : ∀ t ∈ tests, ¬ appliesTo t w d mu) : (q,w,d) ∈ live := by
  apply List.mem_filter.mpr
  refine ⟨hc, List.all_eq_true.mpr ?_⟩
  intro t ht
  apply decide_eq_true
  intro h
  exact hf t (List.mem_append.mpr (Or.inl ht)) (Or.inl h)

def Grades (w d mu retained : Nat) : Prop :=
  (w = 11 → d = 24 → mu ≤ 93) ∧ (w = 11 → d = 25 → mu ≤ 92) ∧
  (w = 11 → d = 26 → mu ≤ 89) ∧ (w = 12 → mu ≤ 73 ∧ retained ≤ 21)

theorem grades {q w d mu retained i j a b : Nat}
    (hf : ∀ t ∈ tests, ¬ appliesTo t w d mu)
    (hq : q ≤ 2) (hd : w = 12 → d = 22)
    (hw : w = i + 2*j + 3*a + 4*b) (hb : b ≤ q)
    (hg : 3 * retained + 2 * (i+j+a+b) ≤ mu) : Grades w d mu retained := by
  have cut (t : Test) (ht : t ∈ tests) (h : w = t.w) (h' : d = t.d) :
      mu < 3 * d + t.e :=
    Nat.lt_of_not_ge fun he => hf t ht (Or.inr ⟨h, h', he⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have h : mu < 3 * d + 22 := cut t6 (by decide +kernel) x y
    omega
  · intro x y
    have h : mu < 3 * d + 18 := cut t7 (by decide +kernel) x y
    omega
  · intro x y
    have h : mu < 3 * d + 12 := cut t8 (by decide +kernel) x y
    omega
  · intro x
    have y := hd x
    have h : mu < 3 * d + 8 := cut t9 (by decide +kernel) x y
    omega

theorem budget {p total pop q w d mu retained i j a b : Nat}
    (hp : bls ≤ p) (paidBound : total ≤ paid + pop)
    (hc : (q,w,d) ∈ LadderCeiling.cases)
    (cofactors : Cofactors w d mu pop)
    (hw : w = i + 2*j + 3*a + 4*b) (hb : b ≤ q)
    (hg : 3 * retained + 2 * (i+j+a+b) ≤ mu)
    (terminal : (q,w,d) ∈ live → Grades w d mu retained → pop ≤ charge q w d) :
    total ≤ p / 2^128 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr
  rw [Nat.mul_comm]
  apply Nat.le_of_not_lt
  intro bad
  have h := survivors hp bad paidBound
  have hf := excludes h cofactors
  have hl := reduce hc hf
  have hv : charge q w d ≤ largest ∧ q ≤ 2 ∧ (w = 12 → d = 22) :=
    of_decide_eq_true (List.all_eq_true.mp census.2.1 (q,w,d) hl)
  have g := grades hf hv.2.1 hv.2.2 hw hb hg
  exact Nat.not_le_of_lt census.2.2 (Nat.le_trans h (Nat.le_trans (terminal hl g) hv.1))

#print axioms comparisons
#print axioms census
#print axioms grades
#print axioms budget

end ProximityGap.FocusedGradeBudget
