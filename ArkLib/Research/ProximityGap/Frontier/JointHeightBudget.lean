/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedGradeBudget
import ArkLib.Research.ProximityGap.Frontier.FocusedMass
import Mathlib.Tactic.Ring

/-!
# Combining height and grade at 722,350,000 half-rate hits

An excess lower bound that depends on the grade improves the slope in
the height cutoff. This checks the height implication and the numerical
part of combined-722350.md under geometric hypotheses.
-/

set_option autoImplicit false
namespace ProximityGap.JointHeightBudget

open ListTransferBudget

/-- At deficit j the power l need only satisfy (l−1)g < j. -/
theorem height {D g a b d e t j l base : Nat} (hD : 0 < D)
    (hab : a * D ≤ b * (g + e))
    (h : D*t + j + l*(d*D + e) ≤ base) (hl : l*g < j + g) :
    b*t + (b*d+a)*l ≤ b*(base+g) / D := by
  apply (Nat.le_div_iff_mul_le hD).mpr
  calc
    _ = b*(D*t + l*(d*D)) + l*(a*D) := by ring
    _ ≤ b*(D*t + l*(d*D)) + l*(b*(g+e)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left l hab) _
    _ = b*(D*t + l*(d*D+e) + l*g) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

def D : Nat := 536870911

/-- An excess of at least share/15 times D is tested jointly with grade. -/
structure Cut where
  marks : Nat
  w : Nat
  d : Nat
  grade : Nat
  share : Nat
  a : Nat
  b : Nat
  surplus : Nat
  mass : Nat
  sectionCap : Nat
  deriving DecidableEq

def Cut.g (c : Cut) : Nat := c.marks - D + 4

def passes (c : Cut) : Bool :=
  decide (0 < c.g ∧ c.marks ≤ 722350000 ∧ 0 < c.b ∧
    15 * (c.a * D) ≤ c.b * (15*c.g + c.share*D) ∧
    c.sectionCap < target ∧ c.g * c.mass < c.surplus)

def t0 : Cut :=
  ⟨722350000, 8, 38, 0, 0, 1, 3, 63900420984827444116605494591672913801583147006,
    338934597668627255576712410263585425738, 82795807578296397913405451874495146667⟩
def t1 : Cut :=
  ⟨722350000, 9, 35, 0, 0, 1, 3, 63900420984827444116605494591672913801583147006,
    342297556400126216376224454880961883850, 95718907958176535305629775586815241482⟩
def t2 : Cut :=
  ⟨722350000, 10, 32, 0, 0, 1, 3, 63199193228751318479799043282663759604548152997,
    339686415554288569859892033933149897560, 104609396024440776094571683123097600000⟩
def t3 : Cut :=
  ⟨722350000, 11, 29, 0, 0, 1, 3, 302083282058711675996631489045810252072847413050,
    1615840313614175866711812615123351525711, 135716351763242027709850028243660800000⟩
def t4 : Cut :=
  ⟨722350000, 12, 25, 0, 0, 1, 3, 61743253946993060365327273446904750765186041589,
    329958511840794863812223706883791927986, 106769116759289859705024746981920312889⟩
def t5 : Cut :=
  ⟨722350000, 13, 22, 0, 0, 1, 3, 61743253946993060365327273446904750765186041589,
    322483063704951163478213255645594162948, 106769116759289859705024746981920312889⟩
def t6 : Cut :=
  ⟨722350000, 12, 24, 79, 0, 1, 3, 61743253946993060365327273446904750765186041589,
    332845368521529085942933572680314250240, 48631883850180354205020772940394040889⟩
def t7 : Cut :=
  ⟨722350000, 11, 26, 98, 0, 1, 3, 62798539504580617918507135751075167587315476905,
    338368596011907347817073102735833958292, 41585717430359245963748439981424640000⟩
def t8 : Cut :=
  ⟨722350000, 11, 26, 96, 25, 2, 1, 62798539504580617918507135751075167587315476905,
    337651994547559260783807649353075814765, 41585717430359245963748439981424640000⟩
def t9 : Cut :=
  ⟨722346876, 11, 27, 97, 0, 1, 3, 63073276368963646529990887503401811738401595175,
    340061550150159857779545620792657585606, 43297655869568184513286316379495464960⟩
def t10 : Cut :=
  ⟨722346876, 11, 27, 96, 8, 6, 7, 63023353092814165578531864369623127716638227620,
    339758916399308451426647077663755823012, 43288829709669211300678005849233293312⟩
def t11 : Cut :=
  ⟨722350000, 11, 28, 93, 0, 1, 3, 302083282058711675996631489045810252072847413050,
    1628431071806935909713199613329934844664, 58291022578424257196234280294023168000⟩

def degrees := [t0,t1,t2,t3,t4,t5]
def tests := degrees ++ [t6,t7,t8,t9,t10,t11]

theorem comparisons : tests.all passes = true ∧ 2^30 - 722350000 + 1 = 351391825 := by
  decide +kernel

def relevant (c : Cut) (w d mu e : Nat) : Prop :=
  (c.grade = 0 ∧ c.w ≤ w ∧ c.d ≤ d) ∨
  (w = c.w ∧ d = c.d ∧ c.grade ≤ mu ∧ c.share*D ≤ 15*e)

theorem slope (c : Cut) (ht : c ∈ tests) {e : Nat} (he : c.share*D ≤ 15*e) :
    c.a * D ≤ c.b * (c.g + e) := by
  have hx := List.all_eq_true.mp comparisons.1 c ht
  unfold passes at hx
  have hp := of_decide_eq_true hx
  have bound : 15 * (c.a * D) ≤ 15 * (c.b * (c.g + e)) := by
    calc
      _ ≤ c.b * (15*c.g + c.share*D) := hp.2.2.2.1
      _ ≤ c.b * (15*c.g + 15*e) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)
      _ = _ := by ring
  omega

/-- Every comparison may select a separate trajectory off its cofactor. -/
def Cofactors (w d mu e pop : Nat) : Prop :=
  ∀ c ∈ tests, relevant c w d mu e →
    ∃ inside : Nat, inside ≤ c.sectionCap ∧
    (inside < pop → ∃ (blocks : Nat) (V M : Nat → Nat),
      V 0 = 0 ∧ c.surplus ≤ V (blocks * c.g) ∧ M blocks ≤ c.mass ∧
      ∀ u l : Nat, 0 < u → u ≤ blocks * c.g → l = (u + c.g - 1) / c.g →
        V u + M (l - 1) ≤ V (u - 1) + M l)

theorem excludes {w d mu e pop : Nat} (h : target ≤ pop) (cof : Cofactors w d mu e pop) :
    ∀ c ∈ tests, ¬ relevant c w d mu e := by
  intro c ht hr
  have hp := List.all_eq_true.mp comparisons.1 c ht
  unfold passes at hp
  obtain ⟨hg, _, _, _, hcap, hmass⟩ := of_decide_eq_true hp
  obtain ⟨inside, hi, out⟩ := cof c ht hr
  obtain ⟨blocks, V, M, hz, hv, hm, hs⟩ :=
    out (Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le hcap h))
  exact Nat.not_le_of_lt hmass (FocusedGradeBudget.massBound hg hz hv hm hs)

def keep (row : Nat × Nat × Nat) : Bool :=
  degrees.all fun c => decide (¬ (c.grade = 0 ∧ c.w ≤ row.2.1 ∧ c.d ≤ row.2.2))

def live := LadderCeiling.cases.filter keep

theorem reduce {q w d mu e : Nat} (hc : (q,w,d) ∈ LadderCeiling.cases)
    (hf : ∀ c ∈ tests, ¬ relevant c w d mu e) : (q,w,d) ∈ live := by
  apply List.mem_filter.mpr
  refine ⟨hc, List.all_eq_true.mpr ?_⟩
  intro c h
  apply decide_eq_true
  exact fun hit => hf c (List.mem_append.mpr (Or.inl h)) (Or.inl hit)

def Grades (w d mu e : Nat) : Prop :=
  (w = 12 → d = 24 → mu ≤ 78) ∧
  (w = 11 → d = 26 → mu ≤ 97 ∧ (96 ≤ mu → 3*e < 5*D)) ∧
  (w = 11 → d = 27 → mu ≤ 96 ∧ (96 ≤ mu → 15*e < 8*D)) ∧
  (w = 11 → d = 28 → mu ≤ 92)

theorem grades {w d mu e : Nat} (hf : ∀ c ∈ tests, ¬ relevant c w d mu e) :
    Grades w d mu e := by
  have cut (c : Cut) (ht : c ∈ tests) (h : w = c.w) (h' : d = c.d)
      (hm : c.grade ≤ mu) : 15*e < c.share*D :=
    Nat.lt_of_not_ge fun he => hf c ht (Or.inr ⟨h, h', hm, he⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have h : 79 ≤ mu → 15*e < 0*D := cut t6 (by decide +kernel) x y
    omega
  · intro x y
    have h : 98 ≤ mu → 15*e < 0*D := cut t7 (by decide +kernel) x y
    have l : 96 ≤ mu → 15*e < 25*D := cut t8 (by decide +kernel) x y
    omega
  · intro x y
    have h : 97 ≤ mu → 15*e < 0*D := cut t9 (by decide +kernel) x y
    have l : 96 ≤ mu → 15*e < 8*D := cut t10 (by decide +kernel) x y
    omega
  · intro x y
    have h : 93 ≤ mu → 15*e < 0*D := cut t11 (by decide +kernel) x y
    omega

/-- Terminal population envelopes after the joint tests. -/
def charge (q w d : Nat) : Nat :=
  if q = 1 ∧ w = 8 ∧ 21 ≤ d ∧ d ≤ 37 then 273853349350039637214105497415680011
  else if q = 1 ∧ w = 9 ∧ 24 ≤ d ∧ d ≤ 34 then FocusedGradeBudget.largest
  else if w = 10 ∧ 22 ≤ d ∧ d ≤ 31 then 6966667047563537876629992498004241117
  else if w = 11 ∧ 22 ≤ d ∧ d ≤ 25 then 1273675679083042455075476075697930290
  else if w = 11 ∧ d = 26 then 2652512529845211356183108136625766452
  else if w = 11 ∧ d = 27 then 2757673701524337802215264121855672374
  else if w = 11 ∧ d = 28 then 2862834873203464248247420107085578296
  else if w = 12 ∧ 22 ≤ d ∧ d ≤ 23 then 1491186140998611539619884933396343513
  else if w = 12 ∧ d = 24 then 3112045202298378966894069133947000198
  else target

def valid (row : Nat × Nat × Nat) : Bool :=
  decide (charge row.1 row.2.1 row.2.2 < target ∧ 1 ≤ row.1 ∧ row.1 ≤ 2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem census : live.length = 68 ∧ live.all valid = true := by decide +kernel

/-- The population bound still requires the geometric estimates. -/
theorem budget {p total pop q w d mu e : Nat}
    (hp : bls ≤ p) (paidBound : total ≤ paid + pop)
    (hc : (q,w,d) ∈ LadderCeiling.cases) (cof : Cofactors w d mu e pop)
    (terminal : (q,w,d) ∈ live → 1 ≤ q → q ≤ 2 → Grades w d mu e → pop ≤ charge q w d) :
    total ≤ p / 2^128 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr
  rw [Nat.mul_comm]
  apply Nat.le_of_not_lt
  intro bad
  have h := survivors hp bad paidBound
  have hf := excludes h cof
  have hl := reduce hc hf
  have hv : charge q w d < target ∧ 1 ≤ q ∧ q ≤ 2 :=
    of_decide_eq_true (List.all_eq_true.mp census.2 (q,w,d) hl)
  exact Nat.not_le_of_lt hv.1 (Nat.le_trans h (terminal hl hv.2.1 hv.2.2 (grades hf)))

#print axioms height
#print axioms comparisons
#print axioms slope
#print axioms excludes
#print axioms reduce
#print axioms grades
#print axioms census
#print axioms budget

end ProximityGap.JointHeightBudget
