/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedGradeBudget
import ArkLib.Research.ProximityGap.Frontier.FocusedMass

/-!
# Extended half-rate list certificate at 722,382,500 hits

Given the residual and geometric estimates of extended-722382.md, check
the comparisons and the 58 terminal cases. The inputs use the per-deficit
dimension differences, allowing a different cofactor for each test.
-/

set_option autoImplicit false
namespace ProximityGap.ExtendedGradeBudget
open ListTransferBudget

def gamma : Nat := 722382500 - 536870911 + 4

/-- The final grade cut uses the last exponent twice per shift. -/
structure Cut where
  minimumLast : Nat
  test : FocusedGradeBudget.Test
  deriving DecidableEq

def cut0 : Cut :=
  ⟨0, ⟨8, 37, 0, 65013206395810141480017126371992139551583147006,
    345028761997786450332025938137716244121, 95718907958176535305629775586815241482⟩⟩
def cut1 : Cut :=
  ⟨0, ⟨9, 34, 0, 65013206395810141480017126371992139551583147006,
    348226639463149146324606805111779773904, 95718907958176535305629775586815241482⟩⟩
def cut2 : Cut :=
  ⟨0, ⟨10, 31, 0, 64301142940627141760396109198130770254548152997,
    345175697353189391337281105581112374719, 104609396024440776094571683123097600000⟩⟩
def cut3 : Cut :=
  ⟨0, ⟨11, 28, 0, 307359171494423235884074162377457194402847413050,
    1639325228293604534887291354068814479592, 139117813912270834627378140436787655112⟩⟩
def cut4 : Cut :=
  ⟨0, ⟨12, 23, 0, 62823929196129554286811349656355977065186041589,
    338195113245278622951558455056656725251, 106769116759289859705024746981920312889⟩⟩
def cut5 : Cut :=
  ⟨0, ⟨13, 22, 0, 62823929196129554286811349656355977065186041589,
    322501447320377593838212690954300680947, 106769116759289859705024746981920312889⟩⟩
def cut6 : Cut :=
  ⟨0, ⟨11, 25, 19, 64066048917869559175681844746979314124226286333,
    345217364044584834386598731217626436858, 39974884372342046431679567046901760000⟩⟩
def cut7 : Cut :=
  ⟨0, ⟨11, 26, 15, 63894645937393442590239356208152043337315476905,
    344038324024859003778705968053730394687, 41585717430359245963748439981424640000⟩⟩
def cut8 : Cut :=
  ⟨0, ⟨11, 27, 7, 307359171494423235884074162377457194402847413050,
    1655531531934868984580158678603663398591, 56150301429112978194354952270512128000⟩⟩
def cut9 : Cut :=
  ⟨0, ⟨12, 22, 14, 62969205511164315216950720718972676512850917694,
    338980245182520706635864355836968972885, 44458099433460514962890609043658069334⟩⟩
def cut10 : Cut :=
  ⟨2, ⟨11, 27, 6, 307359171494423235884074162377457194402847413050,
    1653460228755413923583838839072089336418, 56150301429112978194354952270512128000⟩⟩

def degrees : List Cut := [cut0,cut1,cut2,cut3,cut4,cut5]
def tests : List Cut := degrees ++ [cut6,cut7,cut8,cut9,cut10]

def passes (c : Cut) : Bool :=
  decide (c.test.sectionCap < target ∧ gamma * c.test.mass < c.test.surplus)

theorem comparisons : tests.all passes = true ∧
    536870911 ≤ 3 * gamma ∧ 2^30 - 722382500 + 1 = 351359325 := by
  decide +kernel

def relevant (c : Cut) (q w d mu : Nat) : Prop :=
  c.minimumLast ≤ q ∧ FocusedGradeBudget.appliesTo c.test w d mu

/-- On escape, V is the cumulative dimension in successive deficit spaces,
and M the cumulative number of possible monomials after successive shifts. -/
def Cofactors (q w d mu pop : Nat) : Prop :=
  ∀ c ∈ tests, relevant c q w d mu →
    ∃ inside : Nat, inside ≤ c.test.sectionCap ∧
    (inside < pop → ∃ (blocks : Nat) (V M : Nat → Nat),
      V 0 = 0 ∧ c.test.surplus ≤ V (blocks * gamma) ∧ M blocks ≤ c.test.mass ∧
      ∀ u l : Nat, 0 < u → u ≤ blocks * gamma → l = (u + gamma - 1) / gamma →
        V u + M (l - 1) ≤ V (u - 1) + M l)

theorem excludes {q w d mu pop : Nat} (h : target ≤ pop) (hc : Cofactors q w d mu pop) :
    ∀ c ∈ tests, ¬ relevant c q w d mu := by
  intro c ht hr
  have hp : c.test.sectionCap < target ∧ gamma * c.test.mass < c.test.surplus :=
    of_decide_eq_true (List.all_eq_true.mp comparisons.1 c ht)
  obtain ⟨inside, hi, out⟩ := hc c ht hr
  obtain ⟨blocks, V, M, hz, hv, hm, hs⟩ :=
    out (Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le hp.1 h))
  exact Nat.not_le_of_lt hp.2
    (FocusedGradeBudget.massBound (by decide : 0 < gamma) hz hv hm hs)

def keep (row : Nat × Nat × Nat) : Bool :=
  degrees.all fun c => decide (¬ (c.minimumLast ≤ row.1 ∧ c.test.e = 0 ∧
    c.test.w ≤ row.2.1 ∧ c.test.d ≤ row.2.2))

def live := LadderCeiling.cases.filter keep

/-- Reuse the earlier charges on the original 55 rows. -/
def charge (q w d : Nat) : Nat :=
  if q = 1 ∧ w = 8 ∧ d = 36 then 19404912218598636550780397634560000
  else if 1 ≤ q ∧ q ≤ 2 ∧ w = 11 ∧ d = 27 then 2757673701524337802215264121855672374
  else FocusedGradeBudget.charge q w d

def valid (row : Nat × Nat × Nat) : Bool :=
  decide (charge row.1 row.2.1 row.2.2 ≤ FocusedGradeBudget.largest ∧ row.1 ≤ 2 ∧
    (row.2.1 = 12 → row.2.2 = 22))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem census : live.length = 58 ∧ live.all valid = true := by decide +kernel

theorem reduce {q w d mu : Nat} (hc : (q,w,d) ∈ LadderCeiling.cases)
    (hf : ∀ c ∈ tests, ¬ relevant c q w d mu) : (q,w,d) ∈ live := by
  apply List.mem_filter.mpr
  refine ⟨hc, List.all_eq_true.mpr ?_⟩
  intro c h
  apply decide_eq_true
  intro hit
  exact hf c (List.mem_append.mpr (Or.inl h)) ⟨hit.1, Or.inl hit.2⟩

/-- Restrictions needed in the terminal moment and signed comparisons. -/
def Grades (q w d mu retained r : Nat) : Prop :=
  (w = 11 → d = 25 → mu ≤ 93) ∧
  (w = 11 → d = 26 → mu ≤ 92) ∧
  (w = 11 → d = 27 → mu ≤ 87 ∧ (q = 2 → mu ≤ 86) ∧ retained ≤ 26) ∧
  (w = 12 → mu ≤ 79 ∧ (retained = 22 → 4 ≤ r ∧ r ≤ 6))

theorem grades {q w d mu retained r : Nat}
    (hf : ∀ c ∈ tests, ¬ relevant c q w d mu)
    (hq : q ≤ 2) (hd : w = 12 → d = 22)
    (hw : w ≤ 3 * r + q) (hg : 3 * retained + 2 * r ≤ mu) :
    Grades q w d mu retained r := by
  have cut (c : Cut) (ht : c ∈ tests) (h : w = c.test.w) (h' : d = c.test.d)
      (l : c.minimumLast ≤ q) : mu < 3 * d + c.test.e :=
    Nat.lt_of_not_ge fun he => hf c ht ⟨l, Or.inr ⟨h, h', he⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have h : mu < 3 * d + 19 := cut cut6 (by decide +kernel) x y (Nat.zero_le q)
    omega
  · intro x y
    have h : mu < 3 * d + 15 := cut cut7 (by decide +kernel) x y (Nat.zero_le q)
    omega
  · intro x y
    have h : mu < 3 * d + 7 := cut cut8 (by decide +kernel) x y (Nat.zero_le q)
    have h2 (l : q = 2) : mu < 3 * d + 6 :=
      cut cut10 (by decide +kernel) x y (show 2 ≤ q by omega)
    omega
  · intro x
    have y := hd x
    have h : mu < 3 * d + 14 := cut cut9 (by decide +kernel) x y (Nat.zero_le q)
    omega

/-- Arithmetic end of the list bound. All geometric inputs are explicit. -/
theorem budget {p total pop q w d mu retained r : Nat}
    (hp : bls ≤ p) (paidBound : total ≤ paid + pop)
    (hc : (q,w,d) ∈ LadderCeiling.cases) (cofactors : Cofactors q w d mu pop)
    (hw : w ≤ 3 * r + q) (hg : 3 * retained + 2 * r ≤ mu)
    (terminal : (q,w,d) ∈ live → Grades q w d mu retained r → pop ≤ charge q w d) :
    total ≤ p / 2^128 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr
  rw [Nat.mul_comm]
  apply Nat.le_of_not_lt
  intro bad
  have h := survivors hp bad paidBound
  have hf := excludes h cofactors
  have hl := reduce hc hf
  have hv : charge q w d ≤ FocusedGradeBudget.largest ∧ q ≤ 2 ∧ (w = 12 → d = 22) :=
    of_decide_eq_true (List.all_eq_true.mp census.2 (q,w,d) hl)
  have g := grades hf hv.2.1 hv.2.2 hw hg
  exact Nat.not_le_of_lt FocusedGradeBudget.census.2.2
    (Nat.le_trans h (Nat.le_trans (terminal hl g) hv.1))

#print axioms comparisons
#print axioms excludes
#print axioms census
#print axioms reduce
#print axioms grades
#print axioms budget

end ProximityGap.ExtendedGradeBudget
