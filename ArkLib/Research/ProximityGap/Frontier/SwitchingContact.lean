/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Coefficient detection in the free forward chart

After setting the higher jets to zero, write the equation as a polynomial in
the first derivative with coefficients `B i` in the site and ordinate. A
coefficient in the shifted equation isolates the leading ordinate term of
`B w`. Charge its exceptional sites directly to the excess parameter.

The signed quotient, the rank computations supplying the tables and the
remaining case reductions are separate inputs in `switching-contact.md`.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.SwitchingContact

open Polynomial Finset

/-- A term of weight at most `w` attaining grade `2*d+w` must have
the full derivative weight in slot one. -/
theorem top_grade (d w y i j k l : ℕ)
    (ht : y + i + j + k + l ≤ d)
    (hw : i + 2 * j + 3 * k + 4 * l ≤ w)
    (hg : 2 * (y + i + j + k + l) + i + j + k + l = 2 * d + w) :
    y + w = d ∧ i = w ∧ j = 0 ∧ k = 0 ∧ l = 0 := by omega

variable {K : Type*} [Field K]

/-- The remaining two indeterminates are `T` (inner) and `U` (outer).
This evaluates `B i` at `(x+T,y+TU)` before multiplication by `U^i`. -/
def chart (B : ℕ → K[X][X]) (w : ℕ) (x y : K) : K[X][X] :=
  ∑ i ∈ range (w + 1),
    (((taylor (C y) (B i)).map (taylorAlgHom x)).comp (C X * X)) * X ^ i

/-- No term of lower first-derivative degree can cancel this coefficient. -/
theorem isolate (B : ℕ → K[X][X]) (w : ℕ) (x y : K) :
    ((chart B w x y).coeff ((B w).natDegree + w)).coeff (B w).natDegree =
      (B w).leadingCoeff.eval x := by
  rw [chart, finsetSum_coeff, finsetSum_coeff, sum_eq_single w]
  · rw [coeff_mul_X_pow, comp_C_mul_X_coeff, coeff_mul_X_pow', ite_eq_left le_rfl,
      Nat.sub_self, coeff_map, coeff_taylor_natDegree]
    exact taylor_coeff_zero _ _
  · intro i hi hne
    rw [mem_range] at hi
    rw [coeff_mul_X_pow', ite_eq_left (by omega), comp_C_mul_X_coeff, coeff_mul_X_pow',
      ite_eq_right (by omega)]
  · simp

/-- Contact `g` of the original equation implies the same vanishing
through order `g-1` after specializing the higher forward variables to zero. -/
def Vanishes (B : ℕ → K[X][X]) (w : ℕ) (x y : K) (g : ℕ) : Prop :=
  ∀ j < g, ∀ r, ((chart B w x y).coeff r).coeff j = 0

/-- If the leading coefficient has degree at most `h+e`, the entire grid
except at most `h+e` sites pays at least `price`. -/
theorem charge (B : ℕ → K[X][X]) (w h e price : ℕ) (grid : Finset K)
    (y : K → K) (g loss : K → ℕ) (hne : B w ≠ 0)
    (hdeg : (B w).leadingCoeff.natDegree ≤ h + e)
    (hvan : ∀ a ∈ grid, Vanishes B w a (y a) (g a))
    (hcost : ∀ a ∈ grid, g a ≤ (B w).natDegree → price ≤ loss a) :
    price * grid.card ≤ price * (h + e) + ∑ a ∈ grid, loss a := by
  let good := grid.filter fun a => g a ≤ (B w).natDegree
  let bad := grid.filter fun a => ¬g a ≤ (B w).natDegree
  have hcount : bad.card ≤ h + e := by
    apply le_trans _ hdeg
    apply card_le_degree_of_subset_roots
    intro a ha
    change a ∈ bad at ha
    obtain ⟨hag, hag'⟩ := mem_filter.mp ha
    rw [mem_roots (leadingCoeff_ne_zero.mpr hne), IsRoot.def, ← isolate B w a (y a)]
    exact hvan a hag _ (lt_of_not_ge hag') _
  have hpay : price * good.card ≤ ∑ a ∈ grid, loss a := by
    calc
      _ = ∑ _a ∈ good, price := by simp [mul_comm]
      _ ≤ ∑ a ∈ good, loss a := sum_le_sum fun a ha =>
        hcost a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have hsplit : good.card + bad.card = grid.card := card_filter_add_card_filter_not _
  conv_lhs => rw [← hsplit, add_comm, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hcount) hpay

/-- Per-site savings from the ungraded degree-22 support. -/
def loss22 : Fin 31 → ℕ :=
  ![734416509783510596377, 664509274666787291684, 596523441116301405448,
    530752693719256867673, 467490702540797423824, 407029890936029943962,
    349660160068955379649, 295667854271242260381, 245334817147491457397,
    198937464450316786316, 156745871495765584050, 119022881632200546340,
    86023418299660080838, 57993932323548371163, 35169866274142344781,
    17771252098767245388, 5997974473365382450, 25260869615286860, 0,
    6037971133222108901, 18221959416716736835, 36600748135298596957,
    61188987799992638604, 91967939570141144468, 128886993773447490914,
    171839104824654320993, 220679851232091594412, 275258047666839024453,
    335398800648638582455, 400906916945395375894, 471570649156893542098]

/-- Per-site savings at degree 23 and grade 54. -/
def loss23 : Fin 32 → ℕ :=
  ![116360148162509150451449, 105774797871502016186625, 95380694938985614676599,
    85231054600585153053187, 75380693814018144419810, 65886038408739539222073,
    56804790194694504031215, 48195303108243907879962, 40115747988892070656208,
    32623288269840288129353, 25773445399491951396308, 19619660226816475387034,
    14213034878447924478000, 9602296734811962524361, 5833817981061917833629,
    2951237638771699699076, 994790329288185824475, 599500447666675563, 0,
    1018993961469810728635, 3077855440333994091338, 6182220310544293755162,
    10328037219668242575876, 15513205729299270460276, 21731281192400935308129,
    28971615501577298658050, 37214842154291385468743, 46435851667890096996949,
    56609472595603163075580, 67707029414840256838870, 79696940618906110955625,
    92545109389542836112463]

theorem low22 (g : Fin 31) (hg : g.val ≤ 13) : 18518201089972786080 ≤ loss22 g := by
  fin_cases g <;> norm_num [loss22] at *

theorem low23 (g : Fin 32) (hg : g.val ≤ 15) : 1388166807303772350929 ≤ loss23 g := by
  fin_cases g <;> norm_num [loss23] at *

/-- The degree-22 correction pays the entire raw deficit and the displayed margin. -/
theorem signed22 (B : ℕ → K[X][X]) (grid : Finset K) (y : K → K) (g : K → Fin 31)
    (e : ℕ) (hn : grid.card = 2 ^ 30) (hj : (B 8).natDegree = 13)
    (hdeg : (B 8).leadingCoeff.natDegree ≤ 536870911 + e)
    (hvan : ∀ a ∈ grid, Vanishes B 8 a (y a) (g a).val) :
    9818824897561953624662281167 + 123058628729331183261009873 ≤
      18518201089972786080 * e + ∑ a ∈ grid, loss22 (g a) := by
  have hne : B 8 ≠ 0 := by
    intro hz
    simp [hz] at hj
  have h := charge B 8 536870911 e 18518201089972786080 grid y (fun a => (g a).val)
    (fun a => loss22 (g a)) hne hdeg hvan fun a _ ha => low22 _ (by omega)
  rw [hn] at h
  omega

/-- The same calculation at degree 23 has no extra allowance for discarded groups. -/
theorem signed23 (B : ℕ → K[X][X]) (grid : Finset K) (y : K → K) (g : K → Fin 32)
    (e : ℕ) (hn : grid.card = 2 ^ 30) (hj : (B 8).natDegree = 15)
    (hdeg : (B 8).leadingCoeff.natDegree ≤ e)
    (hvan : ∀ a ∈ grid, Vanishes B 8 a (y a) (g a).val) :
    38882211129657403894637301535 + 1451650548560951642272635252961 ≤
      1388166807303772350929 * e + ∑ a ∈ grid, loss23 (g a) := by
  have hne : B 8 ≠ 0 := by
    intro hz
    simp [hz] at hj
  have h := charge B 8 0 e 1388166807303772350929 grid y (fun a => (g a).val)
    (fun a => loss23 (g a)) hne (by simpa using hdeg) hvan fun a _ ha => low23 _ (by omega)
  rw [hn] at h
  omega

/-- Savings at the twenty contacts below the maximizing contact, last degree one. -/
def linear : Fin 20 → ℕ :=
  ![116819840093822986331699, 107499129282325108621950, 98347715675321218829144,
    89396277653136667396751, 80676229836423946334955, 72219712666987169377649,
    64059653050414103060360, 56229807898220325274650, 48764731856897585602915,
    41699653841405370682933, 35070269087886999269910, 28912319292058469042042,
    23260953349217465841506, 18150160666764576822584, 13612345842308720018064,
    9678119874758217815852, 6376267279767413384175, 3733712243746171977457,
    1775393713767274136547, 524045068427032270066]

/-- Savings at the twenty contacts below the maximizing contact, last degree two. -/
def quadratic : Fin 20 → ℕ :=
  ![364494297089808209157264046, 335414094084674869257364661, 306863737414136571872010456,
    278938672460107785781154308, 251736606616523658232961701, 225357484567227132239642029,
    199903689358792241563263521, 175480190035257298436861970, 152194451865484838151512574,
    130156056284554069142150801, 109476055790366342078875640, 90265676794878856288664579,
    72634336956593522583909497, 56687883623753059699070110, 42527277882044860785910431,
    30247942297312049209393260, 19939646714539616984670192, 11686389996546362131337317,
    5565990857738433696550640, 1649381413487842533970267]

/-- A price valid below contact 20 suffices, since other losses are nonnegative. -/
theorem signed26 {ι : Type*} (grid marks : Finset ι) (g loss : ι → ℕ)
    (e price excess : ℕ) (table : Fin 20 → ℕ) (hsub : marks ⊆ grid)
    (hn : marks.card = 722281948)
    (hs : ∑ a ∈ marks, g a ≤ 25 * 536870911 + 722281948 - 7 + e)
    (hp : price ≤ excess) (ht : ∀ i : Fin 20, price * 20 ≤ table i + price * i.val)
    (hl : ∀ a ∈ marks, ∀ h : g a < 20, table ⟨g a, h⟩ ≤ loss a) :
    price * 301584244 ≤ excess * e + ∑ a ∈ grid, loss a := by
  have hsite (a : ι) (ha : a ∈ marks) : price * 20 ≤ loss a + price * g a := by
    by_cases h : g a < 20
    · exact (ht ⟨g a, h⟩).trans (Nat.add_le_add_right (hl a ha h) _)
    exact (Nat.mul_le_mul_left price (le_of_not_gt h)).trans (Nat.le_add_left _ _)
  have h := sum_le_sum hsite
  rw [sum_const, smul_eq_mul, hn, sum_add_distrib, ← mul_sum] at h
  have h' := h.trans (Nat.add_le_add
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
    (Nat.mul_le_mul_left price hs))
  rw [Nat.mul_add price] at h'
  have he := Nat.mul_le_mul_right e hp
  omega

/-- Both actual grade-34 rows pay more than their unpriced deficits. -/
theorem prices26 :
    (∀ i : Fin 20, 524045068427032270066 * 20 ≤ linear i + 524045068427032270066 * i.val) ∧
    (∀ i : Fin 20, 1649381413487842533970267 * 20 ≤
      quadratic i + 1649381413487842533970267 * i.val) ∧
    (524045068427032270066 : ℕ) ≤ 1071419139923237488914 ∧
    (1649381413487842533970267 : ℕ) ≤ 3352655682203859325330350 ∧
    (2908941107417665084365010379 : ℕ) < 524045068427032270066 * 301584244 ∧
    (10029255340455486980092778912827 : ℕ) < 1649381413487842533970267 * 301584244 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro i
    fin_cases i <;> norm_num [linear]
  · intro i
    fin_cases i <;> norm_num [quadratic]

/-- Exact primary test for weight 12, degree 26, grade at least 93.
The shifted mass changes at the preceding marking. -/
theorem primary :
    (29 * 536870911 : ℕ) ≤ 84 * (722281948 - 536870911 + 4) ∧
    (722281948 - 536870911 + 4 : ℕ) * 326347007576978290441446663924684138053 <
      60508344332623225314046395194111334590189288606 ∧
    (60508310609057275345557962333743092293089288606 : ℕ) ≤
      (722281947 - 536870911 + 4) * 326347007213355774748574575195477336303 := by decide

theorem arithmetic :
    (2 ^ 30 - 722281948 : ℕ) = 351459876 ∧
    (351459876 - 351458824 : ℕ) = 1052 ∧
    (135716351763242027709850028243660800000 : ℕ) <
      146759943553630590310599705471681762236 := by decide

#print axioms top_grade
#print axioms isolate
#print axioms charge
#print axioms signed22
#print axioms signed23
#print axioms signed26
#print axioms prices26
#print axioms primary
#print axioms arithmetic

end ProximityGap.SwitchingContact
