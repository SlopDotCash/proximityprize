/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint contact prices in the half-rate signed quotient

A single price for the marked mass accounts both for the grid loss and
for unused contact. We also check the strict integer crossing of the
limiting affine line. The rank table and the population geometry are
separate inputs in `contact-histogram.md`.
-/

set_option autoImplicit false

namespace ProximityGap.SharedContactDual

open Finset

variable {ι : Type*}

/-- Dual bound for one marking. The slope `p` can be negative, and the
intercept `c` need not correspond to a unique worst site. -/
theorem price (grid hits : Finset ι) (g loss : ι → ℚ)
    (B X Z e u p c : ℚ) (hsub : hits ⊆ grid)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hp : p ≤ X) (hn : -Z ≤ p)
    (hs : ∑ a ∈ hits, g a = B + e - u)
    (hloss : ∀ a ∈ grid, 0 ≤ loss a)
    (hline : ∀ a ∈ grid, c - p * g a ≤ loss a) :
    (hits.card : ℚ) * c - p * B ≤ X * e + Z * u + ∑ a ∈ grid, loss a := by
  have hslope : (hits.card : ℚ) * c - p * (B + e - u) ≤ ∑ a ∈ grid, loss a := by
    calc
      _ = ∑ a ∈ hits, (c - p * g a) := by
        rw [sum_sub_distrib, ← mul_sum, hs]
        simp
      _ ≤ ∑ a ∈ hits, loss a := sum_le_sum fun a ha => hline a (hsub ha)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hloss a ha
  linarith [mul_le_mul_of_nonneg_right hp he, mul_le_mul_of_nonneg_right hn hu]

/-- One integer order sum works for the entire finite population. Any
estimate depending on the minimizing row can be applied to its actual sum. -/
theorem common_cutoff {α : Type*} (pop : Finset α) (sets : α → Finset ι)
    (orders : ι → ℤ) (P : α → ℤ → Prop) (h : pop.Nonempty)
    (hall : ∀ i ∈ pop, P i (∑ a ∈ sets i, orders a)) :
    ∃ L : ℤ, (∀ i ∈ pop, L ≤ ∑ a ∈ sets i, orders a) ∧ ∃ j ∈ pop, P j L := by
  obtain ⟨j, hj, hjm⟩ := exists_min_image pop (fun i => ∑ a ∈ sets i, orders a) h
  exact ⟨_, hjm, j, hj, hall j hj⟩

/-- At sites where the leading ordinate coefficient survives, the
local saving is at least the excess slope. The cardinality hypothesis
allows the exceptional sites to consume the entire grid. -/
theorem leading_coefficient_saving (grid good : Finset ι) (loss : ι → ℚ)
    (D e X : ℚ) (hX : 0 ≤ X) (hsub : good ⊆ grid)
    (hcount : (grid.card : ℚ) - D - e ≤ good.card)
    (hcost : ∀ a ∈ grid, 0 ≤ loss a) (hsave : ∀ a ∈ good, X ≤ loss a) :
    X * ((grid.card : ℚ) - D) ≤ X * e + ∑ a ∈ grid, loss a := by
  have h : X * ((grid.card : ℚ) - D - e) ≤ ∑ a ∈ grid, loss a := by
    calc
      _ ≤ X * good.card := mul_le_mul_of_nonneg_left hcount hX
      _ = ∑ _a ∈ good, X := by simp [mul_comm]
      _ ≤ ∑ a ∈ good, loss a := sum_le_sum hsave
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hcost a ha
  linarith

/-- If the first support fails, every marking overrepresents the
low-contact sites. Take 'low' to be their indicator. This proof also
works for any nonnegative score satisfying the two local inequalities. -/
theorem displacement (grid hits : Finset ι) (g loss low : ι → ℚ)
    (B X C e u F star α : ℚ) (hsub : hits ⊆ grid)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hc : 0 < C) (ha : 0 ≤ α) (hx : C ≤ α * X)
    (hs : ∑ a ∈ hits, g a = B + e - u)
    (hl : ∀ a ∈ grid, C * low a ≤ loss a)
    (hp : ∀ a ∈ grid, C * (star - g a - low a) ≤ α * (loss a - C * low a))
    (hfail : F + X * e + ∑ a ∈ grid, loss a ≤ 0) :
    C * (∑ a ∈ grid, low a) ≤ -F ∧
    C * (hits.card * star - B) + α * F ≤
      C * ((∑ a ∈ hits, low a) - α * ∑ a ∈ grid, low a) := by
  have hx' : 0 ≤ X := by
    by_contra! hx'
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha hx'.le)) (hc.trans_le hx)
  constructor
  · rw [mul_sum]
    linarith [sum_le_sum hl, mul_nonneg hx' he]
  · have hp' : ∑ a ∈ hits, C * (star - g a - low a) ≤
        ∑ a ∈ grid, α * (loss a - C * low a) := by
      apply le_trans (sum_le_sum fun a h => hp a (hsub h))
      exact sum_le_sum_of_subset_of_nonneg hsub fun a h _ =>
        mul_nonneg ha (sub_nonneg.mpr (hl a h))
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        hs, ← mul_sum, sum_sub_distrib, ← mul_sum] at hp'
    linarith [mul_le_mul_of_nonneg_right hx he, mul_nonneg hc.le hu,
      mul_nonpos_of_nonneg_of_nonpos ha hfail]

/-- The signed margin can be positive even when its normalized floor is zero. -/
theorem strict_crossing (A B f s : ℤ) (hs : 0 < s) (hf : 0 < f) (hb : f ≤ s) :
    0 < f + (A - B) * s ↔ B ≤ A := by
  constructor
  · intro hp
    by_contra h
    have hstep : A - B ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_right hstep hs.le]
  · intro h
    exact add_pos_of_pos_of_nonneg hf (mul_nonneg (sub_nonneg.mpr h) hs.le)

/-- Limiting support of total degree 25, last degree 2 and grade 32. -/
def line (A : ℤ) : ℤ :=
  9121812282311080392965036305 + (A - 722297983) * 13091564653757472471732813248 +
    140979782659860204319275 * (19 * A - (25 * 536870911 - 11 + A - 536870911 + 4))

theorem line_exact (A : ℤ) : 0 < line A ↔ 722296729 ≤ A := by
  have hid : line A = 7882009244307794526223556188 +
      (A - 722296729) * 13094102289845349955410560198 := by
    unfold line
    ring
  rw [hid]
  exact strict_crossing _ _ _ _ (by decide) (by decide) (by decide)

/-- Integer numerator of the common-support displacement comparison.
The scale and slope are reproduced by the histogram verifier. -/
def displacedLine (A : ℤ) : ℤ :=
  let source := 1744965331320349848948844
  let mass := 5845801267074786695930417300
  let surplus := 1007641080574076544831759585976118892 + (A - 722296113) * 320000 * source
  let initial := -26236322162813512645485125675863 + (A - 722296113) *
    13098123144982903598952981848
  let gap := 19 * A - (24 * 536870911 + A - 7)
  5417419066359473250899704414208 *
    (surplus + (12600 * gap - A) * source - (A - 536870911 + 4) * mass) +
      512338003949801831038271339362096725 * initial

theorem displaced_exact (A : ℤ) : 0 < displacedLine A ↔ 722296113 ≤ A := by
  have hid : displacedLine A =
      5671248120494023557582245022713475968626754642755682303517139485 +
      (A - 722296113) *
        6715803603364548616529526822164553769466171919108633701549307448 := by
    unfold displacedLine
    ring
  rw [hid]
  exact strict_crossing _ _ _ _ (by decide) (by decide) (by decide)

/-- Per-site losses for the retuned last-linear grade-32 support.
These integers come from the rank engine, whose geometric correctness
is a separate hypothesis. -/
def losses : Fin 37 → ℤ :=
  ![29268263885029908583092197880407937,
    26668870094709980698926125542084191,
    24128402611379825516350275205923613,
    21656941890427217240119935540857536,
    19264884243778866200440489161318711,
    16962942814626972968125203310708160,
    14762113336212501452080820798122937,
    12673583190619126058778444213438211,
    10708525850817780083314074334818101,
    8877863996854358511259647365942148,
    7192071195238819912827615861763408,
    5661076900370150066633047686820300,
    4294275372566749841633868211974617,
    3100533471385145568429499973363518,
    2088186329402028618229629345025622,
    1265025081319832770200240665469808,
    638275729326808920425350189211723,
    214582820181104676058017375366083,
    1855538768808351070023659861,
    0,
    219447690490124058788148803482694,
    662564340566398827026266256943736,
    1332349406106247119617242760254990,
    2228997553334516410116259052057636,
    3353240827570452969122331643881342,
    4705545203731060066840643702927800,
    6285917406617161196083740578850293,
    8093877106486076673344279310100837,
    10128435252726159064810376727347235,
    12388078457386854728404528219161194,
    14870759334599680317917878668424131,
    17573892795694562010756566764865440,
    20494358300011429098797313690375005,
    23628508061407227244550871623163809,
    26971998800983904598070935520203969,
    30518161269570944179071135830673919,
    34260847230258837325560319974042887]

def lowPrice : ℤ := 1855538768808351070023659861

/-- The proposed line is valid at every possible contact. -/
theorem loss_line (g : Fin 37) :
    0 ≤ losses g ∧ lowPrice * (19 - g.val) ≤ losses g := by
  fin_cases g <;> norm_num [losses, lowPrice]

/-- Numerical line for the last-linear grade-32 support. -/
def retunedLine (A : ℤ) : ℤ :=
  832899573301898616523568741571820390 +
    (A - 722294222) * 1338874738591383828318293641947307276 +
    lowPrice * (19 * A - (24 * 536870911 + A - 7))

theorem retuned_exact (A : ℤ) : 0 < retunedLine A ↔ 722294222 ≤ A := by
  have hid : retunedLine A =
      1048873410678466695328701340721775069 +
      (A - 722294222) * 1338874771991081666868612902373184774 := by
    unfold retunedLine lowPrice
    ring
  rw [hid]
  exact strict_crossing _ _ _ _ (by decide) (by decide) (by decide)

theorem checks :
    line 722296728 = -5212093045537555429187004010 ∧
    line 722296729 = 7882009244307794526223556188 ∧
    (140979782659860204319275 : ℕ) ≤ 873000722224240046771943 ∧
    (18518201089972786080 : ℕ) ≤ 57993932323548371163 ∧
    0 < lowPrice ∧ lowPrice ≤ 61520178114421156735502308829774 ∧
    (2 ^ 30 - 722294222 : ℕ) = 351447602 ∧
    (351447602 - 351445311 : ℕ) = 2291 ∧
    (2 ^ 30 - 722296113 : ℕ) = 351445711 ∧
    (2 ^ 30 - 722296729 : ℕ) = 351445095 ∧
    (135716351763242027709850028243660800000 : ℕ) <
      146759943553630590310599705471681762236 := by decide

#print axioms price
#print axioms common_cutoff
#print axioms leading_coefficient_saving
#print axioms strict_crossing
#print axioms line_exact
#print axioms displacement
#print axioms displaced_exact
#print axioms loss_line
#print axioms retuned_exact
#print axioms checks

end ProximityGap.SharedContactDual
