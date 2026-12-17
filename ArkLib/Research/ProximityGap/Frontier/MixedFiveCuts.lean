/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic

/-!
# Numerical implications of simultaneous generic cuts of dimension five

The hypotheses on the path counts and the geometric derivations are in
`mixed-five-cuts.md`. All path prices use the full multiplicity bound on
the pencil edge. The counts here are conditional population bounds.
-/

namespace ProximityGap.MixedFiveCuts

def budget : ℕ := 154095187621958656428822154526901524485
def cap23 : ℕ := 129189667602752608204275745688943347416
def cap45 : ℕ := 148769184416014610362970619411104392567
def capBoth : ℕ := 148352499367414114174312217059403622997
def capPair : ℕ := 152772334474804874410932324422610352216

def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Pencil edge, before charging the excess ranks. -/
def edge (r : ℕ) : ℕ :=
  ((List.range 10).map fun a => binom (133 - 8 * a) (r - 1)).sum

/-- One unit of excess at a single cell. -/
def cell (r i j : ℕ) : ℕ := binom (135 - i - j) (r - i)

/-- One unit from every column j at or beyond the specified start. -/
def tail (r i j : ℕ) : ℕ := binom (136 - i - j) (r - i + 1)

/-- Rank defects for the two sufficient alternatives. -/
def charge (r : ℕ) (strong : Bool) : ℕ :=
  let c := cell r
  let t := tail r
  let row3 := c 3 2 + 2 * t 3 3 + (t 3 4 - t 3 8) + (if strong then t 3 5 else 0)
  let row4 := c 4 2 + 2 * t 4 3 + c 4 4 + c 4 5 + c 4 6
  let row5 := c 5 2 + 2 * t 5 3 + c 5 5
  let col2 := ((List.range 7).map fun i => c (i + 6) 2).sum
  let col3 := ((List.range 4).map fun i => c (i + 6) 3).sum
  let col4 := c 6 4 + c 7 4
  row3 + row4 + row5 + col2 + col3 + col4

def path (r : ℕ) (strong : Bool) : ℕ := edge r - charge r strong

/-- Additional paths for R₄₅ = 20 with R₅₅ ≥ 22, and for both
R₄₅, R₅₄ ≥ 19 with R₅₅ ≥ 21. -/
def crossPath (r : ℕ) (full : Bool) : ℕ :=
  let c := cell r
  let t := tail r
  let row3 := c 3 2 + 2 * t 3 3 + (t 3 4 - t 3 8) + (t 3 5 - t 3 7) +
    (if full then t 3 7 else 0)
  let row4 := c 4 2 + 2 * t 4 3 + c 4 4 + c 4 5 + (if full then c 4 5 + c 4 6 else 0)
  let row5 := t 5 2 + (if full then 0 else c 5 3 + c 5 4)
  let col2 := ((List.range 7).map fun i => c (i + 6) 2).sum
  let col3 := ((List.range 4).map fun i => c (i + 6) 3).sum + (if full then c 10 3 else 0)
  let col4 := c 6 4 + (if full then c 7 4 + c 8 4 else 0)
  edge r - (row3 + row4 + row5 + col2 + col3 + col4)

/-- Charge when the three-by-three multiplication has full rank. -/
def smallPath (r : ℕ) : ℕ :=
  let c := cell r
  let t := tail r
  let row3 := c 3 2 + t 3 3 + (t 3 3 - t 3 8)
  let block := t 4 2 + t 5 2 + t 6 2
  let fringe := ((List.range 5).map fun i => t (i + 7) 2 - t (i + 7) (7 - i)).sum
  edge r - (row3 + block + fringe + c 12 2)

/-- Compressed rank charges after the four-by-three exclusion. -/
def twelvePath (r : ℕ) : ℕ :=
  let t := tail r
  let row3 := t 3 2 + (t 3 3 - t 3 8)
  let row4 := t 4 2 + (t 4 3 - t 4 7)
  let fringe := ((List.range 4).map fun i => t (i + 7) 2 - t (i + 7) (6 - i)).sum
  edge r - (row3 + row4 + t 5 2 + t 6 2 + fringe + cell r 11 2 + cell r 12 2)

/-- A codimension-one message subspace on a proper subfield line, in
the case without an exceptional locator subspace. -/
def nineFibres (r : ℕ) : ℕ :=
  let m := 135 - r
  m * ((List.range m).map fun a =>
    binom (r + a - 3) a * (m - a - min a 9)).sum

/-- The other branch counts isolated points after a seventh-power substitution. -/
def chart (r b : ℕ) : ℕ :=
  let m := 135 - r
  b * (m + 1) * 8 ^ (r - 1) * 14 ^ m / 7 ^ (m - b + (r - 1))

def lowerLayer : ℕ := 152898657406538036626065937717686053889

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
-- The thirteen binomial sums and all 104 chart prices are evaluated in the kernel.
private theorem check_lines :
    ((List.range 13).all fun j =>
      let r := j + 61
      decide (nineFibres r < budget) &&
        (List.range 8).all fun b => decide (lowerLayer + chart r (b + 1) < budget)) =
      true := by decide +kernel

theorem line_prices {r b : ℕ} (hl : 61 ≤ r) (hu : r ≤ 73) (hb : 1 ≤ b) (ha : b ≤ 8) :
    nineFibres r < budget ∧ lowerLayer + chart r b < budget := by
  have t := List.all_eq_true.mp check_lines (r - 61) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hl, Bool.and_eq_true, decide_eq_true_eq] at t
  have z := List.all_eq_true.mp t.2 (b - 1) (List.mem_range.mpr (by omega))
  exact ⟨t.1, by simpa [Nat.sub_add_cancel hb] using of_decide_eq_true z⟩

private theorem check_growth :
    ((List.range 26).all fun i =>
      let a := i + 52
      decide ((a + 3) ^ 5 < a ^ 4 * (a + 17) ∧ (a + 2) ^ 2 < a * (a + 5))) =
      true := by decide +kernel

theorem growth_prices {a : ℕ} (hl : 52 ≤ a) (hu : a ≤ 77) :
    (a + 3) ^ 5 < a ^ 4 * (a + 17) ∧ (a + 2) ^ 2 < a * (a + 5) := by
  have t := List.all_eq_true.mp check_growth (a - 52) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel hl] using of_decide_eq_true t

/-- Four-by-three and three-by-four seeds with the strengthened pencil
bounds. The edge correction applies only at order one. -/
def finalPath (r : ℕ) : ℕ :=
  let t := tail r
  let row3 := t 3 2 + (t 3 3 - t 3 9) + (t 3 4 - t 3 8)
  let row4 := t 4 2 + cell r 4 3
  let block := t 5 2 + t 6 2 + t 7 2
  let fringe := ((List.range 4).map fun i => t (i + 8) 2 - t (i + 8) (7 - i)).sum
  let last := cell r 12 2 + cell r 13 2 + cell r 14 2
  edge r - binom 124 (r - 2) - (row3 + row4 + block + fringe + last)

/-- Price of the exceptional locator chart after slicing all dimensions. -/
def transposeChart (r b : ℕ) : ℕ :=
  let m := 135 - r
  let slices := ((List.range m).map fun k => 27 ^ k * 79 ^ (m - 1 - k)).sum
  55 ^ r * slices / (52 ^ r * 27 ^ (m - b))

def sharperLayer : ℕ := 150469827954098399851709981857327777419

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Evaluate all 27 sums of weighted chart degrees directly in the kernel.
private theorem check_widened :
    ((List.range 9).all fun j => (List.range 3).all fun l =>
      let r := j + 63
      let b := l + 1
      decide (min sharperLayer (binom (133 - b) (r - 1)) + transposeChart r b < budget)) =
      true := by decide +kernel

theorem widened_prices {r b : ℕ} (hl : 63 ≤ r) (hu : r ≤ 71) (hb : 1 ≤ b) (ha : b ≤ 3) :
    min sharperLayer (binom (133 - b) (r - 1)) + transposeChart r b < budget := by
  have t := List.all_eq_true.mp check_widened (r - 63) (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp t (b - 1) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel hl, Nat.sub_add_cancel hb] using of_decide_eq_true z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
-- Evaluate the nine outside-only chart bounds for the transpose branch.
private theorem check_transpose :
    ((List.range 3).all fun j => (List.range 3).all fun l =>
      decide (sharperLayer + transposeChart (j + 66) (l + 1) < budget)) =
      true := by decide +kernel

theorem transpose_prices {r b : ℕ} (hl : 66 ≤ r) (hu : r ≤ 68) (hb : 1 ≤ b) (ha : b ≤ 3) :
    sharperLayer + transposeChart r b < budget := by
  have t := List.all_eq_true.mp check_transpose (r - 66) (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp t (b - 1) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel hl, Nat.sub_add_cancel hb] using of_decide_eq_true z

def comparison (r : ℕ) : Prop :=
  path r true ≤ cap23 ∧ path r false ≤ capPair ∧
  crossPath r true ≤ cap45 ∧ crossPath r false ≤ capBoth ∧
  (budget < smallPath r ↔ 61 ≤ r ∧ r ≤ 73) ∧
  (budget < twelvePath r ↔ 62 ≤ r ∧ r ≤ 72) ∧
  (budget < finalPath r ↔ 63 ≤ r ∧ r ≤ 71) ∧
  binom 142 r < budget * binom (r + 2) 2 ∧
  (budget * (135 - r) < binom 137 (134 - r) → 64 ≤ r ∧ r ≤ 68) ∧
  (budget * (r + 1) < binom 137 r → budget * (135 - r) < binom 137 (134 - r) →
    66 ≤ r ∧ r ≤ 68)

instance (r : ℕ) : Decidable (comparison r) := by unfold comparison; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
-- Kernel evaluation compares the seven path formulas for all 25 dimension splits.
private theorem check_paths :
    ((List.range 25).all fun i => decide (comparison (i + 55))) = true := by
  decide +kernel

/-- Uniform over all 25 eligible dimension splits. -/
theorem paths {r : ℕ} (hl : 55 ≤ r) (hu : r ≤ 79) : comparison r := by
  have t := List.all_eq_true.mp check_paths (r - 55) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel hl] using of_decide_eq_true t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The four exact peak comparisons reduce a sum of factorial quotients in the kernel.
theorem peaks :
    path 67 true = cap23 ∧ path 67 false = capPair ∧
    crossPath 67 true = cap45 ∧ crossPath 67 false = capBoth ∧
    cap23 < capBoth ∧ capBoth < cap45 ∧ cap45 < capPair ∧ capPair < budget := by decide +kernel

/-- If a nonzero bivariate relation has one-dimensional rational
span on one side, then evaluation at one generic point of the other
side is injective. Applied here using the two-sided rank inequality. -/
theorem force_full {k45 k53 k54 : ℕ} (hs : 1 ≤ k53)
    (hstep : k53 + 1 ≤ k54) (hrank : 3 ≤ (3 - k54) * (3 - k45)) :
    k45 = 0 := by
  have q : 3 - k54 ≤ 1 := by omega
  have t := Nat.mul_le_mul_right (3 - k45) q
  rw [Nat.one_mul] at t
  omega

/-- Surviving ranks under the explicit numerical and mixed-rank hypotheses. -/
theorem surviving_ranks {r M r55 r53 r54 r45 : ℕ} (hl : 55 ≤ r) (hu : r ≤ 79)
    (hm : budget < M)
    (hn : M ≤ finalPath r)
    (hs : 23 ≤ r55 → M ≤ path r true)
    (hp : 22 ≤ r55 → 15 ≤ r53 → M ≤ path r false)
    (hf : 22 ≤ r55 → 20 ≤ r45 → M ≤ crossPath r true)
    (hb : 21 ≤ r55 → 19 ≤ r45 → 19 ≤ r54 → M ≤ crossPath r false)
    (hstep : r53 < 15 → 15 - r53 + 1 ≤ 20 - r54)
    (hrank : 25 - r55 ≤ ((25 - r55) - (20 - r54)) * ((25 - r55) - (20 - r45))) :
    63 ≤ r ∧ r ≤ 71 ∧ r55 ≤ 21 ∧ (r55 = 21 → r45 ≤ 18 ∨ r54 ≤ 18) := by
  obtain ⟨hs', hp', hf', hb', _, _, hsmall, _⟩ := paths hl hu
  have hr := hsmall.mp (Nat.lt_of_lt_of_le hm hn)
  obtain ⟨_, _, _, _, _, _, _, h⟩ := peaks
  have e : r55 ≠ 22 := by
    intro eq
    have hh : r53 < 15 := by omega
    rw [eq] at hrank
    have := force_full (by omega : 1 ≤ 15 - r53) (hstep hh) hrank
    omega
  omega

/-- Persistence of the line bound across a generic one- or two-point cut.
A line with more than half the old dimension is unique. -/
theorem line_step {old new drop line : ℕ}
    (he : new + drop = old)
    (hh : 2 * line ≤ old ∨ 2 * (line + 1) ≤ old + 28)
    (hu : drop ≤ 2) : 2 * line ≤ new + 28 := by omega

/-- A current V space is not contained in a single line over the fibre field. -/
theorem fibre_step {j line : ℕ} (hj : 30 < j)
    (hh : 2 * line ≤ j + 28) : line < j := by omega

/-- Count a degree through the contraction. The parents contain the
*majorants* in degrees zero and one. No difference of independently
estimated ranks occurs. -/
theorem contraction {i j M left right L prev : ℕ}
    (h : M + ((i - 1) * j - prev) + (j - 1) ≤
      left + right + (i * j - L))
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : prev ≤ (i - 1) * j) (hl : L ≤ i * j) :
    M + L ≤ left + right + prev + 1 := by
  have hmul : (i - 1) * j + j = i * j := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
  omega

/-- Projecting to h pivot components after descent and killing all
but one component gives the stated growth ceiling. -/
theorem plateau {h m j k dimS survivors growth : ℕ} (hh : 1 ≤ h) (hj : j ≤ m)
    (hcut : k + h * (m - j) ≤ dimS) (hproj : dimS ≤ survivors + (h - 1) * m)
    (hpencil : growth + survivors ≤ m) : growth + k ≤ h * j := by
  have hm : (h - 1) * m + m = h * m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hh]
  have hsplit : h * (m - j) + h * j = h * m := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  omega

/-- The two hyperplane counts for the degree-four product series.
The first forces equality in the shortened degree, the second bounds
the locator degree even if its original upper bound was large. -/
theorem quartic_product {m c e : ℕ} (hm : m ≤ 72) (hc : m + 12 ≤ c)
    (hd : e + 52 = c)
    (hrough : 44 + (min e 53 - 9) ≤ m)
    (hfull : e ≤ 53 → 44 + e ≤ m) : False := by omega

/-- Too many independent strict field intersections would exceed
the full locator degree. -/
theorem intersection_limit {q : ℕ} (hl : 2 ^ 29 ≤ q) (hu : q ≤ 524287869) :
    False := by omega

/-- Intersect the two descended spaces in the common parent.
The three dimensions are computed before all message cuts. -/
theorem concurrent_plateaus {r t a b meet productRank growth : ℕ}
    (hr : 5 ≤ r) (ht : t = 6 + 3 * (r - 5))
    (ha : a = 3 + 2 * (r - 5)) (hb : b = 3 + 2 * (r - 5))
    (hi : a + b ≤ meet + t) (hp : productRank + t ≤ 4 * r)
    (hg : growth + meet ≤ r) :
    productRank ≤ r + 9 ∧ growth ≤ 5 := by omega

/-- A four-space on a field of index at least three has rational-rank
growth at least three per flag quotient. Equality forces the square
dimension to be at most seven by the minimizing expansion estimate. -/
theorem concurrent_square {r rank a d : ℕ}
    (hr : 64 ≤ r) (hk : 3 ≤ rank) (hg : 3 * rank ≤ 9)
    (ha : r ≤ rank * a) (hd : a * (d - 1) ≤ 6 * a + 9) :
    rank = 3 ∧ d ≤ 7 := by
  have e : rank = 3 := by omega
  rw [e] at ha
  by_contra contra
  have h : 7 ≤ d - 1 := by omega
  have := Nat.mul_le_mul_left a h
  omega

private theorem check_concurrent :
    ((List.range 7).all fun i =>
      let r := i + 64
      decide (binom 144 r < budget * binom (r + 3) 3)) = true := by decide +kernel

/-- The complete cubic system on the birational parameter excludes
the simultaneous hyperplane case by the locator enlargement. -/
theorem concurrent_price {r M : ℕ} (hl : 64 ≤ r) (hu : r ≤ 70)
    (hm : M * (r + 3).choose 3 ≤ Nat.choose 144 r) : M < budget := by
  have t := List.all_eq_true.mp check_concurrent (r - 64) (List.mem_range.mpr (by omega))
  have h : Nat.choose 144 r < budget * (r + 3).choose 3 := by
    simpa [binom_eq, Nat.sub_add_cancel hl] using of_decide_eq_true t
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm h)

/-- Path sum for the two nonconcurrent patterns, with `z = 0,1` the
nullity at (5,3). The last degree class uses the weaker bounds at 11. -/
def twoSlotPrice (r k z : ℕ) : ℕ :=
  let t := tail r
  let c := cell r
  let pencil := ((List.range 10).map fun a =>
    binom (133 - (k + 1) * a) (r - 1)).sum - binom (131 - k) (r - 2)
  let row3 := t 3 2 + (t 3 3 - t 3 (k + 2)) + (t 3 4 - t 3 (k + 1)) +
    (t 3 5 - t 3 k)
  let rows := ((List.range (22 - k)).map fun j =>
    let i := j + 4
    if i < 26 - 2 * k then t i 2 else t i 2 - t i (max 3 (25 - k - i))).sum
  let extra := c 4 3 + c 4 4 + (1 - z) * c 5 3 + z * c (22 - k) 3
  let loss := ((List.range 4).map fun j =>
    let i := j + 5
    (j + z) * c i 4 + (j + 1) * c i 5).sum
  pencil - (row3 + rows + extra + loss)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
-- Check both patterns on a superset of the remaining degree classes.
private theorem check_two_slot :
    ((List.range 7).all fun a => (List.range 5).all fun b => (List.range 2).all fun z =>
      let r := a + 64
      let k := b + 7
      decide (binom (140 + k) (134 - r) ≤ budget * binom (137 - r) 3 ∧ k < 11 ∨
        twoSlotPrice r k z < budget)) = true := by decide +kernel

/-- Numerical implication of the graded image bounds and degree test.
The two-slot incidence and the rank floors are proved in the research notes. -/
theorem two_slot_price {M r k z : ℕ} (hr : 64 ≤ r) (hr' : r ≤ 70)
    (hk : 7 ≤ k) (hk' : k ≤ 11) (hz : z ≤ 1)
    (hd : k < 11 → budget * (137 - r).choose 3 < (140 + k).choose (134 - r))
    (hm : M ≤ twoSlotPrice r k z) : M < budget := by
  have t := List.all_eq_true.mp check_two_slot (r - 64) (List.mem_range.mpr (by omega))
  have u := List.all_eq_true.mp t (k - 7) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u z (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hr, Nat.sub_add_cancel hk, decide_eq_true_eq, binom_eq] at v
  rcases v with ⟨e, l⟩ | h
  · exact (not_le.mpr (hd l) e).elim
  · exact lt_of_le_of_lt hm h

#print axioms two_slot_price
#print axioms concurrent_plateaus
#print axioms concurrent_square
#print axioms concurrent_price
#print axioms quartic_product
#print axioms intersection_limit
#print axioms binom_eq
#print axioms line_prices
#print axioms growth_prices
#print axioms widened_prices
#print axioms transpose_prices
#print axioms paths
#print axioms peaks
#print axioms force_full
#print axioms surviving_ranks
#print axioms line_step
#print axioms fibre_step
#print axioms contraction
#print axioms plateau

end ProximityGap.MixedFiveCuts
