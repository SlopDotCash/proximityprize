/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ShiftGrowthBudget

/-!
# Five omitted sites after common-parameter descent

Arithmetic for the two populations of five-site-omissions.md. The intersection
argument and the independent set counts are written there.
-/

namespace ProximityGap.FiveSiteOmissions

open ShiftGrowthBudget

/-- In a block of size a from a support of size x, the complement
has size y. This is the unit charge that telescopes over disjoint blocks. -/
theorem block_weight {x y a : ℕ} (h : y + a = x) (ha : 1 ≤ a) :
    x ≤ a * (y + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  have hy := Nat.mul_le_mul_right y ha
  rw [Nat.one_mul] at hy
  omega

/-- Increasing the support size decreases the weighted cost. -/
theorem price_step {l s y : ℕ} (hs : 55 ≤ s) (hl : l ≤ 141) (hy : 6 ≤ y) :
    (y + 2) * l.choose s ≤ (y + 1) * (l + 1).choose s := by
  by_cases h : s ≤ l
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < l + 1 by omega)
    have hp : (y + 2) * (l + 1 - s) ≤ (y + 1) * (l + 1) := by
      have b : (y + 2) * (l + 1 - s) + (y + 2) * s = (y + 1) * (l + 1) + (l + 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (show s ≤ l + 1 by omega), Nat.succ_mul (y + 1)]
      have hm := Nat.mul_le_mul (show 8 ≤ y + 2 by omega) hs
      omega
    calc
      _ = (y + 2) * ((l + 1).choose s * (l + 1 - s)) := by
        rw [Nat.mul_assoc, Nat.choose_mul_succ_eq]
      _ ≤ _ := by
        rw [Nat.mul_left_comm (y + 2), Nat.mul_assoc, Nat.mul_left_comm (y + 1)]
        exact Nat.mul_le_mul_left _ hp
  · rw [Nat.choose_eq_zero_of_lt (by omega : l < s), Nat.mul_zero]
    exact Nat.zero_le _

/-- The cost of removing a class of coordinates is proportional to
its size, uniformly over all the classes. -/
theorem support_cost {x y a k s : ℕ} (hs : 55 ≤ s) (hk : 7 ≤ k)
    (h : y + a = x) (ha : 1 ≤ a) (hy : k - 1 ≤ y) (hx : x ≤ 140 + k) :
    x * (140 + k - y).choose s ≤ a * (k * (141 : ℕ).choose s) := by
  have hw : (y + 1) * (140 + k - y).choose s ≤ k * (141 : ℕ).choose s := by
    clear h ha hx
    induction y, hy using Nat.le_induction with
    | base =>
      rw [show k - 1 + 1 = k by omega, show 140 + k - (k - 1) = 141 by omega]
    | succ y hy ih =>
      by_cases htop : y < 140 + k
      · have step := price_step (y := y) (l := 140 + k - (y + 1)) hs (by omega) (by omega)
        rw [show 140 + k - (y + 1) + 1 = 140 + k - y by omega] at step
        exact step.trans ih
      · rw [Nat.choose_eq_zero_of_lt (by omega : 140 + k - (y + 1) < s), Nat.mul_zero]
        exact Nat.zero_le _
  exact (Nat.mul_le_mul_right _ (block_weight h ha)).trans
    ((Nat.mul_assoc a (y + 1) _).le.trans (Nat.mul_le_mul_left a hw))

#print axioms support_cost

/-- Maximum size of a rank-four flat after removing the first population. -/
def limit (r k : ℕ) : ℕ := (r + k + 1) / 2 + 2

/-- Sum of lower bounds for independent sets through size five. Split the
last count by the intersection with a largest rank-three flat of size f. -/
def slots (r k f : ℕ) : ℕ :=
  let h := limit r k
  let n := r - f
  let v := h - f
  let g := binom r 3 * (r - f) / 4
  let q := binom n 3 * (n - f) / 4
  let x₂ := n * (n - v) / 2
  let x₃ := binom n 3 - n * binom (v - 1) 2 / 3
  let x₄ := q - n * binom (v - 1) 3 / 4
  let mixed := binom f 3 * x₂ + binom (f - 1) 2 * x₃ + (f - 2) * x₄ + q * (n - h) / 5
  1 + r + binom r 2 + binom r 3 + g + max (g * (r - h) / 5) mixed

/-- Upper bound from the support classes of a single hyperplane. -/
def fixedPrice (r k : ℕ) : ℕ :=
  k * binom 141 (134 - r) / binom (137 - r) 3

def ceiling : ℕ := 134898841801341036202578605942041306932

def checked (k : ℕ) : Bool :=
  (List.range 25).all fun i =>
    let r := i + 55
    decide (k < excess 3 r) ||
      (List.range (limit r k - 3)).all fun j =>
        decide (fixedPrice r k + binom (162 - k) r / slots r k (j + 3) ≤ ceiling)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem seven : checked 7 := by decide +kernel
theorem eight : checked 8 := by decide +kernel
theorem nine : checked 9 := by decide +kernel
theorem ten : checked 10 := by decide +kernel

theorem split_bound {r k f : ℕ} (hr : 55 ≤ r) (hr' : r ≤ 79)
    (hk : 7 ≤ k) (hk' : k ≤ 10) (he : excess 3 r ≤ k)
    (hf : 3 ≤ f) (hf' : f < limit r k) :
    fixedPrice r k + (162 - k).choose r / slots r k f ≤ ceiling := by
  have test : checked k = true := by
    have hcases : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact seven
    · exact eight
    · exact nine
    · exact ten
  unfold checked at test
  have row := List.all_eq_true.mp test (r - 55) (List.mem_range.mpr (by omega))
  rw [show r - 55 + 55 = r by omega] at row
  simp only [decide_eq_false (Nat.not_lt_of_ge he), Bool.false_or] at row
  have cell := List.all_eq_true.mp row (f - 3) (List.mem_range.mpr (by omega))
  rw [show f - 3 + 3 = f by omega] at cell
  simpa only [binom_eq] using of_decide_eq_true cell

/-- The two population counts at the worst possible remaining flat
imply the 161-site lower bound. -/
theorem sites_of_counts {r k w M q : ℕ} (hr : 55 ≤ r) (hr' : r ≤ 79)
    (hk : 7 ≤ k) (he : excess 3 r ≤ k) (hw : 13 ≤ w) (hM : budget < M)
    (hq : 137 + k + w ≤ q)
    (counts : k + w ≤ 23 → ∃ a b f : ℕ, M = a + b ∧
      3 ≤ f ∧ f < limit r k ∧
      a * (137 - r).choose 3 ≤ k * (141 : ℕ).choose (134 - r) ∧
      b * slots r k f ≤ (139 + w).choose r) : 161 ≤ q := by
  by_contra! small
  obtain ⟨a, b, f, rfl, hf, hf', ha, hb⟩ := counts (by omega)
  have hcap := split_bound hr hr' hk (by omega) he hf hf'
  have ha' : a ≤ fixedPrice r k := by
    unfold fixedPrice
    rw [binom_eq, binom_eq]
    exact (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).mpr ha
  have hs : 0 < slots r k f := by dsimp only [slots]; omega
  have hb' := (Nat.le_div_iff_mul_le hs).mpr
    (hb.trans (Nat.choose_le_choose r (show 139 + w ≤ 162 - k by omega)))
  have hcmp : ceiling < budget := by decide
  omega

#print axioms sites_of_counts

end ProximityGap.FiveSiteOmissions
