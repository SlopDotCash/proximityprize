/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ShiftGrowthBudget

/-!
# Contraction prices for short rational pencils

The two tensor filtrations and the rank descent are in short-pencil-growth.md.
We calculate the mixed differences of the product-rank floor on its full
support. The signed sums use two natural numbers, keeping both sides of
the comparison free of division by the population multiplicity.
-/

namespace ProximityGap.ShortPencilGrowth

open ShiftGrowthBudget

/-- Lower bound on the dimension of the product after two generic cuts. -/
def floorRank (p q a i j : ℕ) : ℕ :=
  if min i j = 1 then i + j - 1
  else if i = 2 then j + min j p
  else if j = 2 then i + min i q
  else i + j + min (i + j - 4 + a) (min (p + i - 4) (q - 2))

/-- The two signs of the mixed difference, evaluated without truncating
any of the terms under the difference. -/
def atom (p q a i j : ℕ) (positive : Bool) : ℕ :=
  let L := floorRank p q a
  let x := L i j + L (i - 1) (j - 1)
  let y := L i (j - 1) + L (i - 1) j
  if positive then x - y else y - x

/-- Paths from one mixed difference. Message enlargement uses a linear
weight and locator enlargement stops after seven message dimensions. -/
def weight (message : Bool) (n m i j : ℕ) : ℕ :=
  let N := n + m + 1 - i - j
  let h := n + 1 - i
  if message then (j - 1) * binom N h + binom N (h + 1)
  else binom N h

def correction (message positive : Bool) (a n m : ℕ) : ℕ :=
  let p := if message then 7 else 8
  let q := if message then 14 else 10
  let last := if message then q else 7
  ((List.range (last - 1)).map fun u =>
    ((List.range (p - 1)).map fun v =>
      let z := atom p q a (u + 2) (v + 2) positive
      if z = 0 then 0 else z * weight message n m (u + 2) (v + 2)).sum).sum

def price (message : Bool) (a r gain : ℕ) : ℕ :=
  let n := if message then r + gain else r
  let m := if message then 135 - r else 135 - r + gain
  let top := n + m - 1
  let base := binom top n + if message then 2 * binom top (n + 1) else 0
  base + correction message false a n m - correction message true a n m

def multiplicity (message : Bool) (r : ℕ) : ℕ :=
  if message then 135 - r else r - 5

def checked (message : Bool) (a gain : ℕ) : Bool :=
  (List.range 25).all fun i =>
    decide (price message a (55 + i) gain ≤ budget * multiplicity message (55 + i))

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem first_message : checked true 0 1 && checked true 0 2 := by decide +kernel

theorem first_locator :
    checked false 0 1 && checked false 0 2 && checked false 0 3 && checked false 0 4 := by
  decide +kernel

theorem last_message : checked true 1 3 := by decide +kernel
theorem last_locator : checked false 1 5 := by decide +kernel

/-- At every split, the first count excludes gains up to two and four.
Full rank at (3,3) excludes the next gain on either side. -/
theorem price_bound {message : Bool} {a gain r : ℕ} (hr : 55 ≤ r) (hr' : r ≤ 79)
    (hg : 1 ≤ gain)
    (ha : (a = 0 ∧ gain ≤ (if message then 2 else 4)) ∨
      (a = 1 ∧ gain = (if message then 3 else 5))) :
    price message a r gain ≤ budget * multiplicity message r := by
  have H : checked message a gain = true := by
    have h₁ := first_message
    have h₂ := first_locator
    simp only [Bool.and_eq_true] at h₁ h₂
    cases message <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha
    · rcases ha with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
      · have : gain = 1 ∨ gain = 2 ∨ gain = 3 ∨ gain = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact h₂.1.1.1
        · exact h₂.1.1.2
        · exact h₂.1.2
        · exact h₂.2
      · exact last_locator
    · rcases ha with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
      · have : gain = 1 ∨ gain = 2 := by omega
        rcases this with rfl | rfl
        · exact h₁.1
        · exact h₁.2
      · exact last_message
  unfold checked at H
  have h := List.all_eq_true.mp H (r - 55) (List.mem_range.mpr (by omega))
  rw [show 55 + (r - 55) = r by omega] at h
  exact of_decide_eq_true h

#print axioms price_bound

end ProximityGap.ShortPencilGrowth
