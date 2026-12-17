import ArkLib.Research.ProximityGap.Frontier.McaSimpleCancellation

/-! # Integer recovery on index-five blocks

The first chart sets the centered zeroth letter to one. A column (i, j, l) becomes
(1 + W - C + E)^i W^j C^l. Rows have weights 1, 2 and 3 on W, C and E.
The offset a permits indices from 5 - a through 5. -/

set_option autoImplicit false

namespace McaFiveRows

abbrev Col := ℕ × ℕ × ℕ

def index (c : Col) : ℕ := c.1 + 2 * c.2.1 + 3 * c.2.2

/-- Only the shortest index-five column is excluded. -/
def valid (c : Col) : Prop := index c ≤ 5 ∧ c ≠ (0, 1, 1)

/-- Coefficient of W^u C^v E^w, guarding against truncated natural subtraction. -/
def row (c : Col) (u v w : ℕ) : ℤ :=
  let i := c.1
  let x := u - c.2.1
  let y := v - c.2.2
  if u < c.2.1 ∨ v < c.2.2 ∨ i < x + y + w then 0
  else (-1 : ℤ)^y * i.choose x * (i - x).choose y * (i - x - y).choose w

def delta (t c : Col) : ℤ := if c = t then 1 else 0

/-- The six identities in the simple-resultant probe, together with recovery
of both length-three coordinates at all three cutoffs. -/
abbrev Identities {R : Type*} [CommRing R] (d : ℕ) (r : ℕ → ℕ → ℕ → R)
    (G H H₂ : R) : Prop :=
  let A := r 0 0 0
  let B := r 0 0 1
  let C := r 0 1 0
  let E := r 1 0 0
  let F := r 1 1 0
  let L := r 3 0 0
  let M := H₂ + 2 * H
  (G = 4 * r 4 0 0 + r 3 1 0) ∧
  (d ≤ 0 → G = E - 5 * A) ∧
  (d ≤ 2 → G = 8 * B - 15 * A - 3 * F - 3 * r 0 2 0 - 3 * r 1 0 1 + r 4 0 0) ∧
  (d ≤ 1 → M = 5 * B - 20 * A - 2 * C + 3 * E + 2 * F + L) ∧
  (d ≤ 1 → G - H = 20 * A - 5 * B + C - 2 * E - F) ∧
  (d ≤ 3 → G - 2 * H + 2 * M =
    5 * A - 4 * B + 3 * r 0 2 0 + 3 * r 1 0 1 + 3 * F + 2 * r 2 1 0 + 4 * L + r 4 0 0) ∧
  (d ≤ 0 → H = 5 * A + C) ∧
  (d ≤ 0 → H₂ = 5 * A - 3 * E + r 2 0 0) ∧
  (d ≤ 2 → H = 5 * A - E + F + L - 3 * B + 2 * r 1 0 1 + r 0 2 0 + r 2 1 0 + r 4 0 0) ∧
  (d ≤ 2 → H₂ = 5 * A + E + 2 * F + L - 3 * B + r 1 0 1 + 2 * r 0 2 0 - r 4 0 0) ∧
  (H = r 2 1 0 + r 2 0 1) ∧
  (H₂ = 3 * L + 2 * r 2 1 0 + r 1 2 0)

/-- Exhaust the enlarged set over the integers, before any specialization. -/
theorem column (c : Col) (hc : valid c) :
    Identities (5 - index c) (row c) (delta (3, 1, 0) c) (delta (2, 0, 1) c)
      (delta (1, 2, 0) c) := by
  have table : ∀ i : Fin 6, ∀ j : Fin 3, ∀ l : Fin 2,
      let t : Col := (i.val, j.val, l.val)
      index t ≤ 5 → t ≠ (0, 1, 1) →
      Identities (5 - index t) (row t) (delta (3, 1, 0) t) (delta (2, 0, 1) t)
        (delta (1, 2, 0) t) := by
    decide +kernel
  obtain ⟨i, j, l⟩ := c
  have hi : i + 2 * j + 3 * l ≤ 5 := hc.1
  exact table ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨l, by omega⟩ hc.1 hc.2

/-- A finite family may repeat columns and omit any unused positions. -/
structure Block (ι R : Type*) (a : ℕ) where
  S : Finset ι
  col : ι → Col
  coeff : ι → R
  ok : ∀ i ∈ S, valid (col i) ∧ 5 ≤ index (col i) + a

namespace Block

variable {ι R : Type*} {a : ℕ} [CommRing R] (B : Block ι R a)

/-- Sum the coefficients of a particular input column. -/
def coord (t : Col) : R := ∑ i ∈ B.S, (delta t (B.col i) : R) * B.coeff i

/-- Output coefficient of W^u C^v E^w in the block. -/
def out (u v w : ℕ) : R := ∑ i ∈ B.S, (row (B.col i) u v w : R) * B.coeff i

/-- All combinations transfer by additivity after casting and weighting. -/
theorem identities :
    Identities a B.out (B.coord (3, 1, 0)) (B.coord (2, 0, 1)) (B.coord (1, 2, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro ha
    simp only [coord, out, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hv, hl⟩ := B.ok i hi
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := column _ hv
  on_goal 1 => have e := e1
  on_goal 2 => have e := e2 (by omega)
  on_goal 3 => have e := e3 (by omega)
  on_goal 4 => have e := e4 (by omega)
  on_goal 5 => have e := e5 (by omega)
  on_goal 6 => have e := e6 (by omega)
  on_goal 7 => have e := e7 (by omega)
  on_goal 8 => have e := e8 (by omega)
  on_goal 9 => have e := e9 (by omega)
  on_goal 10 => have e := e10 (by omega)
  on_goal 11 => have e := e11
  on_goal 12 => have e := e12
  all_goals
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, add_mul,
      sub_mul, mul_assoc] using congrArg (fun z : ℤ => (z : R) * B.coeff i) e

/-- Recovered offsets 0, 2, 2, 3, 3, 3, constant from a = 3 on. -/
def cutoff (a : ℕ) : ℕ := if a = 0 then 0 else if a ≤ 2 then 2 else 3

/-- The outside exponent is a + s - 2 in integer arithmetic. Moving the
two across the inequality avoids truncation at the first two offsets. -/
def Low (g s : ℕ) : Prop :=
  ∀ u v w : ℕ, a + s + (u + 2 * v + 3 * w) < g + 2 → B.out u v w = 0

/-- Strictly above the recovered bound all three target coordinates vanish.
This includes H₂ before imposing any relation between the two H coefficients. -/
theorem recover {g s : ℕ} (low : B.Low g s) (above : a + s + cutoff a < g) :
    B.coord (2, 0, 1) = 0 ∧ B.coord (1, 2, 0) = 0 ∧ B.coord (3, 1, 0) = 0 := by
  obtain ⟨g5, g1, g4, _, _, _, h2, k2, h4, k4, h5, k5⟩ := B.identities
  unfold Low at low
  unfold cutoff at above
  split at above
  · rename_i ha
    rw [h2 ha.le, k2 ha.le, g1 ha.le]
    simp (disch := omega) [low]
  split at above
  · rename_i ha
    rw [h4 ha, k4 ha, g4 ha]
    simp (disch := omega) [low]
  · rw [h5, k5, g5]
    simp (disch := omega) [low]

end Block

open McaSimpleCancellation

namespace Block

variable {ι K : Type*} {a g s : ℕ} [Field K] (B : Block ι K a)

/-- Given the low rows, the sole remaining condition is twice the coefficient
relation on the third edge. This equivalence also covers characteristic two. -/
theorem chart_iff (low : B.Low g s) :
    Chart g a s (B.coord (2, 0, 1)) (B.coord (3, 1, 0)) ↔
      (a = 3 → s + 6 = g → 2 * (B.coord (1, 2, 0) + 2 * B.coord (2, 0, 1)) = 0) := by
  obtain ⟨_, g1, _, _, diff, mix, _⟩ := B.identities
  have edge3 (ha : a = 3) (hs : s + 6 = g) :
      B.coord (3, 1, 0) - 2 * B.coord (2, 0, 1) +
        2 * (B.coord (1, 2, 0) + 2 * B.coord (2, 0, 1)) = 0 := by
    rw [mix (by omega)]
    unfold Low at low
    simp (disch := omega) [low]
  constructor
  · intro C ha hs
    have eq := edge3 ha hs
    rw [C.third ha hs, sub_self, zero_add] at eq
    exact eq
  intro rel
  constructor
  · by_cases h : a + s + cutoff a < g
    · obtain ⟨hh, _, hw⟩ := B.recover low h
      exact Or.inl ⟨hh, hw⟩
    right
    unfold cutoff at h
    split_ifs at h <;> omega
  · intro ha hs
    rw [g1 (by omega)]
    unfold Low at low
    simp (disch := omega) [low]
  · intro ha hs
    apply sub_eq_zero.mp
    rw [diff (by omega)]
    unfold Low at low
    simp (disch := omega) [low]
  · intro ha hs
    have eq := edge3 ha hs
    rw [rel ha hs, add_zero] at eq
    exact sub_eq_zero.mp eq

/-- Pass the block to the two-slope cancellation and valuation lemmas. -/
theorem chart (low : B.Low g s)
    (rel : B.coord (1, 2, 0) + 2 * B.coord (2, 0, 1) = 0) :
    Chart g a s (B.coord (2, 0, 1)) (B.coord (3, 1, 0)) :=
  (B.chart_iff low).mpr fun _ _ => by rw [rel, mul_zero]

end Block
end McaFiveRows
