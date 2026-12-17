/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic

/-!
# Degree-resolved diagonal contraction

Kernel checks for the new (4,3) product-rank argument and the five-binomial
Pascal majorant in `pp26-sandwich.md`. The polynomial generic-root lemma,
label filtration and degree-resolved edge estimates remain written inputs;
this file does not formalize the full Reed--Solomon theorem.
-/

set_option autoImplicit false

namespace ProximityGap.PrizeSandwich

/-- Positive-index increments are nonincreasing. -/
def Concave (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ n → f i + f (i + 2) ≤ 2 * f (i + 1)

/-- A unit increment propagates to the rest of a concave integer sequence. -/
theorem unit_tail {f : ℕ → ℕ} {n i : ℕ} (hc : Concave f n)
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) (hs : f (i + 1) ≤ f i + 1) :
    f n + (i + 1) ≤ f (i + 1) + n := by
  have aux : ∀ j, i ≤ j → j + 1 ≤ n →
      f (j + 1) ≤ f j + 1 ∧ f (j + 1) + (i + 1) ≤ f (i + 1) + (j + 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨hs, le_rfl⟩
    | succ k hk ih =>
      intro hkn
      obtain ⟨hstep, hsum⟩ := ih (by omega)
      have h : f k + f (k + 1 + 1) ≤ 2 * f (k + 1) := by
        simpa only [Nat.add_assoc, Nat.reduceAdd] using hc k (by omega) (by omega)
      constructor <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (aux j (by omega) le_rfl).2

/-- The previously unused opposite corner is forced by the same pencil data. -/
theorem rank_four_three {r m : ℕ} (R : ℕ → ℕ → ℕ)
    (hr : 5 ≤ r) (hm : 5 ≤ m)
    (hrow : Concave (R 4) m)
    (hcol : Concave (fun i => R i m) r)
    (hgrow : ∀ i, 2 ≤ i → i < 4 → R i m + 1 ≤ R (i + 1) m)
    (h42 : 8 ≤ R 4 2) (h2m : m + 4 ≤ R 2 m)
    (hrm : r + m + 3 ≤ R r m) : 10 ≤ R 4 3 := by
  by_contra h
  have hu : R 4 m + 3 ≤ R 4 3 + m :=
    unit_tail (i := 2) hrow (by omega) (by omega)
      (show R 4 (2 + 1) ≤ R 4 2 + 1 from by change R 4 3 ≤ R 4 2 + 1; omega)
  have h23 : R 2 m + 1 ≤ R 3 m := hgrow 2 (by omega) (by omega)
  have hv : R r m + 4 ≤ R 4 m + r :=
    unit_tail (i := 3) hcol (by omega) (by omega)
      (show R (3 + 1) m ≤ R 3 m + 1 from by change R 4 m ≤ R 3 m + 1; omega)
  omega

/-- Exact degree-one caps supplied by the product rank, after shifting neither index. -/
def thirdGrade (a j : ℕ) : ℕ :=
  if a = 0 then j else
  if a + 3 ≤ j then (a + 1) * (j - a - 3) + 2 else
  if a + 2 = j then 1 else 0

/-- The cubic-edge degree profile is preserved by the pencil contraction. -/
theorem thirdGrade_step {a j : ℕ} (ha : 1 ≤ a) (hj : 2 ≤ j) :
    (j - (a + 1) - 3) + thirdGrade a (j - 1) ≤ thirdGrade (a + 1) j := by
  have hz : a ≠ 0 := by omega
  have hs : a + 1 ≠ 0 := by omega
  unfold thirdGrade
  rw [ite_eq_right hz, ite_eq_right hs]
  have he : j - 1 - a - 3 = j - (a + 1) - 3 := by omega
  split_ifs <;> first | omega | (rw [he]; simp only [Nat.add_mul, Nat.one_mul]; omega)

/-- Degree-by-degree propagation, before summing the tensor spaces. -/
theorem thirdGrade_bound (w : ℕ → ℕ → ℕ)
    (hfirst : ∀ j, 1 ≤ j → w 1 j ≤ thirdGrade 1 j)
    (hzero : ∀ a, 1 ≤ a → w a 1 = 0)
    (hstep : ∀ a j, 1 ≤ a → 2 ≤ j →
      w (a + 1) j ≤ (j - (a + 1) - 3) + w a (j - 1)) :
    ∀ a j, 1 ≤ a → 1 ≤ j → w a j ≤ thirdGrade a j := by
  intro a
  induction a with
  | zero => intro j ha; omega
  | succ a ih =>
    intro j ha hj
    by_cases h : a = 0
    · subst a; exact hfirst j hj
    by_cases hj1 : j = 1
    · subst j; rw [hzero (a + 1) (by omega)]; exact Nat.zero_le _
    exact le_trans (hstep a j (by omega) (by omega))
      (le_trans (Nat.add_le_add_left (ih (j - 1) (by omega) (by omega)) _)
        (thirdGrade_step (by omega) (by omega)))

/-- Factorial evaluation gives a linear-size kernel computation. -/
private def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- `x = i-3`, `y = j-3`; this is the closed five-binomial path count. -/
def cap (x y : ℕ) : ℕ :=
  4 * binom (x + y) x + binom (x + y + 1) (y + 2) +
  3 * binom (x + y) (x + 1) + 2 * binom (x + y) (x + 2) +
  binom (x + y) (x + 3)

theorem cap_pascal (x y : ℕ) :
    cap (x + 1) (y + 1) = cap x (y + 1) + cap (x + 1) y := by
  unfold cap
  simp only [binom_eq]
  have h : x + 1 + (y + 1) = x + y + 1 + 1 := by omega
  have h' : x + (y + 1) = x + y + 1 := by omega
  have h'' : x + 1 + y = x + y + 1 := by omega
  rw [h, h', h'']
  simp only [show x + 1 + 1 = x + 2 by omega,
    show x + 1 + 2 = x + 3 by omega, show x + 1 + 3 = x + 4 by omega,
    show y + 1 + 2 = y + 3 by omega]
  rw [Nat.choose_succ_succ' (x + y + 1) x,
    Nat.choose_succ_succ' (x + y + 1 + 1) (y + 2),
    Nat.choose_succ_succ' (x + y + 1) (x + 1),
    Nat.choose_succ_succ' (x + y + 1) (x + 2),
    Nat.choose_succ_succ' (x + y + 1) (x + 3)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

/-- The closed form has the required quadratic boundary. -/
theorem cap_bottom (x : ℕ) : cap x 0 = 4 + (x + 1).choose 2 := by
  simp [cap, binom_eq, Nat.choose_eq_zero_of_lt]

/-- The closed form has the required cubic boundary in Newton coordinates. -/
theorem cap_left (y : ℕ) :
    cap 0 y = 4 + 3 * y + 2 * y.choose 2 + y.choose 3 := by
  simp [cap, binom_eq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The degree profile sums to the cubic edge throughout the checked range. -/
theorem cubic_edge_check : (List.range 76).all (fun y => decide
    (((List.range (y + 3)).map (fun a => thirdGrade a (y + 3))).sum = cap 0 y)) =
    true := by
  decide +kernel

/-- A Pascal majorant follows from its two edges; no polynomial input is hidden. -/
theorem cap_bounds (T : ℕ → ℕ → ℕ)
    (hleft : ∀ y, T 0 y ≤ cap 0 y) (hbottom : ∀ x, T x 0 ≤ cap x 0)
    (hstep : ∀ x y, T (x + 1) (y + 1) ≤ T x (y + 1) + T (x + 1) y) :
    ∀ x y, T x y ≤ cap x y := by
  intro x
  induction x with
  | zero => exact hleft
  | succ x ih =>
    intro y
    induction y with
    | zero => exact hbottom (x + 1)
    | succ y jh =>
      exact le_trans (hstep x y) (by rw [cap_pascal]; exact Nat.add_le_add (ih _) jh)

def budget : ℕ := 154095187621958656428822154526901524485

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Both new dimension splits pass the high- and small-degree comparisons. -/
theorem sector_comparisons :
    cap 57 71 = 152675511774517861051832667862599092400 ∧
    cap 70 58 = 147791243809522453666053950464681636800 ∧
    cap 57 71 < budget ∧ cap 70 58 < budget ∧
    binom 137 73 / 74 < budget ∧ binom 137 60 / 61 < budget := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The balanced split remains above budget: this is not a sum-134 proof. -/
theorem balanced_obstruction :
    cap 63 65 = 279201716729445965042280074311722647250 ∧
    budget < cap 63 65 := by
  decide +kernel

#print axioms rank_four_three
#print axioms thirdGrade_step
#print axioms thirdGrade_bound
#print axioms cap_pascal
#print axioms cap_bottom
#print axioms cap_left
#print axioms cubic_edge_check
#print axioms cap_bounds
#print axioms sector_comparisons
#print axioms balanced_obstruction

end ProximityGap.PrizeSandwich
