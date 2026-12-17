/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted order bounds from polar intersections

Use a single finite set of labels at one rank level. A factor can be
controlled by a capped regular part and a proper intersection, or by
its second factorial moment. The latter bound allows arbitrary overlap
of the factors. The geometric intersection prices, the numerical tests
on these prices and the pointwise order inequality are inputs.
-/

set_option autoImplicit false

noncomputable section
namespace ProximityGap.McaPolarMoments

open Finset

variable {α ι : Type*}

/-- Weighted sum of the orders on a set of labels. The weights sum
to one on the whole selected set, but need not on its subsets. -/
def mean (A : Finset α) (w : α → ℝ) (s : α → ℕ) : ℝ :=
  ∑ a ∈ A, w a * (s a : ℝ)

/-- The moving intersection pays the square of the residual order. -/
def second (A : Finset α) (w : α → ℝ) (s : α → ℕ) : ℝ :=
  ∑ a ∈ A, w a * (s a : ℝ) ^ 2

/-- The polar pays the second falling factorial of the order. -/
def polar (A : Finset α) (w : α → ℝ) (s : α → ℕ) : ℝ :=
  ∑ a ∈ A, w a * ((s a * (s a - 1) : ℕ) : ℝ)

variable {A : Finset α} {w : α → ℝ} {s : α → ℕ}

theorem mean_sq_le_second (hw : ∀ a ∈ A, 0 ≤ w a) (hA : ∑ a ∈ A, w a = 1)
    (s : α → ℕ) : mean A w s ^ 2 ≤ second A w s := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul A
    (r := fun a => w a * (s a : ℝ)) (g := fun a => w a * (s a : ℝ) ^ 2)
    hw (fun a ha => mul_nonneg (hw a ha) (sq_nonneg _))
    (fun a _ => le_of_eq (by ring))
  rw [hA, one_mul] at h
  exact h

theorem polar_eq (A : Finset α) (w : α → ℝ) (s : α → ℕ) :
    polar A w s = second A w s - mean A w s := by
  unfold polar second mean
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  cases s a with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]
    ring

/-- On the increasing branch of the quadratic, the polar payment
alone bounds the first moment. -/
theorem first_of_polar (hw : ∀ a ∈ A, 0 ≤ w a) (hA : ∑ a ∈ A, w a = 1)
    {p c : ℝ} (hp : polar A w s ≤ p) (hc : 1 ≤ c) (ht : p ≤ c * (c - 1)) :
    mean A w s ≤ c := by
  rw [polar_eq] at hp
  by_contra! h
  have hpos := mul_pos (sub_pos.mpr h) (show 0 < mean A w s + c - 1 by linarith)
  linarith only [hpos, mean_sq_le_second hw hA s, hp, ht]

/-- Regular labels have order at most one. The complement may
include ramified simple points as well as singular points. -/
theorem first_of_clip [DecidableEq α] (hw : ∀ a ∈ A, 0 ≤ w a)
    {R : Finset α} (hR : R ⊆ A) (hs : ∀ a ∈ R, s a ≤ 1)
    {c p : ℝ} (hcap : ∑ a ∈ R, w a ≤ c - p) (hproper : mean (A \ R) w s ≤ p) :
    mean A w s ≤ c := by
  have hreg : mean R w s ≤ ∑ a ∈ R, w a := by
    refine sum_le_sum fun a ha => mul_le_of_le_one_right (hw a (hR ha)) ?_
    exact_mod_cast hs a ha
  have hsplit : mean (A \ R) w s + mean R w s = mean A w s :=
    sum_sdiff hR
  linarith only [hreg, hsplit, hcap, hproper]

/-- Use either polar graph above the breakpoint. Here ℓ is the
linear price per unit of normalized degree y and E is the enlarged
one-slot price at y. -/
theorem first_moment [DecidableEq α] (hw : ∀ a ∈ A, 0 ≤ w a)
    (hA : ∑ a ∈ A, w a = 1) {ℓ y E u T β : ℝ} (hy : 0 < y)
    (hsmall : y < u → ∃ R ⊆ A, (∀ a ∈ R, s a ≤ 1) ∧
      (∑ a ∈ R, w a) ≤ ℓ * y - T * E ^ 4 ∧ mean (A \ R) w s ≤ T * E ^ 4)
    (hlarge : u ≤ y → 1 ≤ ℓ * y ∧
      polar A w s ≤ min (T * E ^ 5) (β * y ^ 2) ∧
      (T * E ^ 5 / y ≤ ℓ ^ 2 * y - ℓ ∨ β * y ≤ ℓ ^ 2 * y - ℓ)) :
    mean A w s ≤ ℓ * y := by
  rcases lt_or_ge y u with h | h
  · obtain ⟨R, hR, hs, hcap, hproper⟩ := hsmall h
    exact first_of_clip hw hR hs hcap hproper
  obtain ⟨hc, hp, ht⟩ := hlarge h
  refine first_of_polar hw hA hp hc ?_
  rcases ht with h₁ | h₂
  · exact min_le_of_left_le (by linarith only [(div_le_iff₀ hy).mp h₁])
  · exact min_le_of_right_le (by linarith only [mul_le_mul_of_nonneg_right h₂ hy.le])

variable {G : Finset ι} {m : ι → ℕ} {ord : ι → α → ℕ} {t : α → ℕ}
  {L r : ℕ} {ℓ β z x V : ℝ} {y : ι → ℝ}

/-- The same label weights are used for every factor and for the
residual system. No independence of the orders is required. -/
theorem average_order (hw : ∀ a ∈ A, 0 ≤ w a) (hA : ∑ a ∈ A, w a = 1)
    (hord : ∀ a ∈ A, L ≤ (∑ i ∈ G, m i * ord i a) + t a) :
    (L : ℝ) ≤ (∑ i ∈ G, (m i : ℝ) * mean A w (ord i)) + mean A w t := by
  calc
    (L : ℝ) = ∑ a ∈ A, w a * (L : ℝ) := by rw [← sum_mul, hA, one_mul]
    _ ≤ ∑ a ∈ A, w a * ((∑ i ∈ G, (m i : ℝ) * (ord i a : ℝ)) + (t a : ℝ)) := by
      refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha)
      simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using
        (Nat.cast_le (α := ℝ)).mpr (hord a ha)
    _ = _ := by
      simp only [mean, mul_add, mul_sum, sum_add_distrib]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
      ring

/-- The fourth root from the moving intersection lower bound. -/
def moving (r : ℕ) (x V : ℝ) : ℝ := √(√(120 * (r : ℝ) * x ^ 3 / V))

/-- Summing the first moments with the gcd multiplicities and applying
weighted Cauchy to the residual gives the level bound. -/
theorem level_bound (hw : ∀ a ∈ A, 0 ≤ w a) (hA : ∑ a ∈ A, w a = 1)
    (hord : ∀ a ∈ A, L ≤ (∑ i ∈ G, m i * ord i a) + t a)
    (hℓ : 0 ≤ ℓ) (hfixed : ∑ i ∈ G, (m i : ℝ) * y i ≤ z - x)
    (hfirst : ∀ i ∈ G, mean A w (ord i) ≤ ℓ * y i)
    (hsecond : second A w t ≤ β * (x ^ 2 - moving r x V)) :
    (L : ℝ) ≤ ℓ * (z - x) + √(β * (x ^ 2 - moving r x V)) := by
  refine (average_order hw hA hord).trans (add_le_add ?_
    (Real.le_sqrt_of_sq_le ((mean_sq_le_second hw hA t).trans hsecond)))
  calc
    _ ≤ ∑ i ∈ G, (m i : ℝ) * (ℓ * y i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfirst i hi) (Nat.cast_nonneg _)
    _ = ℓ * ∑ i ∈ G, (m i : ℝ) * y i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hfixed hℓ

/-- The residual demand per unit of remaining degree, clipped at zero. -/
def demand (L : ℕ) (ℓ z x : ℝ) : ℝ := max 0 (ℓ - (ℓ * z - (L : ℝ)) / x)

private theorem demand_sq (hx : 0 < x)
    (hcost : 0 ≤ β * (x ^ 2 - moving r x V))
    (hL : (L : ℝ) ≤ ℓ * (z - x) + √(β * (x ^ 2 - moving r x V))) :
    x ^ 2 * demand L ℓ z x ^ 2 ≤ β * (x ^ 2 - moving r x V) := by
  have h : x * demand L ℓ z x ≤ √(β * (x ^ 2 - moving r x V)) := by
    unfold demand
    rw [mul_max_of_nonneg _ _ hx.le, mul_zero, max_le_iff]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [mul_sub, mul_div_cancel₀ _ hx.ne']
    linarith only [hL]
  have hq : 0 ≤ demand L ℓ z x := le_max_left _ _
  rw [← mul_pow, ← Real.sq_sqrt hcost]
  exact pow_le_pow_left₀ (mul_nonneg hx.le hq) h 2

private theorem moving_fourth (hx : 0 < x) (hV : 0 < V) (r : ℕ) :
    moving r x V ^ 4 = 120 * (r : ℝ) * x ^ 3 / V := by
  have h : 0 ≤ 120 * (r : ℝ) * x ^ 3 / V :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (pow_nonneg hx.le _)) hV.le
  unfold moving
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h]

/-- Solve the level bound for the rank. Nonnegativity of the radical
input is recorded separately since real square root is total. -/
theorem rank_of_level (hx : 0 < x) (hV : 0 < V) (hb : 0 < β)
    (hcost : 0 ≤ β * (x ^ 2 - moving r x V))
    (hL : (L : ℝ) ≤ ℓ * (z - x) + √(β * (x ^ 2 - moving r x V))) :
    demand L ℓ z x ≤ √β ∧
      (r : ℝ) ≤ V * x ^ 5 * (1 - demand L ℓ z x ^ 2 / β) ^ 4 / 120 := by
  have h := demand_sq hx hcost hL
  have hm : 0 ≤ moving r x V := Real.sqrt_nonneg _
  constructor
  · apply Real.le_sqrt_of_sq_le
    apply le_of_mul_le_mul_left _ (pow_pos hx 2)
    linarith only [h, mul_nonneg hb.le hm]
  have h₁ : moving r x V ≤ x ^ 2 * (1 - demand L ℓ z x ^ 2 / β) := by
    rw [mul_sub, mul_one, ← mul_div_assoc, le_sub_comm, div_le_iff₀ hb]
    exact h.trans_eq (mul_comm _ _)
  have h₂ := pow_le_pow_left₀ hm h₁ 4
  rw [moving_fourth hx hV, div_le_iff₀ hV] at h₂
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 120)]
  apply le_of_mul_le_mul_right _ (pow_pos hx 3)
  linarith only [h₂]

/-- Complete finite implication for a single nonzero level, including
the strict cutoff. Each factor has its own regular subset below the
breakpoint. Above it, either numerical test suffices. The normalized
weights and the underlying labels are shared throughout. -/
theorem rank_bound [DecidableEq α] {E : ι → ℝ} {u T : ℝ}
    (hw : ∀ a ∈ A, 0 ≤ w a) (hA : ∑ a ∈ A, w a = 1)
    (hord : ∀ a ∈ A, L ≤ (∑ i ∈ G, m i * ord i a) + t a)
    (hx : 0 < x) (hV : 0 < V) (hb : 0 < β) (hℓ : 0 < ℓ) (hgap : β < ℓ ^ 2)
    (hy : ∀ i ∈ G, 0 < y i) (hfixed : ∑ i ∈ G, (m i : ℝ) * y i ≤ z - x)
    (hsmall : ∀ i ∈ G, y i < u → ∃ R ⊆ A, (∀ a ∈ R, ord i a ≤ 1) ∧
      (∑ a ∈ R, w a) ≤ ℓ * y i - T * E i ^ 4 ∧ mean (A \ R) w (ord i) ≤ T * E i ^ 4)
    (hlarge : ∀ i ∈ G, u ≤ y i → 1 ≤ ℓ * y i ∧
      polar A w (ord i) ≤ min (T * E i ^ 5) (β * y i ^ 2) ∧
      (T * E i ^ 5 / y i ≤ ℓ ^ 2 * y i - ℓ ∨ β * y i ≤ ℓ ^ 2 * y i - ℓ))
    (hsecond : second A w t ≤ β * (x ^ 2 - moving r x V)) :
    x ≤ z ∧ (L : ℝ) < ℓ * z ∧ demand L ℓ z x ≤ √β ∧
      (r : ℝ) ≤ V * x ^ 5 * (1 - demand L ℓ z x ^ 2 / β) ^ 4 / 120 := by
  have hfirst : ∀ i ∈ G, mean A w (ord i) ≤ ℓ * y i := fun i hi =>
    first_moment hw hA (hy i hi) (hsmall i hi) (hlarge i hi)
  have hL := level_bound hw hA hord hℓ.le hfixed hfirst hsecond
  have hcost := (sq_nonneg _).trans ((mean_sq_le_second hw hA t).trans hsecond)
  have hr := rank_of_level hx hV hb hcost hL
  refine ⟨?_, ?_, hr⟩
  · exact sub_nonneg.mp ((sum_nonneg fun i hi =>
      mul_nonneg (Nat.cast_nonneg _) (hy i hi).le).trans hfixed)
  · have hroot : √β < ℓ := (Real.sqrt_lt' hℓ).mpr hgap
    have hq : ℓ - (ℓ * z - (L : ℝ)) / x < ℓ :=
      lt_of_le_of_lt (le_max_right _ _) (hr.1.trans_lt hroot)
    have hd : 0 < (ℓ * z - (L : ℝ)) / x := by linarith only [hq]
    rw [lt_div_iff₀ hx, zero_mul] at hd
    exact sub_pos.mp hd

#print axioms first_of_polar
#print axioms first_moment
#print axioms level_bound
#print axioms rank_of_level
#print axioms rank_bound

end ProximityGap.McaPolarMoments
