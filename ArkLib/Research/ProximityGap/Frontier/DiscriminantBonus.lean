/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral gain from a fractional root weight

For weights in the unit interval a fractional term makes the diagonal
sum of squares strictly smaller than the total. In the weight-two
discriminant inequality this saves one integral order. The supporting
line of slope reciprocal to ⌊2u/3⌋ gives a uniform three-eighths gain
per such site for every degree u at least two.
-/

namespace ProximityGap.DiscriminantBonus

open Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Ordered sum of minima omitting the diagonal. -/
def pairMin (S : Finset ι) (w : ι → R) : R :=
  (∑ i ∈ S, ∑ j ∈ S, min (w i) (w j)) - ∑ i ∈ S, w i

/-- Pair products give a lower bound on the ordered pair cost. -/
theorem product_bound (S : Finset ι) (w : ι → R)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i ∈ S, w i) ^ 2 - (∑ i ∈ S, w i * w i) ≤ pairMin S w := by
  classical
  unfold pairMin
  rw [sq, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, ← sum_erase_eq_sub (f := fun j => w i * w j) hi]
  have he := sum_erase_eq_sub (s := S) (f := fun j => min (w i) (w j)) hi
  rw [min_self] at he
  rw [← he]
  refine sum_le_sum fun j hj => ?_
  have hj' := (mem_erase.mp hj).2
  exact le_min (mul_le_of_le_one_right (hw i hi).1 (hw j hj').2)
    (mul_le_of_le_one_left (hw j hj').1 (hw i hi).2)

/-- The positive weights represent the roots over the selected ordinate.
If their number exceeds their sum, some normalized weight is fractional. -/
theorem fractional_of_count (S : Finset ι) (w : ι → R)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) {M U : ℕ}
    (hm : (M : R) = ∑ i ∈ S, w i)
    (hu : U = (S.filter fun i => 0 < w i).card) (h : M < U) :
    ∃ i ∈ S, 0 < w i ∧ w i < 1 := by
  by_contra hno
  have he : ∀ i ∈ S, w i = if 0 < w i then 1 else 0 := by
    intro i hi
    split
    · next hp => exact le_antisymm (hw i hi).2 (le_of_not_gt fun ht => hno ⟨i,hi,hp,ht⟩)
    · next hp => exact le_antisymm (le_of_not_gt hp) (hw i hi).1
  have hlt : (M : R) < (U : R) := Nat.cast_lt.mpr h
  rw [hm, hu, sum_congr rfl he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hlt
  exact lt_irrefl _ hlt

/-- Strict inequality whenever some weight is fractional. -/
theorem fractional_strict (S : Finset ι) (w : ι → R)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) {M : R} (hm : M = ∑ i ∈ S, w i)
    (hf : ∃ i ∈ S, 0 < w i ∧ w i < 1) :
    M * (M - 1) < pairMin S w := by
  obtain ⟨i, hi, hp, hl⟩ := hf
  have hs : (∑ j ∈ S, w j * w j) < ∑ j ∈ S, w j := by
    refine sum_lt_sum (fun j hj => mul_le_of_le_one_right (hw j hj).1 (hw j hj).2) ?_
    exact ⟨i, hi, (mul_lt_mul_of_pos_left hl hp).trans_eq (mul_one _)⟩
  rw [hm, mul_sub, mul_one, ← sq]
  exact (sub_lt_sub_left hs _).trans_le (product_bound S w hw)

/-- Since M(M−1) is even, a strict improvement costs an entire extra order. -/
theorem integral_rounding {m c : ℕ} (h : (m : R) * (m - 1 : R) < 2 * (c : R)) :
    m * (m - 1) / 2 + 1 ≤ c := by
  have h' : m * (m - 1) < 2 * c := by
    apply (Nat.cast_lt (α := R)).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    cases m with
    | zero => simpa using h
    | succ m => rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h
  omega

/-- A site with excess fibre multiplicity gains one order in the
discriminant. Only the root-count identities and the upper bound by the
doubled discriminant valuation are supplied. -/
theorem site_bonus (S : Finset ι) (w : ι → R) {m u c : ℕ}
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hm : (m : R) = ∑ i ∈ S, w i)
    (hu : u = (S.filter fun i => 0 < w i).card)
    (ho : pairMin S w ≤ 2 * (c : R)) :
    m * (m - 1) / 2 + (if m < u then 1 else 0) ≤ c := by
  split
  · next h => exact integral_rounding ((fractional_strict S w hw hm
      (fractional_of_count S w hw hm hu h)).trans_le ho)
  · have hs : (∑ i ∈ S, w i * w i) ≤ ∑ i ∈ S, w i :=
      sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi).1 (hw i hi).2
    have h : (m : R) * (m - 1 : R) ≤ 2 * (c : R) := by
      rw [hm, mul_sub, mul_one, ← sq]
      exact (sub_le_sub_left hs _).trans ((product_bound S w hw).trans ho)
    have h' : m * (m - 1) ≤ 2 * c := by
      apply (Nat.cast_le (α := R)).mp
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      cases m with
      | zero => simpa using h
      | succ m => rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h
    omega

/-- The supporting line can be chosen uniformly across all degrees.
Here k = u−1 and the slope is 1/t. -/
private theorem slope_cost {k t b : ℕ} (hk : 0 < k) (ht : t = (2 * k + 2) / 3)
    (hb : b ≤ 1) :
    4 * t * (t + 1) + 3 * t * b + 2 * k * (k + 1) ≤ 6 * t * (k + 1) + 8 * b := by
  have h : (4 : ℤ) * t * (t + 1) + 3 * t * b + 2 * k * (k + 1) ≤
      6 * t * (k + 1) + 8 * b := by
    rcases (show (b : ℤ) = 0 ∨ (b : ℤ) = 1 by omega) with h | h
    · rw [h]
      have h₁ : 0 ≤ (k : ℤ) - t := by omega
      have h₂ : 0 ≤ 2 * (t : ℤ) - k - 1 := by omega
      linarith only [mul_nonneg h₁ h₂]
    · rw [h]
      let z : ℤ := ↑(k / 3)
      have cases : ((k : ℤ) = 3*z ∧ (t : ℤ) = 2*z) ∨
          ((k : ℤ) = 3*z+1 ∧ (t : ℤ) = 2*z+1) ∨
          ((k : ℤ) = 3*z+2 ∧ (t : ℤ) = 2*z+2) := by
        unfold z
        omega
      rcases cases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        rw [h₁, h₂] <;> linarith only [sq_nonneg (z-1), sq_nonneg (z-2)]
  exact_mod_cast h

private theorem tangent {m t c b : ℕ} (h : m * (m - 1) / 2 + b ≤ c) :
    2 * t * m + 2 * b ≤ t * (t + 1) + 2 * c := by
  have hcost : m * m + 2 * b ≤ 2 * c + m := by
    have he := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hm : m * (m - 1) + m = m * m := by
      cases m with
      | zero => simp
      | succ m => rw [Nat.succ_sub_one]; ring
    omega
  have hc : (m : ℤ) * m + 2 * b ≤ 2 * c + m := by exact_mod_cast hcost
  have hl : (2 : ℤ) * t * m + 2 * b ≤ t * (t + 1) + 2 * c := by
    by_cases hmt : m ≤ t
    · have h₁ : 0 ≤ (t : ℤ) - m := by omega
      have h₂ : 0 ≤ (t : ℤ) + 1 - m := by omega
      linarith only [hc, mul_nonneg h₁ h₂]
    · have h₁ : 0 ≤ (m : ℤ) - t := by omega
      have h₂ : 0 ≤ (m : ℤ) - t - 1 := by omega
      linarith only [hc, mul_nonneg h₁ h₂]
  exact_mod_cast hl

/-- The local line needs only an integral multiplicity and the one-order bonus. -/
theorem supporting_line {k t m c b : ℕ} (hk : 0 < k) (ht : t = (2*k+2)/3)
    (hb : b ≤ 1) (hc : m * (m - 1) / 2 + b ≤ c) :
    t * (8 * m + 3 * b) + 2 * k * (k + 1) ≤ 6 * t * (k + 1) + 8 * c := by
  linarith only [slope_cost hk ht hb, tangent (t := t) hc]

/-- With u = k+1, this is ∑ (M + 3/8 [U > M]) ≤ 3nH/(4D),
with denominators cleared. The degree bound and one local inequality
per site are inputs, with no upper cutoff on the degree. -/
theorem sum_bonus (sites : Finset ι) (M U ord : ι → ℕ) {H D k : ℕ}
    (hk : 0 < k) (hn : 4 * D ≤ sites.card) (hh : (k + 1) * D ≤ H)
    (ho : ∀ i ∈ sites, M i * (M i - 1) / 2 + (if M i < U i then 1 else 0) ≤ ord i)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    D * (∑ i ∈ sites, (8 * M i + 3 * (if M i < U i then 1 else 0))) ≤
      6 * sites.card * H := by
  let t := (2*k+2)/3
  have ht : 0 < t := by unfold t; omega
  have hb : 2 * k ≤ 3 * t := by unfold t; omega
  let m (i : ι) := 8 * M i + 3 * (if M i < U i then 1 else 0)
  have hlocal (i : ι) (hi : i ∈ sites) :
      t * m i + 2 * k * (k + 1) ≤ 6 * t * (k + 1) + 8 * ord i :=
    supporting_line hk rfl (by split <;> decide) (ho i hi)
  have hs := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, ← mul_sum] at hs
  simp only [nsmul_eq_mul, Nat.cast_id] at hs
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hc : ∑ i ∈ sites, ord i ≤ k * (k + 1) * D + 2 * k * x := by
    apply Nat.le_of_add_le_add_right (b := k * (k + 1) * D)
    exact hdeg.trans_eq (by ring)
  have hs' : t * (∑ i ∈ sites, m i) ≤ sites.card * (6 * t * (k + 1)) + 16 * k * x := by
    apply Nat.le_of_add_le_add_right (b := sites.card * (2 * k * (k + 1)))
    calc
      _ ≤ _ := hs
      _ ≤ sites.card * (6 * t * (k + 1)) + 8 * (k * (k + 1) * D + 2 * k * x) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
      _ = sites.card * (6 * t * (k + 1)) + 16 * k * x + 4 * D * (2 * k * (k + 1)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _
  have hcoef : 16 * D * k ≤ t * (6 * sites.card) := by
    calc
      _ = 2 * (2 * k) * (4 * D) := by ring
      _ ≤ 2 * (3 * t) * sites.card := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hn
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = D * (t * (∑ i ∈ sites, m i)) := by unfold m; ring
    _ ≤ _ := Nat.mul_le_mul_left D hs'
    _ = D * (sites.card * (6 * t * (k + 1))) + 16 * D * k * x := by ring
    _ ≤ D * (sites.card * (6 * t * (k + 1))) + t * (6 * sites.card) * x :=
      Nat.add_le_add_left (Nat.mul_le_mul_right x hcoef) _
    _ = _ := by ring

/-- Weight at scale two, including roots away from the selected ordinate. -/
def weight (v : R) : R := min 1 (2 * max 0 v)

private theorem adjusted_min {x y d : R} (h : min x y ≤ d) :
    min (weight x) (weight y) ≤ 2 * (d + max 0 (-x) + max 0 (-y)) := by
  have hx := le_max_left (0 : R) (-x)
  have hy := le_max_left (0 : R) (-y)
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy] at h
    refine (min_le_left _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)))
    · linarith only [h, hy, le_max_right (0 : R) (-x)]
    · linarith only [h, hx, hy]
  · rw [min_eq_right hyx] at h
    refine (min_le_right _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity)))
    · linarith only [h, hx, le_max_right (0 : R) (-y)]
    · linarith only [h, hx, hy]

/-- From difference valuations and the leading coefficient correction to
the local cost. The two count identities and the discriminant valuation
upper bound are explicit hypotheses. -/
theorem discriminant (S : Finset ι) (v : ι → R) (d : ι → ι → R)
    {lead : R} {M U ord : ℕ}
    (hd : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → min (v i) (v j) ≤ d i j)
    (hbase : lead = ∑ i ∈ S, max 0 (-v i))
    (hm : (M : R) = ∑ i ∈ S, weight (v i))
    (hu : U = (S.filter fun i => 0 < v i).card)
    (ho : (∑ i ∈ S, ∑ j ∈ S, d i j) - (∑ i ∈ S, d i i) +
      2 * ((S.card : R) - 1) * lead ≤ ord) :
    M * (M - 1) / 2 + (if M < U then 1 else 0) ≤ ord := by
  classical
  let w (i : ι) := weight (v i)
  have hw (i : ι) (_ : i ∈ S) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨le_min zero_le_one (mul_nonneg (by positivity) (le_max_left _ _)), min_le_left _ _⟩
  have hu' : U = (S.filter fun i => 0 < w i).card := by
    simp [w, weight, mul_pos_iff_of_pos_left (show (0 : R) < 2 by positivity), hu]
  refine site_bonus S w hw hm hu' ?_
  let e (i j : ι) := 2 * (d i j + max 0 (-v i) + max 0 (-v j))
  calc
    pairMin S w ≤ (∑ i ∈ S, ∑ j ∈ S, e i j) - ∑ i ∈ S, e i i := by
      unfold pairMin
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      have he := sum_erase_eq_sub (s := S) (f := fun j => min (w i) (w j)) hi
      rw [min_self] at he
      rw [← he, ← sum_erase_eq_sub (f := e i) hi]
      refine sum_le_sum fun j hj => ?_
      exact adjusted_min (hd i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
    _ = 2 * ((∑ i ∈ S, ∑ j ∈ S, d i j) - (∑ i ∈ S, d i i) +
        2 * ((S.card : R) - 1) * lead) := by
      simp only [e, hbase, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    _ ≤ 2 * (ord : R) := mul_le_mul_of_nonneg_left ho (by positivity)

/-- The tangent at k = u−1 bounds the positive part of 2M−u. The
integral scale L may in particular be two or three. -/
theorem sum_shift (sites : Finset ι) (M ord : ι → ℕ) {H D k L : ℕ}
    (hk : 0 < k)
    (ho : ∀ i ∈ sites, M i * (M i - 1) ≤ L * ord i)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    (∑ i ∈ sites, (2 * M i - (k + 1))) ≤ L * (2 * H - (k + 1) * D) := by
  have hl (i : ι) (hi : i ∈ sites) :
      k * (2 * M i - (k + 1)) ≤ L * ord i := by
    have h := tangent (m := M i) (t := k) (c := M i * (M i - 1) / 2) (b := 0) (by simp)
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    linarith only [h, Nat.div_mul_le_self (M i * (M i - 1)) 2, ho i hi]
  have hs := sum_le_sum hl
  rw [← mul_sum, ← mul_sum] at hs
  have hc : (∑ i ∈ sites, ord i) ≤ k * (2 * H - (k + 1) * D) := by
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    linarith only [hdeg]
  apply Nat.le_of_mul_le_mul_left _ hk
  exact hs.trans ((Nat.mul_le_mul_left L hc).trans_eq (by ring))

/-- Subtract 2u from the local line and clip at zero. The residual
intercept stays nonnegative because k ≤ 2t. -/
private theorem clipped_line {k t m c b : ℕ} (hk : 0 < k) (ht : t = (2*k+2)/3)
    (hb : b ≤ 1) (hc : m * (m - 1) / 2 + b ≤ c) :
    t * (8 * m + 3 * b - 2 * (k + 1)) + 2 * k * (k + 1) ≤
      4 * t * (k + 1) + 8 * c := by
  rcases le_total (8 * m + 3 * b) (2 * (k + 1)) with h | h
  · rw [Nat.sub_eq_zero_of_le h, mul_zero, zero_add]
    exact (Nat.mul_le_mul_right (k + 1) (show 2 * k ≤ 4 * t by omega)).trans
      (Nat.le_add_right _ _)
  · have hx := congrArg (t * ·) (Nat.sub_add_cancel h)
    linarith only [hx, supporting_line hk ht hb hc]

/-- The shifted weight-two estimate at arbitrary degree u = k+1. Only
the excess H−uD is charged in addition to the baseline 4nu. -/
theorem sum_bonus_shift (sites : Finset ι) (M U ord : ι → ℕ) {H D k : ℕ}
    (hk : 0 < k) (hn : 4 * D ≤ sites.card) (hh : (k + 1) * D ≤ H)
    (ho : ∀ i ∈ sites, M i * (M i - 1) / 2 + (if M i < U i then 1 else 0) ≤ ord i)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    (∑ i ∈ sites, (8 * M i + 3 * (if M i < U i then 1 else 0) - 2 * (k + 1))) ≤
      4 * sites.card * (k + 1) + 24 * (H - (k + 1) * D) := by
  let t := (2*k+2)/3
  have ht : 0 < t := by unfold t; omega
  have hb : 2 * k ≤ 3 * t := by unfold t; omega
  let m (i : ι) := 8 * M i + 3 * (if M i < U i then 1 else 0) - 2 * (k + 1)
  have hlocal (i : ι) (hi : i ∈ sites) :
      t * m i + 2 * k * (k + 1) ≤ 4 * t * (k + 1) + 8 * ord i :=
    clipped_line hk rfl (by split <;> decide) (ho i hi)
  have hs := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, ← mul_sum] at hs
  simp only [nsmul_eq_mul, Nat.cast_id] at hs
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_sub_cancel_left]
  change (∑ i ∈ sites, m i) ≤ _
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith only [hs, hdeg, Nat.mul_le_mul_right (2 * k * (k + 1)) hn,
    Nat.mul_le_mul_right x hb]

#print axioms sum_shift
#print axioms sum_bonus_shift
#print axioms discriminant
#print axioms supporting_line
#print axioms sum_bonus
#print axioms product_bound
#print axioms fractional_of_count
#print axioms fractional_strict
#print axioms integral_rounding
#print axioms site_bonus
end ProximityGap.DiscriminantBonus
