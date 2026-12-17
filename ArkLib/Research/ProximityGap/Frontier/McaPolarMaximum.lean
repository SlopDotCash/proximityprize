/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaPolarMoments
import Mathlib.Tactic.Positivity

/-! # Maximum of the polar rank bound

An algebraic proof covers the zero-demand branch and the positive branch
at once. At the proposed maximum, supporting the quadratic by its tangent
reduces the claim to the arithmetic-geometric mean inequality with weights
one and four. Root enclosures then give a bound using rational operations.
-/

set_option autoImplicit false

noncomputable section
namespace ProximityGap.McaPolarMaximum

open McaPolarMoments

variable {ℓ β x z q X p : ℝ} {L : ℕ}

/-- The sign polynomial for the positive branch. -/
def slope (ℓ β q : ℝ) := 3 * q ^ 2 - 8 * ℓ * q + 5 * β

/-- The smaller root of the sign polynomial. -/
def critical (ℓ β : ℝ) := (4 * ℓ - √(16 * ℓ ^ 2 - 15 * β)) / 3

theorem critical_spec (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) :
    0 < critical ℓ β ∧ critical ℓ β < ℓ ∧ slope ℓ β (critical ℓ β) = 0 ∧
      critical ℓ β ^ 2 < β := by
  have hd : 0 < 16 * ℓ ^ 2 - 15 * β := by linarith
  have h₁ : ℓ < √(16 * ℓ ^ 2 - 15 * β) :=
    (Real.lt_sqrt hℓ.le).mpr (by linarith)
  have h₂ : √(16 * ℓ ^ 2 - 15 * β) < 4 * ℓ :=
    (Real.sqrt_lt' (by positivity)).mpr (by linarith)
  have hc : 0 < critical ℓ β := by unfold critical; linarith
  have hu : critical ℓ β < ℓ := by unfold critical; linarith
  have he : slope ℓ β (critical ℓ β) = 0 := by
    unfold slope critical
    linarith only [Real.sq_sqrt hd.le]
  refine ⟨hc, hu, he, ?_⟩
  unfold slope at he
  linarith only [he, mul_pos hc (sub_pos.mpr hu)]

private theorem slope_anti {a b : ℝ} (hab : a ≤ b) (hb : b < ℓ) (hℓ : 0 < ℓ) :
    slope ℓ β b ≤ slope ℓ β a := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 8 * ℓ - 3 * (a + b) by linarith)
  unfold slope
  linarith only [h]

private theorem amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + 4 * b ≤ 5 * c) :
    a * b ^ 4 ≤ c ^ 5 := by
  have h₁ : 0 ≤ (a - b) ^ 2 *
      (a ^ 3 + 22 * a ^ 2 * b + 203 * a * b ^ 2 + 1024 * b ^ 3) := by positivity
  have h₂ := pow_le_pow_left₀ (by positivity) h 5
  linarith only [h₁, h₂]

/-- Algebraic optimality criterion. The tangent point has exact demand,
and the sign polynomial there points toward the allowed endpoint or is zero. -/
private theorem tangent (hx : 0 < x) (hp : 0 ≤ p) (hpb : p ^ 2 < β)
    (hqb : q ^ 2 ≤ β) (hq : ℓ * (x - X) + X * p ≤ x * q)
    (hs : (x - X) * slope ℓ β p ≤ 0) :
    x ^ 5 * (β - q ^ 2) ^ 4 ≤ X ^ 5 * (β - p ^ 2) ^ 4 := by
  have h : x * (β - p ^ 2) + 4 * (x * (β - q ^ 2)) ≤ 5 * (X * (β - p ^ 2)) := by
    unfold slope at hs
    linarith only [hs, mul_le_mul_of_nonneg_left hq hp, mul_nonneg hx.le (sq_nonneg (q - p))]
  have ht := amgm (mul_nonneg hx.le (sub_nonneg.mpr hpb.le))
    (mul_nonneg hx.le (sub_nonneg.mpr hqb)) h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hpb)
  linarith only [ht]

/-- Available degree at a proposed critical value c. -/
def width (L : ℕ) (ℓ z c : ℝ) := min z ((ℓ * z - (L : ℝ)) / (ℓ - c))

/-- The demand at the proposed maximum. -/
def peak (L : ℕ) (z c : ℝ) := min ((L : ℝ) / z) c

private theorem point_spec {c : ℝ} (hz : 0 < z) (hL : (L : ℝ) < ℓ * z)
    (hc : 0 < c) (hu : c < ℓ) :
    0 < width L ℓ z c ∧ width L ℓ z c ≤ z ∧
    0 ≤ peak L z c ∧ peak L z c ≤ c ∧
    width L ℓ z c * peak L z c = ℓ * width L ℓ z c - (ℓ * z - (L : ℝ)) ∧
    (width L ℓ z c = z ∨ peak L z c = c) := by
  have hd := sub_pos.mpr hu
  refine ⟨lt_min hz (div_pos (sub_pos.mpr hL) hd), min_le_left _ _,
    le_min (div_nonneg (Nat.cast_nonneg _) hz.le) hc.le, min_le_right _ _, ?_⟩
  unfold width peak
  rcases le_total ((L : ℝ) / z) c with h | h
  · have h₁ : z ≤ (ℓ * z - (L : ℝ)) / (ℓ - c) :=
      (le_div_iff₀ hd).mpr (by linarith only [(div_le_iff₀ hz).mp h])
    rw [min_eq_left h, min_eq_left h₁, mul_div_cancel₀ _ hz.ne']
    exact ⟨by ring, .inl rfl⟩
  · have h₁ : (ℓ * z - (L : ℝ)) / (ℓ - c) ≤ z :=
      (div_le_iff₀ hd).mpr (by linarith only [(le_div_iff₀ hz).mp h])
    rw [min_eq_right h, min_eq_right h₁]
    exact ⟨by linarith only [div_mul_cancel₀ (ℓ * z - (L : ℝ)) hd.ne'], .inr rfl⟩

/-- The extremizing point lies in the allowed interval and realizes
the stated demand, even if the endpoint binds. -/
theorem attains (hz : 0 < z) (hL : (L : ℝ) < ℓ * z)
    (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) :
    0 < width L ℓ z (critical ℓ β) ∧ width L ℓ z (critical ℓ β) ≤ z ∧
    demand L ℓ z (width L ℓ z (critical ℓ β)) = peak L z (critical ℓ β) ∧
    peak L z (critical ℓ β) ≤ √β := by
  obtain ⟨hc, hu, _, hcb⟩ := critical_spec hℓ hb hgap
  obtain ⟨hX, hXz, hp, hpc, he, _⟩ := point_spec hz hL hc hu
  refine ⟨hX, hXz, ?_, hpc.trans (Real.le_sqrt_of_sq_le hcb.le)⟩
  have h : (ℓ * z - (L : ℝ)) / width L ℓ z (critical ℓ β) =
      ℓ - peak L z (critical ℓ β) :=
    (div_eq_iff hX.ne').mpr (by linarith only [he])
  unfold demand
  rw [h, sub_sub_cancel, max_eq_right hp]

private theorem max_raw (hx : 0 < x) (hxz : x ≤ z) (hL : (L : ℝ) < ℓ * z)
    (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) (hq : demand L ℓ z x ≤ √β) :
    x ^ 5 * (β - demand L ℓ z x ^ 2) ^ 4 ≤
      width L ℓ z (critical ℓ β) ^ 5 * (β - peak L z (critical ℓ β) ^ 2) ^ 4 := by
  obtain ⟨hc, hu, hs, hcb⟩ := critical_spec hℓ hb hgap
  obtain ⟨_, _, hp, hpc, he, hcase⟩ := point_spec (hx.trans_le hxz) hL hc hu
  have hpb := (pow_le_pow_left₀ hp hpc 2).trans_lt hcb
  have hq₀ : 0 ≤ demand L ℓ z x := le_max_left _ _
  have hqb := (pow_le_pow_left₀ hq₀ hq 2).trans_eq (Real.sq_sqrt hb.le)
  refine tangent (ℓ := ℓ) hx hp hpb hqb ?_ ?_
  · have hh : ℓ - (ℓ * z - (L : ℝ)) / x ≤ demand L ℓ z x := le_max_right _ _
    have hd := mul_le_mul_of_nonneg_left hh hx.le
    rw [mul_sub, mul_div_cancel₀ _ hx.ne'] at hd
    linarith only [hd, he]
  · rcases hcase with h | h
    · rw [h]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxz)
        (hs.ge.trans (slope_anti hpc hu hℓ))
    · rw [h, hs, mul_zero]

/-- The uncapped continuous bound for a rank. -/
def price (V β x q : ℝ) := V * x ^ 5 * (1 - q ^ 2 / β) ^ 4 / 120

variable {V : ℝ}

/-- Sharp maximum, attained at the width and demand in `attains`. -/
theorem maximum (hx : 0 < x) (hxz : x ≤ z) (hL : (L : ℝ) < ℓ * z)
    (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) (hV : 0 ≤ V)
    (hq : demand L ℓ z x ≤ √β) :
    price V β x (demand L ℓ z x) ≤
      price V β (width L ℓ z (critical ℓ β)) (peak L z (critical ℓ β)) := by
  have h := max_raw hx hxz hL hℓ hb hgap hq
  have he (a b : ℝ) :
      price V β a b = V * (a ^ 5 * (β - b ^ 2) ^ 4) / β ^ 4 / 120 := by
    unfold price
    rw [← div_self hb.ne', ← sub_div, div_pow]
    ring
  rw [he, he]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hV)
      (pow_nonneg hb.le _)) (by norm_num)

/-- Round the maximizing width up and its demand down. -/
theorem rounded {lo hi : ℝ} (hx : 0 < x) (hxz : x ≤ z) (hL : (L : ℝ) < ℓ * z)
    (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) (hV : 0 ≤ V)
    (hq : demand L ℓ z x ≤ √β) (hlo : 0 ≤ lo) (hhi : hi < ℓ)
    (hl : lo ≤ critical ℓ β) (hr : critical ℓ β ≤ hi) :
    price V β x (demand L ℓ z x) ≤ price V β (width L ℓ z hi) (peak L z lo) := by
  obtain ⟨hc, hu, _, hcb⟩ := critical_spec hℓ hb hgap
  have hz := hx.trans_le hxz
  obtain ⟨hX, _, hp, hpc, _, _⟩ := point_spec hz hL hc hu
  have hX' : width L ℓ z (critical ℓ β) ≤ width L ℓ z hi := by
    exact min_le_min le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr hL.le)
      (sub_pos.mpr hhi) (sub_le_sub_left hr _))
  have hp' : peak L z lo ≤ peak L z (critical ℓ β) := min_le_min le_rfl hl
  have hp₀ : 0 ≤ peak L z lo := le_min (div_nonneg (Nat.cast_nonneg _) hz.le) hlo
  have hpb : 0 ≤ 1 - peak L z (critical ℓ β) ^ 2 / β :=
    sub_nonneg.mpr ((div_le_one hb).mpr ((pow_le_pow_left₀ hp hpc 2).trans hcb.le))
  refine (maximum hx hxz hL hℓ hb hgap hV hq).trans ?_
  unfold price
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hX' 5) hV)
    (pow_le_pow_left₀ hpb (sub_le_sub_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp₀ hp' 2) hb.le) _) 4)
    (pow_nonneg hpb _) (mul_nonneg hV (pow_nonneg (hX.le.trans hX') _))) (by norm_num)

/-- The integer square root used by the rank replay at scale 2^bits. -/
def rootInt (ℓ β : ℝ) (bits : ℕ) : ℕ :=
  Nat.sqrt ⌊(16 * ℓ ^ 2 - 15 * β) * ((2 : ℝ) ^ bits) ^ 2⌋₊

def left (ℓ β : ℝ) (bits : ℕ) : ℝ :=
  (4 * ℓ - ((rootInt ℓ β bits : ℝ) + 1) / 2 ^ bits) / 3

def right (ℓ β : ℝ) (bits : ℕ) : ℝ :=
  (4 * ℓ - (rootInt ℓ β bits : ℝ) / 2 ^ bits) / 3

private theorem sqrt_bracket {d S : ℝ} (hd : 0 ≤ d) (hS : 0 < S) :
    (Nat.sqrt ⌊d * S ^ 2⌋₊ : ℝ) / S ≤ √d ∧
      √d ≤ ((Nat.sqrt ⌊d * S ^ 2⌋₊ : ℝ) + 1) / S := by
  have hf := mul_nonneg hd (sq_nonneg S)
  let n := ⌊d * S ^ 2⌋₊
  have h₁ : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have h₂ : (n : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show n + 1 ≤ (Nat.sqrt n + 1) ^ 2 from Nat.lt_succ_sqrt' n)
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (pow_pos hS 2)]
    exact h₁.trans (Nat.floor_le hf)
  · rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (pow_pos hS 2)]
    exact (Nat.lt_floor_add_one _).le.trans h₂

/-- Dyadic enclosure, with no assumption that the discriminant is
an integer or that the computed square root is exact. -/
theorem enclosure (hb : 0 < β) (hgap : β < ℓ ^ 2) (bits : ℕ) :
    left ℓ β bits ≤ critical ℓ β ∧ critical ℓ β ≤ right ℓ β bits := by
  have hd : 0 ≤ 16 * ℓ ^ 2 - 15 * β := by linarith
  obtain ⟨h₁, h₂⟩ := sqrt_bracket hd (show 0 < (2 : ℝ) ^ bits by positivity)
  unfold left right rootInt critical
  constructor
  · linarith only [h₂]
  · linarith only [h₁]

/-- The integer term used by the rank replay. The replay takes bits = 50. -/
def term (N bits L : ℕ) (V ℓ β z : ℝ) : ℕ :=
  min N ⌊price V β (width L ℓ z (right ℓ β bits)) (peak L z (left ℓ β bits))⌋₊

/-- The rank hypotheses here are the conclusions of
`McaPolarMoments.rank_bound`, together with the population cap. -/
theorem rank_cap {N r bits : ℕ} (hx : 0 < x) (hxz : x ≤ z) (hL : (L : ℝ) < ℓ * z)
    (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) (hV : 0 ≤ V)
    (hq : demand L ℓ z x ≤ √β) (hN : r ≤ N)
    (hr : (r : ℝ) ≤ V * x ^ 5 * (1 - demand L ℓ z x ^ 2 / β) ^ 4 / 120)
    (hlo : 0 ≤ left ℓ β bits) (hhi : right ℓ β bits < ℓ) :
    r ≤ term N bits L V ℓ β z := by
  obtain ⟨hl, hu⟩ := enclosure hb hgap bits
  exact le_min hN (Nat.le_floor (hr.trans (rounded hx hxz hL hℓ hb hgap hV hq hlo hhi hl hu)))

/-- Only positive ranks need to provide a witness width. The strict
cutoff lets us sum the rounded terms over the replay's finite interval. -/
theorem rank_sum {N bits : ℕ} {r : ℕ → ℕ} (levels : Finset ℕ)
    (hℓ : 0 < ℓ) (hb : 0 < β) (hgap : β < ℓ ^ 2) (hV : 0 ≤ V)
    (hlo : 0 ≤ left ℓ β bits) (hhi : right ℓ β bits < ℓ)
    (hr : ∀ L ∈ levels, 0 < r L → 0 < L ∧ r L ≤ N ∧
      ∃ x : ℝ, 0 < x ∧ x ≤ z ∧ (L : ℝ) < ℓ * z ∧ demand L ℓ z x ≤ √β ∧
      (r L : ℝ) ≤ V * x ^ 5 * (1 - demand L ℓ z x ^ 2 / β) ^ 4 / 120) :
    ∑ L ∈ levels, r L ≤ ∑ L ∈ Finset.Ico 1 ⌈ℓ * z⌉₊, term N bits L V ℓ β z := by
  classical
  let active := levels.filter fun L => 0 < r L
  have he : ∑ L ∈ active, r L = ∑ L ∈ levels, r L := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun L hL h => ?_
    exact Nat.eq_zero_of_not_pos fun hp => h (Finset.mem_filter.mpr ⟨hL, hp⟩)
  have hsub : active ⊆ Finset.Ico 1 ⌈ℓ * z⌉₊ := by
    intro L hL
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hL
    obtain ⟨h₁, _, x, _, _, hcut, _⟩ := hr L hmem hp
    exact Finset.mem_Ico.mpr ⟨h₁, Nat.lt_ceil.mpr hcut⟩
  rw [← he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  refine Finset.sum_le_sum fun L hL => ?_
  obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hL
  obtain ⟨_, hN, x, hx, hxz, hcut, hq, hbound⟩ := hr L hmem hp
  exact rank_cap hx hxz hcut hℓ hb hgap hV hq hN hbound hlo hhi

#print axioms attains
#print axioms maximum
#print axioms rounded
#print axioms enclosure
#print axioms rank_cap
#print axioms rank_sum

end ProximityGap.McaPolarMaximum
