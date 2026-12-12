/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleySignedSquareRoot

/-!
# A logarithmic absolute sum bound for signed Paley columns

Comparing each width to the central width gives a truncated second moment.
A telescoping sum over dyadic thresholds then gives logarithmic growth.
-/

namespace ProximityGap.PaleyLittlewood

open Finset PaleySignedHankelDegree PaleySignedSquareRoot

private theorem cost_drop (d m k s : ℕ) (hk : 1 ≤ k) (hkm : k < m) (hmd : m ≤ d) :
    (2 * d + 1 - 4 * (m : ℤ)) * (2 * (k : ℤ)) ≤
      4 * (degreeBudget d (2*m) m s : ℤ) - 4 * (degreeBudget d (2*m) (m-k) s : ℤ) := by
  have h₁ : (m - s) * (2*m - m - s) ≤ m * (d + 2*m - 2*m) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : (m-k-s) * (2*m - (m-k) - s) ≤ (m-k) * (d + 2*m - 2*(m-k)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₃ : ((m-s : ℕ) : ℤ) * ((2*m - m - s : ℕ) : ℤ) ≤
      ((m-k-s : ℕ) : ℤ) * ((2*m - (m-k) - s : ℕ) : ℤ) + (k : ℤ)^2 := by
    by_cases h : s ≤ m-k
    · rw [Nat.cast_sub (show s ≤ m by omega), Nat.cast_sub (show s ≤ 2*m-m by omega),
        Nat.cast_sub h, Nat.cast_sub (show s ≤ 2*m-(m-k) by omega),
        Nat.cast_sub (show m ≤ 2*m by omega), Nat.cast_sub (show m-k ≤ 2*m by omega),
        Nat.cast_sub hkm.le, Nat.cast_mul, Nat.cast_ofNat]
      exact le_of_eq (by ring)
    · have hle : ((m-s : ℕ) : ℤ) ≤ k := by omega
      rw [show 2*m - m = m by omega]
      exact le_add_of_nonneg_of_le (by positivity)
        (by rw [sq]; exact mul_self_le_mul_self (by positivity) hle)
  unfold degreeBudget
  rw [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub (show 2*m ≤ d + 2*m by omega),
      Nat.cast_sub (show 2*(m-k) ≤ d + 2*m by omega), Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hkm.le]
  have hk' : (1 : ℤ) ≤ k := by omega
  nlinarith only [h₃, hk', mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 1) hk',
    mul_nonneg (sub_nonneg.mpr hk') (Int.natCast_nonneg k)]

variable {p : ℕ} [Fact p.Prime]

/-- Clipping the squared finite row values at any smaller positive even threshold
keeps at least a linear amount of energy in the threshold. -/
theorem truncated (hp : p ≠ 2) (A : Finset (ZMod p)) (w : ZMod p → ℤ)
    (hw : ∀ u ∈ A, w u = 1 ∨ w u = -1) {m k : ℕ}
    (ha : A.card = 2*m) (ha' : A.card ≤ p / 2 + 1) (hk : 1 ≤ k) (hkm : k < m) :
    ((p : ℤ) - 2 * A.card) * (2 * (k : ℤ)) ≤
      ∑ b : ZMod p, min ((signedShiftSum A w b)^2) ((2 * (k : ℤ))^2) := by
  have hcenter := sum_signed_central_multiplicity hp A w hw (by omega) ha'
  have hrow := signed_row_estimate hp A w hw (by omega) ha' (x := m-k) (by omega) (by omega)
  have hdiff := cost_drop (p/2) m k (minorityCount A w) hk hkm (by omega)
  have hp' : 2 * ((p/2 : ℕ) : ℤ) + 1 = p := by
    obtain ⟨d, hd⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    omega
  rw [hp', show 4 * (m : ℤ) = 2 * A.card by omega, ← ha,
    show m = A.card / 2 by omega] at hdiff
  rw [← hcenter, Nat.cast_sum, mul_sum, show A.card / 2 = m by omega] at hdiff
  refine hdiff.trans ?_
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add le_rfl hrow)
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hbase : ((A.card : ℤ) - (if -b ∈ A then (1 : ℤ) else 0) -
      2 * ((m-k : ℕ) : ℤ))^2 ≤ (2 * (k : ℤ))^2 := by
    apply pow_le_pow_left₀ <;> split <;> omega
  have hsq := sq_nonneg (signedShiftSum A w b)
  omega

private theorem telescope (v t : ℝ) (hv : 0 ≤ v) (ht : 0 < t) :
    min (v^2) (t^2) / t ≤ 6 * v^2 / (v+t) - 6 * v^2 / (v+2*t) := by
  have hpos : 0 < v+t := by positivity
  have hpos' : 0 < v+2*t := by positivity
  rcases le_total v t with h | h
  · rw [min_eq_left (pow_le_pow_left₀ hv h 2)]
    have hh : (v+t)*(v+2*t) ≤ 6*t^2 := by nlinarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg v)]
  · rw [min_eq_right (pow_le_pow_left₀ ht.le h 2)]
    have hh : (v+t)*(v+2*t) ≤ 6*v^2 := by nlinarith
    field_simp
    nlinarith only [hh, mul_le_mul_of_nonneg_left hh ht.le,
      mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

/-- A distribution-free dyadic sum, with one unit of gain per available scale. -/
theorem dyadic {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (B : ℝ) (n : ℕ)
    (h : ∀ j < n, B * (2 * 2^j) ≤ ∑ i, min (v i ^ 2) ((2 * 2^j)^2)) :
    n * B ≤ 6 * ∑ i, v i := by
  let F (i : ι) (k : ℕ) := 6 * v i ^ 2 / (v i + 2 * 2^k)
  have hstep (j : ℕ) (hj : j ∈ range n) : B ≤ ∑ i, (F i j - F i (j+1)) := by
    have hj' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * 2^j)).mpr (h j (mem_range.mp hj))
    rw [Finset.sum_div] at hj'
    refine hj'.trans (sum_le_sum fun i _ => ?_)
    dsimp only [F]
    rw [show (2 : ℝ) * 2^(j+1) = 2 * (2 * 2^j) by ring]
    exact telescope _ _ (hv i) (by positivity)
  have hh := sum_le_sum hstep
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at hh
  rw [mul_sum]
  refine hh.trans (sum_le_sum fun i _ => ?_)
  rw [sum_range_sub' (F i)]
  have hi := hv i
  apply sub_le_self _ (by unfold F; positivity) |>.trans
  unfold F
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

/-- Logarithmic growth of the absolute sum of any even signed family of finite columns.
The threshold count can be taken to be the ceiling of the base-two logarithm of m. -/
theorem signed_absolute_sum (hp : p ≠ 2) (A : Finset (ZMod p)) (w : ZMod p → ℤ)
    (hw : ∀ u ∈ A, w u = 1 ∨ w u = -1) {m n : ℕ}
    (ha : A.card = 2*m) (ha' : A.card ≤ p / 2 + 1) (hn : ∀ j < n, 2^j < m) :
    (n : ℤ) * ((p : ℤ) - 2 * A.card) ≤ 6 * ∑ b, |signedShiftSum A w b| := by
  have h := dyadic (fun b => |(signedShiftSum A w b : ℝ)|) (fun b => abs_nonneg _)
    ((p : ℝ) - 2 * A.card) n (by
      intro j hj
      simp only [sq_abs]
      exact_mod_cast truncated hp A w hw ha ha' (Nat.one_le_pow _ _ (by decide)) (hn j hj))
  exact_mod_cast h

#print axioms truncated
#print axioms signed_absolute_sum

end ProximityGap.PaleyLittlewood
