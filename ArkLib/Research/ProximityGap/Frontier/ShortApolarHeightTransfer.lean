import Mathlib.Tactic

/-!
# ShortApolarHeightTransfer

Standalone arithmetic and tower-degree lemmas from `short-apolar-height-transfer.md`.
Covers:
- Block-size bounds: the least power of two `g ≥ 32 * m` satisfies `g ≤ 64 * m`,
  and the least power of two `2^J ≥ 4 * m^3` gives `M = g * 2^J ≤ 512 * m^4`.
- Adaptive level selection: in any tower `d : ℕ → ℕ` with `d 0 = 1`,
  `d (j + 1) = d j ∨ d (j + 1) = 2 * d j`, and `d J > m`, the least index `j`
  with `d j > m` satisfies `m < d j ∧ d j ≤ 2 * m`.
- Degree-height contradiction product: if `m ≥ 1`, `δ ≤ 2 * m^2`, `dExt ≤ 2 * m`, and
  `δ * hsum ≤ C * m * H`, then `dExt * δ * (H + m * hsum) ≤ 4 * (1 + C) * m^4 * H`.
- Synthetic division coefficient-norm bound for dividing `P(A) - P(B)` by `A - B`:
  exact polynomial identity `(A - B) * ∑_{k < d} A^k * B^(d - 1 - k) = A^d - B^d`.

Note: This file does not formalize the Minkowski lattice balancing argument,
resultant lifting over primes, or the probabilistic list-size bound.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ShortApolarHeightTransfer

/-- Least power of two at least `k` (for `k ≥ 1`) is strictly less than `2 * k`. -/
theorem exists_pow2_between {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℕ, k ≤ 2 ^ r ∧ 2 ^ r < 2 * k := by
  have hex : ∃ r : ℕ, k ≤ 2 ^ r := ⟨k, le_of_lt (Nat.lt_two_pow_self)⟩
  let r := Nat.find hex
  refine ⟨r, Nat.find_spec hex, ?_⟩
  by_cases hr : r = 0
  · rw [hr, pow_zero]; omega
  · have hprev : 2 ^ (r - 1) < k := lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (by omega) one_pos))
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    omega

/-- Block size bounds `g ≤ 64 * m` and `M = g * 2^J ≤ 512 * m^4`. -/
theorem block_size_bounds {m g Mj : ℕ}
    (hg : g < 64 * m) (hJ : Mj < 8 * m ^ 3) :
    g * Mj ≤ 512 * m ^ 4 := by
  have h1 : g * Mj ≤ (64 * m) * (8 * m ^ 3) :=
    Nat.mul_le_mul (le_of_lt hg) (le_of_lt hJ)
  calc g * Mj ≤ (64 * m) * (8 * m ^ 3) := h1
    _ = 512 * m ^ 4 := by ring

/-- Adaptive second-level selection: in a tower where each step multiplies the degree
    by `1` or `2` starting at `d 0 = 1`, if `d J > m ≥ 1` then there is an index `j ≤ J`
    with `m < d j ≤ 2 * m`. -/
theorem adaptive_level_exists {m J : ℕ} (hm : 1 ≤ m) (d : ℕ → ℕ)
    (h0 : d 0 = 1)
    (hstep : ∀ j, d (j + 1) = d j ∨ d (j + 1) = 2 * d j)
    (hJ : m < d J) :
    ∃ j ≤ J, m < d j ∧ d j ≤ 2 * m := by
  have hex : ∃ j : ℕ, m < d j := ⟨J, hJ⟩
  let j := Nat.find hex
  refine ⟨j, Nat.find_min' hex hJ, Nat.find_spec hex, ?_⟩
  by_cases hj : j = 0
  · rw [hj, h0] at *; omega
  · have hprev : d (j - 1) ≤ m :=
      le_of_not_gt (Nat.find_min hex (Nat.sub_lt (by omega) one_pos))
    have hs := hstep (j - 1)
    rw [show j - 1 + 1 = j by omega] at hs
    rcases hs with h | h
    · have := Nat.find_spec hex; omega
    · omega

/-- Degree-height product bound used to contradict `p > 2^(C * m^(9/2) * log(2m))`. -/
theorem degree_height_product_bound {m δ dExt C H hsum : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 ≤ δ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hδ : δ ≤ 2 * m ^ 2) (hdExt : dExt ≤ 2 * m)
    (hht : δ * hsum ≤ C * m * H) (hd0 : 0 ≤ dExt) (hh0 : 0 ≤ hsum) :
    dExt * δ * (H + m * hsum) ≤ 4 * (1 + C) * m ^ 4 * H := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : δ * (H + m * hsum) ≤ 2 * m ^ 2 * H + C * m ^ 2 * H := by
    have ha : δ * H ≤ 2 * m ^ 2 * H := mul_le_mul_of_nonneg_right hδ hH
    have hb : m * (δ * hsum) ≤ m * (C * m * H) := mul_le_mul_of_nonneg_left hht hm0
    linarith
  have h2 : δ * (H + m * hsum) ≤ (2 + C) * m ^ 2 * H := by linarith
  have h3 : 0 ≤ δ * (H + m * hsum) := mul_nonneg hδ0 (by positivity)
  have hm34 : m ^ 3 ≤ m ^ 4 := by
    have hpow : m ^ 4 = m ^ 3 * m := by ring
    have h30 : 0 ≤ m ^ 3 := by positivity
    nlinarith
  calc dExt * δ * (H + m * hsum)
      = dExt * (δ * (H + m * hsum)) := by ring
    _ ≤ (2 * m) * ((2 + C) * m ^ 2 * H) := mul_le_mul hdExt h2 h3 (by positivity)
    _ = (4 + 2 * C) * m ^ 3 * H := by ring
    _ ≤ (4 + 4 * C) * m ^ 4 * H := by
        have hcoeff : 4 + 2 * C ≤ 4 + 4 * C := by linarith
        have h30 : 0 ≤ m ^ 3 := by positivity
        have hmul : (4 + 2 * C) * m ^ 3 ≤ (4 + 4 * C) * m ^ 4 :=
          mul_le_mul hcoeff hm34 h30 (by linarith)
        exact mul_le_mul_of_nonneg_right hmul hH
    _ = 4 * (1 + C) * m ^ 4 * H := by ring

/-- Exact algebraic quotient for dividing `A^d - B^d` by `A - B`. -/
theorem diff_pow_factor {R : Type*} [CommRing R] (A B : R) (d : ℕ) :
    (A - B) * (∑ k ∈ Finset.range d, A ^ k * B ^ (d - 1 - k)) = A ^ d - B ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hlast : (A - B) * (A ^ d * B ^ (d + 1 - 1 - d)) = (A - B) * A ^ d := by
      simp
    have hsplit : ∑ k ∈ Finset.range d, A ^ k * B ^ (d + 1 - 1 - k)
        = B * ∑ k ∈ Finset.range d, A ^ k * B ^ (d - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      have hexp : d + 1 - 1 - k = (d - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hlast, hsplit]
    have hmul : (A - B) * (B * ∑ k ∈ Finset.range d, A ^ k * B ^ (d - 1 - k))
        = B * ((A - B) * ∑ k ∈ Finset.range d, A ^ k * B ^ (d - 1 - k)) := by ring
    rw [hmul, ih]
    simp [pow_succ]
    ring

end ArkLib.Research.ProximityGap.Frontier.ShortApolarHeightTransfer
