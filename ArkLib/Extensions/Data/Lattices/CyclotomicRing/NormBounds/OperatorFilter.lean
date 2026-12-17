/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (851245c6dfdeb4f8983103f7cb1393b75b82e0f5).
-/
module

public import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.NegacyclicSpectrum
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Fixed-point filter for the odd-root spectrum

`accepts` checks an integer upper bound at one frequency from each conjugate pair.
For a table satisfying `Table.Accurate`, the check bounds every spectral magnitude.
Conversely, a spectrum strictly below the threshold by the stated margin passes the check.
The spectrum and the reference table `Table.rounded` use noncomputable complex powers
and real coordinates. The filter itself uses only integers.

## References

* [Dao, Q. et al., *Akita: A High-Performance Lattice-Based Polynomial Commitment
  Scheme*][DBKVBGLZT26], Appendix H.1, equations (288)–(290) and Theorem H.1.
  See [the paper page](../../../../../../docs/kb/papers/DBKVBGLZT26.md).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.OperatorFilter

open ComplexConjugate
open scoped Finset
open ArkLib.Lattices.CyclotomicModulus.NegacyclicSpectrum

variable {d : ℕ}

/-- Signed fixed-point coordinates for the powers of a root of unity. -/
structure Table (d : ℕ) where
  /-- Common scale of both coordinates. -/
  scale : ℕ
  /-- A positive scale permits conversion back to spectral units. -/
  scale_pos : 0 < scale
  /-- Maximum absolute error in integer units. -/
  error : ℕ
  /-- Scaled real parts. -/
  cosine : Fin (2 * d) → ℤ
  /-- Scaled imaginary parts. -/
  sine : Fin (2 * d) → ℤ

/-- Every entry encloses the corresponding scaled coordinate within the declared error. -/
def Table.Accurate (a : Table d) (ζ : ℂ) : Prop :=
  ∀ t : Fin (2 * d),
    |(a.cosine t : ℝ) - a.scale * (ζ ^ t.val).re| ≤ a.error ∧
    |(a.sine t : ℝ) - a.scale * (ζ ^ t.val).im| ≤ a.error

/-- Round each scaled coordinate of each power of `ζ` to the nearest integer.
The table reserves one integer unit for the half-unit rounding error. -/
noncomputable def Table.rounded (d : ℕ) (ζ : ℂ) (scale : ℕ) (hs : 0 < scale) : Table d where
  scale := scale
  scale_pos := hs
  error := 1
  cosine t := round (scale * (ζ ^ t.val).re)
  sine t := round (scale * (ζ ^ t.val).im)

/-- A concrete table is accurate if its error covers the entrywise deviation from the
rounded table at the same scale plus one unit for rounding. -/
theorem Table.accurate_of_sub_rounded_le (a : Table d) (ζ : ℂ) {δ : ℕ}
    (he : δ + 1 ≤ a.error)
    (h : ∀ t, |a.cosine t - (rounded d ζ a.scale a.scale_pos).cosine t| ≤ (δ : ℤ) ∧
      |a.sine t - (rounded d ζ a.scale a.scale_pos).sine t| ≤ (δ : ℤ)) :
    a.Accurate ζ := by
  have bound (z : ℤ) (x : ℝ) (hz : |z - round x| ≤ (δ : ℤ)) : |(z : ℝ) - x| ≤ a.error := by
    have hz' : |(z : ℝ) - round x| ≤ δ := by exact_mod_cast hz
    refine (abs_sub_le _ (round x : ℝ) _).trans ?_
    rw [abs_sub_comm (round x : ℝ)]
    have he' : (δ : ℝ) + 1 ≤ a.error := by exact_mod_cast he
    exact (add_le_add hz' ((abs_sub_round x).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))).trans he'
  intro t
  exact ⟨bound _ _ (h t).1, bound _ _ (h t).2⟩

/-- The rounded table is accurate at every positive scale, even without a root hypothesis. -/
theorem Table.accurate_rounded (d : ℕ) (ζ : ℂ) (scale : ℕ) (hs : 0 < scale) :
    (rounded d ζ scale hs).Accurate ζ := by
  apply accurate_of_sub_rounded_le _ _ (δ := 0) le_rfl
  intro t
  simp [rounded]

/-- Exponent reduced modulo the period of the table. -/
def index (k : ℕ) (j : Fin d) : Fin (2 * d) :=
  ⟨(2 * k + 1) * j.val % (2 * d), Nat.mod_lt _ (by have := j.isLt; omega)⟩

/-- Integer dot product with the table entries at frequency $2k+1$. -/
def accumulate (f : Fin (2 * d) → ℤ) (c : Fin d → ℤ) (k : ℕ) : ℤ :=
  ∑ j, c j * f (index k j)

/-- Worst-case error of either coordinate of the scaled evaluation. -/
def radius (a : Table d) (c : Fin d → ℤ) : ℤ :=
  a.error * ∑ j, |c j|

/-- For coefficients of magnitude at most two, the counts of ones and twos in absolute
value determine the coordinate error radius. -/
theorem radius_eq_of_counts (a : Table d) (c : Fin d → ℤ) {u v : ℕ}
    (hb : ∀ i, (c i).natAbs ≤ 2)
    (hu : #{i | (c i).natAbs = 1} = u) (hv : #{i | (c i).natAbs = 2} = v) :
    radius a c = (a.error : ℤ) * (u + 2 * v : ℤ) := by
  have entry (i : Fin d) : |c i| = (if (c i).natAbs = 1 then 1 else 0) +
      2 * (if (c i).natAbs = 2 then 1 else 0) := by
    have := hb i
    rw [← Int.natCast_natAbs]
    split_ifs <;> omega
  simp_rw [radius, entry, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp [hu, hv]

/-- Squared distance to the farthest corner of the coordinate enclosure. -/
def upperSq (a : Table d) (c : Fin d → ℤ) (k : ℕ) : ℤ :=
  (|accumulate a.cosine c k| + radius a c) ^ 2 +
    (|accumulate a.sine c k| + radius a c) ^ 2

/-- Check the rational threshold $p/q$ by clearing denominators. Reject a zero denominator.
For odd degrees the middle frequency is its own conjugate and is also checked. -/
def accepts (a : Table d) (c : Fin d → ℤ) (p q : ℕ) : Bool :=
  decide (0 < q ∧ ∀ k ∈ Finset.range ((d + 1) / 2),
    (q : ℤ) ^ 2 * upperSq a c k ≤ ((a.scale : ℤ) * p) ^ 2)

variable {a : Table d} {ζ : ℂ} {c : Fin d → ℤ} {p q : ℕ}

private theorem accumulate_error (f : Fin (2 * d) → ℤ) (x : Fin d → ℝ) (k : ℕ)
    (h : ∀ j, |(f (index k j) : ℝ) - a.scale * x j| ≤ a.error) :
    |(accumulate f c k : ℝ) - a.scale * ∑ j, (c j : ℝ) * x j| ≤ radius a c := by
  unfold accumulate radius
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [mul_left_comm (a.scale : ℝ), ← mul_sub, abs_mul, mul_comm (a.error : ℝ)]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

/-- Entrywise accuracy bounds the error in each coordinate of the scaled spectrum. -/
theorem Table.Accurate.coordinate_error (ha : a.Accurate ζ) (hζ : ζ ^ (2 * d) = 1)
    (c : Fin d → ℤ) (k : ℕ) :
    |(accumulate a.cosine c k : ℝ) - a.scale * (spectrum ζ c k).re| ≤ radius a c ∧
    |(accumulate a.sine c k : ℝ) - a.scale * (spectrum ζ c k).im| ≤ radius a c := by
  have hpow (j : Fin d) : (ζ ^ (2 * k + 1)) ^ j.val = ζ ^ (index k j).val := by
    rw [← pow_mul, pow_eq_pow_mod _ hζ]
    rfl
  simp only [NegacyclicSpectrum.spectrum, hpow, Complex.re_sum, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, Complex.im_sum, Complex.mul_im, add_zero]
  exact ⟨accumulate_error _ _ k (fun j ↦ (ha (index k j)).1),
    accumulate_error _ _ k (fun j ↦ (ha (index k j)).2)⟩

private theorem scaled_sq (s : ℝ) (z : ℂ) :
    (s * ‖z‖) ^ 2 = (s * z.re) ^ 2 + (s * z.im) ^ 2 := by
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem coord_le {x y r : ℝ} (h : |x - y| ≤ r) :
    y ^ 2 ≤ (|x| + r) ^ 2 := by
  have h' := (abs_sub_le_iff.mp ((abs_abs_sub_abs_le _ _).trans h)).2
  exact sq_le_sq.mpr ((sub_le_iff_le_add'.mp h').trans (le_abs_self _))

/-- The squared integer enclosure bounds the squared magnitude at the same scale. -/
theorem Table.Accurate.scaled_sq_le_upperSq (ha : a.Accurate ζ) (hζ : ζ ^ (2 * d) = 1)
    (c : Fin d → ℤ) (k : ℕ) :
    ((a.scale : ℝ) * ‖spectrum ζ c k‖) ^ 2 ≤ upperSq a c k := by
  obtain ⟨hx, hy⟩ := ha.coordinate_error hζ c k
  rw [scaled_sq, upperSq]
  push_cast
  exact add_le_add (coord_le hx) (coord_le hy)

private theorem coord_upper {x y r : ℝ} (h : |x - y| ≤ r) :
    (|x| + r) ^ 2 ≤ (|y| + 2 * r) ^ 2 := by
  have hr := (abs_nonneg _).trans h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
  linarith only [(abs_sub_le_iff.mp ((abs_abs_sub_abs_le _ _).trans h)).1]

private theorem enlarged_sq_le {x y r b s : ℝ} (hb : 0 ≤ b)
    (hxy : b ^ 2 = x ^ 2 + y ^ 2) (hs : 8 * r ^ 2 < s ^ 2) (hs₀ : 0 ≤ s) :
    (|x| + 2 * r) ^ 2 + (|y| + 2 * r) ^ 2 ≤ (b + s) ^ 2 := by
  let u : ℂ := ⟨|x|, |y|⟩
  let v : ℂ := ⟨2 * r, 2 * r⟩
  have hu : ‖u‖ ≤ b := by
    apply (sq_le_sq₀ (norm_nonneg _) hb).mp
    simp [Complex.sq_norm, Complex.normSq_apply, u, ← sq, hxy]
  have hv : ‖v‖ ≤ s := by
    apply (sq_le_sq₀ (norm_nonneg _) hs₀).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change 2 * r * (2 * r) + 2 * r * (2 * r) ≤ _
    linarith only [hs]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le u v).trans (add_le_add hu hv)) 2
  simpa only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    ← sq, u, v] using h

private theorem accepts_iff (a : Table d) (c : Fin d → ℤ) (p : ℕ) (hq : 0 < q) :
    accepts a c p q = true ↔ ∀ k < (d + 1) / 2,
      (upperSq a c k : ℝ) ≤ (a.scale * ((p : ℝ) / q)) ^ 2 := by
  simp only [accepts, decide_eq_true_eq, hq, true_and, Finset.mem_range]
  refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
  rw [← mul_div_assoc, div_pow, le_div_iff₀ (by positivity), mul_comm (upperSq a c k : ℝ)]
  norm_cast

/-- Frequencies paired by complex conjugation have the same magnitude. -/
theorem norm_spectrum_reflect (hζ : ζ ^ (2 * d) = 1) (c : Fin d → ℤ) (k : ℕ) (hk : k < d) :
    ‖spectrum ζ c (d - 1 - k)‖ = ‖spectrum ζ c k‖ := by
  have hnorm : ‖ζ ^ (2 * k + 1)‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ (by omega), one_pow]
  have hm : ζ ^ (2 * k + 1) * ζ ^ (2 * (d - 1 - k) + 1) = 1 := by
    rw [← pow_add, show 2 * k + 1 + (2 * (d - 1 - k) + 1) = 2 * d by omega, hζ]
  have hc : ζ ^ (2 * (d - 1 - k) + 1) = conj (ζ ^ (2 * k + 1)) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hm)
    rw [hm, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  rw [← Complex.norm_conj (spectrum ζ c k)]
  simp only [NegacyclicSpectrum.spectrum, map_sum, map_mul, map_intCast, map_pow, hc]

/-- Acceptance certifies the bound at every odd power, including the unchecked conjugates. -/
theorem norm_spectrum_le_of_accepts (ha : a.Accurate ζ) (hζ : ζ ^ (2 * d) = 1)
    (h : accepts a c p q = true) (k : ℕ) (hk : k < d) :
    ‖spectrum ζ c k‖ ≤ (p : ℝ) / q := by
  have hq : 0 < q := (of_decide_eq_true h).1
  have hs : (0 : ℝ) < a.scale := by exact_mod_cast a.scale_pos
  have hchecked (i : ℕ) (hi : i < (d + 1) / 2) : ‖spectrum ζ c i‖ ≤ (p : ℝ) / q := by
    have hi' := (ha.scaled_sq_le_upperSq hζ c i).trans ((accepts_iff a c p hq).mp h i hi)
    exact le_of_mul_le_mul_left ((sq_le_sq₀ (by positivity) (by positivity)).mp hi') hs
  by_cases hk' : k < (d + 1) / 2
  · exact hchecked k hk'
  rw [← norm_spectrum_reflect hζ c k hk]
  exact hchecked _ (by omega)

/-- A margin of $s$ scaled units with $8r^2 < s^2$ suffices for acceptance.
The strict spectral hypothesis itself forces a positive reduced threshold for $d > 0$. -/
theorem accepts_of_norm_spectrum_lt (ha : a.Accurate ζ) (hζ : ζ ^ (2 * d) = 1)
    (hq : 0 < q) {s : ℕ} (hs : 8 * radius a c ^ 2 < (s : ℤ) ^ 2)
    (h : ∀ k < d, ‖spectrum ζ c k‖ < (p : ℝ) / q - s / (a.scale : ℝ)) :
    accepts a c p q = true := by
  rw [accepts_iff a c p hq]
  intro k hk
  have hscale : (0 : ℝ) < a.scale := by exact_mod_cast a.scale_pos
  have hm := mul_lt_mul_of_pos_left (h k (by omega)) hscale
  rw [mul_sub, mul_div_cancel₀ _ hscale.ne'] at hm
  obtain ⟨hx, hy⟩ := ha.coordinate_error hζ c k
  rw [upperSq]
  push_cast
  refine (add_le_add (coord_upper hx) (coord_upper hy)).trans ?_
  have hs' : 8 * (radius a c : ℝ) ^ 2 < (s : ℝ) ^ 2 := by exact_mod_cast hs
  refine (enlarged_sq_le (by positivity) (scaled_sq _ _) hs' (by positivity)).trans ?_
  exact pow_le_pow_left₀ (by positivity) (lt_sub_iff_add_lt.mp hm).le 2

/-- An accepted challenge bounds the squared length of every negacyclic product of
integer representatives. The divisibility hypothesis identifies the product before
any further reduction of its coefficients. -/
theorem sum_sq_le_of_accepts (hd : 0 < d) (hζ : IsPrimitiveRoot ζ (2 * d))
    (ha : a.Accurate ζ) (h : accepts a c p q = true) {x y : Fin d → ℤ}
    (hprod : Polynomial.X ^ d + 1 ∣ reprPoly c * reprPoly x - reprPoly y) :
    ∑ j, (y j : ℝ) ^ 2 ≤ ((p : ℝ) / q) ^ 2 * ∑ j, (x j : ℝ) ^ 2 :=
  sum_sq_le_of_spectrum_le hd hζ hprod (norm_spectrum_le_of_accepts ha hζ.pow_eq_one h)

end ArkLib.Lattices.CyclotomicModulus.OperatorFilter
