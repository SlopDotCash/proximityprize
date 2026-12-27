import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import ArkLib.Research.ProximityGap.Frontier.ParametricCubicQuartets

/-!
# `μ_32` Quartets (`Classes 4–5`) and Raw `GL_2` / `Gal × PGL_2` Maps (`Classes 2–3`)

Formalizes PCQ Open Problem #5 (Track B1a, `μ_128, D = 12, (8,8,8)` census orbits `2, 3, 4, 5`)
over **every** field `F` with `(2 : F) ≠ 0` and `w : F` satisfying `w ^ 16 = -1` (writing
`z = w ^ 2`, so `z ^ 8 = -1` and `i = z ^ 4 = w ^ 8`):

1. **Class 4 (`[(10,18),(0,8),(1,17),(6,14),(4,20),(15,31)]`):**
   Integral factored `ℤ[z][X]` polynomials `(class4F w, class4G w)` of degree `≤ 3` whose four
   triangle-determinant `X ^ 6` coefficients all divide `2` in `ℤ[z]` (zero bad odd primes).
2. **Class 5 (`[(15,31),(0,16),(1,17),(2,10),(4,12),(6,14)]`):**
   Integral factored `ℤ[z][X]` polynomials `(class5F w, class5G w)` of degree `≤ 3` whose four
   triangle-determinant `X ^ 6` coefficients divide `2` or `4` in `ℤ[z]` (zero bad odd primes).
   (Note: follow-up parametric analysis shows Classes 4 and 5 also embed into the 2-parameter
   family `U_(2, 2, 2)(i, A, B, C)` rather than being 0-D isolated points.)
3. **Raw Class 3 (`[(13,29),(0,2),(8,10),(5,21),(1,17),(24,26)]`):**
   Canonical RREF `ℤ[z][X]` basis (`free = [10, 11]`, cleared denom `1`). Proves
   `class3_gl2_equiv_fam2` (exact `GL_2(F)` map to/from `Fam2(w ^ 8, w ^ 2)`, `x ↦ x`,
   `head_perm = id`, unit determinant `z - z ^ 5 + z ^ 7` of norm `1`) and
   `class3_universal_saturated_quartet`.
4. **Raw Class 2 (`[(2,18),(4,16),(0,20),(14,30),(6,22),(8,28)]`):**
   Canonical RREF `ℤ[z ^ 2][X]` basis (`free = [10, 11]`, cleared denom `1`, strictly in
     `ℤ[ζ_8]`).
   Proves `class2_gl2_equiv_fam2_sigma5` (exact `σ_5 : w ↦ w ^ 5` + `X ↦ -i * X` + shift +
   `perm = (2,1,3,0)` + `GL_2(F)` map, `det = -z ^ 2 + z ^ 6` with square `= 2`),
   `class2_universal_saturated_quartet`, `jSP_mobius_eq`, and `fam2_w4_not_pgl2_equiv_class2`
   (strict `PGL_2(F) × S_4` non-equivalence whenever `char F ≠ 2, 47, 79`, showing `σ_5` is
   genuinely required).
-/

namespace ProximityGap.Mu32SporadicAndRawMaps

open Polynomial ProximityGap.ParametricCubicQuartets

section SharedDefs

variable {F : Type*} [CommRing F] (w : F)

/-- `ζ = w ^ 2`, a primitive 16th root of unity when `w ^ 16 = -1`. -/
noncomputable def z : F := w ^ 2

/-- Class 4 first coordinate (factored, integral in `ℤ[w ^ 2][X]`, degree `≤ 3`). -/
noncomputable def class4F : Fin 4 → F[X]
  | 0 => 0
  | 1 => (X ^ 2 + C (z w - z w ^ 5) * X + C (-z w ^ 6)) *
      (C (1 + z w + z w ^ 5) + C (-1 + z w ^ 6) * X)
  | 2 => C (1 - z w ^ 2) * ((X - 1) * (X - C (z w ^ 4)))
  | 3 => (X ^ 2 - C (z w)) * (C (1 + z w ^ 5) + C (-z w - z w ^ 5) * X)

/-- Class 4 second coordinate (factored, integral in `ℤ[w ^ 2][X]`, degree `≤ 3`). -/
noncomputable def class4G : Fin 4 → F[X]
  | 0 => 0
  | 1 => (X ^ 2 + C (z w - z w ^ 5) * X + C (-z w ^ 6)) *
      (C (-1 - z w ^ 2) + C (1 - z w ^ 3 - z w ^ 7) * X)
  | 2 => C (1 - z w ^ 2) * X * ((X - 1) * (X - C (z w ^ 4)))
  | 3 => (X ^ 2 - C (z w)) * (C (-1 - z w ^ 4) + C (1 + z w ^ 5) * X)

/-- Class 4 six two-point coincidence classes on `ZMod 32`. -/
def class4EdgeSet : Fin 4 → Fin 4 → Finset (ZMod 32)
  | 0, 1 | 1, 0 => {10, 18}
  | 0, 2 | 2, 0 => {0, 8}
  | 0, 3 | 3, 0 => {1, 17}
  | 1, 2 | 2, 1 => {6, 14}
  | 1, 3 | 3, 1 => {4, 20}
  | 2, 3 | 3, 2 => {15, 31}
  | _, _ => ∅

/-- Class 5 first coordinate (factored, integral in `ℤ[w ^ 2][X]`, degree `≤ 3`). -/
noncomputable def class5F : Fin 4 → F[X]
  | 0 => 0
  | 1 => (X ^ 2 + C (z w ^ 7)) *
      (C (1 + z w - z w ^ 6 + z w ^ 7) + C (-z w ^ 2 + z w ^ 3 - z w ^ 6 + z w ^ 7) * X)
  | 2 => C (1 - z w ^ 6) * (X ^ 2 - 1)
  | 3 => (X ^ 2 - C (z w)) *
      (C (1 - z w ^ 5 - z w ^ 6 + z w ^ 7) + C (-1 + z w ^ 3 - z w ^ 4 - z w ^ 7) * X)

/-- Class 5 second coordinate (factored, integral in `ℤ[w ^ 2][X]`, degree `≤ 3`). -/
noncomputable def class5G : Fin 4 → F[X]
  | 0 => 0
  | 1 => (X ^ 2 + C (z w ^ 7)) *
      (C (-1 + z w - z w ^ 4 + z w ^ 5) + C (-1 + z w - z w ^ 6 - z w ^ 7) * X)
  | 2 => C (1 - z w ^ 6) * X * (X ^ 2 - 1)
  | 3 => (X ^ 2 - C (z w)) *
      (C (z w - z w ^ 2 + z w ^ 5 - z w ^ 6) + C (1 - z w ^ 5 + z w ^ 6 - z w ^ 7) * X)

/-- Class 5 six two-point coincidence classes on `ZMod 32`. -/
def class5EdgeSet : Fin 4 → Fin 4 → Finset (ZMod 32)
  | 0, 1 | 1, 0 => {15, 31}
  | 0, 2 | 2, 0 => {0, 16}
  | 0, 3 | 3, 0 => {1, 17}
  | 1, 2 | 2, 1 => {2, 10}
  | 1, 3 | 3, 1 => {4, 12}
  | 2, 3 | 3, 2 => {6, 14}
  | _, _ => ∅

/-- Class 3 canonical RREF first coordinate (integral in `ℤ[w ^ 2][X]`, `free = [10, 11]`). -/
noncomputable def class3RawF : Fin 4 → F[X]
  | 0 => 0
  | 1 =>
      C (1 + z w - z w ^ 4 - z w ^ 5) * X + C (-1 - z w ^ 3 - z w ^ 4 + z w ^ 7) * X ^ 3
  | 2 =>
      C (-2 * z w - 4 * z w ^ 2 + 4 * z w ^ 4 + 2 * z w ^ 5) +
      C (4 + 4 * z w + 2 * z w ^ 2 - 2 * z w ^ 3 - 4 * z w ^ 4 + 2 * z w ^ 6 - 2 * z w ^ 7) * X +
      C (-2 - 2 * z w ^ 4 - 4 * z w ^ 5 + 4 * z w ^ 7) * X ^ 2 +
      C (-2 - 2 * z w + 2 * z w ^ 2 + 2 * z w ^ 3 + 2 * z w ^ 4 + 2 * z w ^ 5 - 2 * z w ^ 6 - 2 *
        z w ^ 7) * X ^ 3
  | 3 =>
      C (-2 * z w) + C (-2 * z w ^ 4 - 2 * z w ^ 5) * X + C (2) * X ^ 2

/-- Class 3 canonical RREF second coordinate (integral in `ℤ[w ^ 2][X]`, `free = [10, 11]`). -/
noncomputable def class3RawG : Fin 4 → F[X]
  | 0 => 0
  | 1 =>
      C (z w + z w ^ 2 - z w ^ 5 - z w ^ 6) +
      C (1 + 2 * z w + z w ^ 2 + z w ^ 4 + 2 * z w ^ 5 + z w ^ 6) * X +
      C (-1 - z w - z w ^ 4 - z w ^ 5) * X ^ 2 +
      C (2 + z w - z w ^ 3 - 2 * z w ^ 4 - z w ^ 5 - z w ^ 7) * X ^ 3
  | 2 =>
      C (-2 - 4 * z w - 4 * z w ^ 2 - 2 * z w ^ 3 + 2 * z w ^ 4 - 4 * z w ^ 6 - 2 * z w ^ 7) +
      C (6 + 6 * z w + 2 * z w ^ 2 + 2 * z w ^ 4 + 6 * z w ^ 5 + 6 * z w ^ 6) * X +
      C (-2 + 2 * z w + 2 * z w ^ 2 - 2 * z w ^ 3 - 6 * z w ^ 4 - 6 * z w ^ 5 - 2 * z w ^ 6 + 2 *
        z w ^ 7) * X ^ 2 +
      C (-2 - 4 * z w + 4 * z w ^ 3 + 2 * z w ^ 4) * X ^ 3
  | 3 =>
      C (-2 * z w ^ 5 - 2 * z w ^ 6) + C (2 + 2 * z w + 2 * z w ^ 2) * X + C (2) * X ^ 3

/-- Class 3 six two-point coincidence classes on `ZMod 32`. -/
def class3EdgeSet : Fin 4 → Fin 4 → Finset (ZMod 32)
  | 0, 1 | 1, 0 => {13, 29}
  | 0, 2 | 2, 0 => {0, 2}
  | 0, 3 | 3, 0 => {8, 10}
  | 1, 2 | 2, 1 => {5, 21}
  | 1, 3 | 3, 1 => {1, 17}
  | 2, 3 | 3, 2 => {24, 26}
  | _, _ => ∅

/-- Class 2 canonical RREF first coordinate (integral in `ℤ[w ^ 4][X]`, `free = [10, 11]`). -/
noncomputable def class2RawF : Fin 4 → F[X]
  | 0 => 0
  | 1 =>
      C (-2 * z w ^ 2) + C (-1 + z w ^ 2 - z w ^ 4 + z w ^ 6) * X + C (2) * X ^ 2 +
      C (-1 + z w ^ 2 - z w ^ 4 - z w ^ 6) * X ^ 3
  | 2 =>
      C (-4 * z w ^ 4 + 2 * z w ^ 6) + C (2 + 2 * z w ^ 2 - 4 * z w ^ 4 + 4 * z w ^ 6) * X +
      C (4 - 2 * z w ^ 4 + 4 * z w ^ 6) * X ^ 2 +
      C (2 - 2 * z w ^ 2 - 2 * z w ^ 4 + 2 * z w ^ 6) * X ^ 3
  | 3 =>
      C (-2 * z w ^ 2) + C (-2 + 2 * z w ^ 2) * X + C (2) * X ^ 2

/-- Class 2 canonical RREF second coordinate (integral in `ℤ[w ^ 4][X]`, `free = [10, 11]`). -/
noncomputable def class2RawG : Fin 4 → F[X]
  | 0 => 0
  | 1 =>
      C (-1 - z w ^ 2 + z w ^ 4 - z w ^ 6) + C (-2 * z w ^ 4 + 2 * z w ^ 6) * X +
      C (1 - z w ^ 2 + z w ^ 4 - z w ^ 6) * X ^ 2 + C (2 * z w ^ 2 - 2 * z w ^ 4) * X ^ 3
  | 2 =>
      C (4 - 2 * z w ^ 2 - 2 * z w ^ 4 + 4 * z w ^ 6) +
      C (6 - 4 * z w ^ 2 - 2 * z w ^ 4 + 6 * z w ^ 6) * X +
      C (6 - 6 * z w ^ 2 + 2 * z w ^ 4 + 2 * z w ^ 6) * X ^ 2 +
      C (4 - 4 * z w ^ 2 + 2 * z w ^ 4) * X ^ 3
  | 3 =>
      C (-2 * z w ^ 2 + 2 * z w ^ 4) + C (-2 + 2 * z w ^ 2 - 2 * z w ^ 4) * X + C (2) * X ^ 3

/-- Class 2 six two-point coincidence classes on `ZMod 32`. -/
def class2EdgeSet : Fin 4 → Fin 4 → Finset (ZMod 32)
  | 0, 1 | 1, 0 => {2, 18}
  | 0, 2 | 2, 0 => {4, 16}
  | 0, 3 | 3, 0 => {0, 20}
  | 1, 2 | 2, 1 => {14, 30}
  | 1, 3 | 3, 1 => {6, 22}
  | 2, 3 | 3, 2 => {8, 28}
  | _, _ => ∅

/-- Inverse head permutation `(3, 1, 0, 2)` of `perm = (2, 1, 3, 0)` mapping `Fam2` to Class 2. -/
def class2InvPerm : Fin 4 → Fin 4
  | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2

/-- Numerator of the `S_3`-invariant cross-ratio `j`-function in symmetric coordinates. -/
def jNumSP (s1 p1 s2 p2 : F) : F :=
  let H := s1 * s2 - 2 * (p1 + p2)
  let DD := (s1 ^ 2 - 4 * p1) * (s2 ^ 2 - 4 * p2)
  (H ^ 2 + 3 * DD) ^ 3

/-- Denominator of the `S_3`-invariant cross-ratio `j`-function in symmetric coordinates. -/
def jDenSP (s1 p1 s2 p2 : F) : F :=
  let H := s1 * s2 - 2 * (p1 + p2)
  let DD := (s1 ^ 2 - 4 * p1) * (s2 ^ 2 - 4 * p2)
  4 * DD * (H ^ 2 - DD) ^ 2

end SharedDefs

section SharedHelpers

variable {F : Type*} [Field F]

private lemma z_pows {w : F} (hw : w ^ 16 = -1) :
    z w ^ 8 = -1 ∧ z w ^ 9 = -z w ∧ z w ^ 10 = -z w ^ 2 ∧ z w ^ 11 = -z w ^ 3 ∧
    z w ^ 12 = -z w ^ 4 ∧ z w ^ 13 = -z w ^ 5 ∧ z w ^ 14 = -z w ^ 6 ∧ z w ^ 15 = -z w ^ 7 := by
  have h8 : z w ^ 8 = -1 := by
    have : z w ^ 8 = w ^ 16 := by simp only [z]; ring
    rw [this, hw]
  have step : ∀ k : ℕ, z w ^ (8 + k) = -z w ^ k := fun k => by rw [pow_add, h8, neg_one_mul]
  exact ⟨h8, by simpa using step 1, step 2, step 3, step 4, step 5, step 6, step 7⟩

private lemma w_pow_step {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (16 + m) = -w ^ m := by
  rw [pow_add, hw, neg_one_mul]

private lemma w_pow_step32 {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (32 + m) = w ^ m := by
  rw [show 32 + m = 16 + (16 + m) by omega, w_pow_step hw, w_pow_step hw, neg_neg]

private lemma w_pow_step48 {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (48 + m) = -w ^ m := by
  rw [show 48 + m = 32 + (16 + m) by omega, w_pow_step32 hw, w_pow_step hw]

private lemma w_pow_step64 {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (64 + m) = w ^ m := by
  rw [show 64 + m = 32 + (32 + m) by omega, w_pow_step32 hw, w_pow_step32 hw]

private lemma w_pow_step80 {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (80 + m) = -w ^ m := by
  rw [show 80 + m = 64 + (16 + m) by omega, w_pow_step64 hw, w_pow_step hw]

private lemma w_pow_step96 {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (96 + m) = w ^ m := by
  rw [show 96 + m = 64 + (32 + m) by omega, w_pow_step64 hw, w_pow_step32 hw]

private lemma w_pow_step112 {w : F} (hw : w ^ 16 = -1) (m : ℕ) : w ^ (112 + m) = -w ^ m := by
  rw [show 112 + m = 96 + (16 + m) by omega, w_pow_step96 hw, w_pow_step hw]

private lemma coeff_mul_three_three {p q : F[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) :
    (p * q).coeff 6 = p.coeff 3 * q.coeff 3 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (3, 3)]
  · intro x hx hne
    have hs : x.1 + x.2 = 6 := Finset.mem_antidiagonal.mp hx
    have hcases : 3 < x.1 ∨ 3 < x.2 := by
      by_contra h; push Not at h; exact hne (Prod.ext (by omega) (by omega))
    rcases hcases with h1 | h2
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff3_of_quad_lin (s p a b : F) :
    ((X ^ 2 + C s * X + C p) * (C a + C b * X) : F[X]).coeff 3 = b := by
  have hp : (X ^ 2 + C s * X + C p) * (C a + C b * X) =
      C b * X ^ 3 + C (a + s * b) * X ^ 2 + C (s * a + p * b) * X + C (p * a) := by
    simp only [map_add, map_mul]; ring
  rw [hp]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

private lemma comp_C_mul_X_coeff_six (s : F) (p : F[X]) :
    (p.comp (C s * X)).coeff 6 = s ^ 6 * p.coeff 6 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow,
        coeff_monomial]
    by_cases h : n = 6
    · subst h; simp; ring
    · simp [h, eq_comm]

private lemma triDet_natDegree_le_of_le {f g : Fin 4 → F[X]}
    (hf : ∀ k, (f k).natDegree ≤ 3) (hg : ∀ k, (g k).natDegree ≤ 3) (i j k : Fin 4) :
    (triDet f g i j k).natDegree ≤ 6 := by
  unfold triDet
  have h1 : (f j - f i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (max_le (hf j) (hf i))
  have h2 : (g k - g i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (max_le (hg k) (hg i))
  have h3 : (g j - g i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (max_le (hg j) (hg i))
  have h4 : (f k - f i).natDegree ≤ 3 := le_trans (natDegree_sub_le _ _) (max_le (hf k) (hf i))
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans natDegree_mul_le (by omega)
  · exact le_trans natDegree_mul_le (by omega)

private lemma pow_zmod32_injective {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    Function.Injective (fun a : ZMod 32 => w ^ a.val) := by
  have h32 : w ^ 32 = 1 := by rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, hw]; norm_num
  have hord : orderOf w = 32 := by
    have hdvd : orderOf w ∣ 32 := orderOf_dvd_of_pow_eq_one h32
    have hndvd : ¬ orderOf w ∣ 16 := by
      intro h; have h16 : w ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hw] at h16; exact h2 (by linear_combination -h16)
    obtain ⟨j, hj, hoj⟩ :=
      (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show orderOf w ∣ 2 ^ 5 from hdvd)
    interval_cases j
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact (hndvd (hoj ▸ by decide : orderOf w ∣ 16)).elim
    · exact hoj
  have hstep : ∀ x y : ZMod 32, w ^ x.val = w ^ y.val → x.val < y.val → False := by
    intro x y hxy hlt
    have hy := y.val_lt
    have hwx_ne : w ^ x.val ≠ 0 := pow_ne_zero _ (by intro h0; simp [h0] at hw)
    have hpow : w ^ (y.val - x.val) = 1 := mul_left_cancel₀ hwx_ne (by
      rw [← pow_add, show x.val + (y.val - x.val) = y.val by omega, mul_one, hxy])
    have hdvd32 : orderOf w ∣ y.val - x.val := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd32; have := Nat.le_of_dvd (by omega) hdvd32; omega
  intro a b hab; dsimp only at hab; by_contra hne
  have hval_ne : a.val ≠ b.val := fun h => hne (ZMod.val_injective 32 h)
  rcases lt_or_gt_of_ne hval_ne with h | h
  · exact hstep a b hab h
  · exact hstep b a hab.symm h

open scoped Classical in
private lemma universal_saturated_of_parts {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0)
    (f g : Fin 4 → F[X]) (es : Fin 4 → Fin 4 → Finset (ZMod 32))
    (hf : ∀ k, (f k).natDegree ≤ 3) (hg : ∀ k, (g k).natDegree ≤ 3)
    (hc : (triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
          (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0)
    (hedges : ∀ i j : Fin 4, i < j → ∀ a ∈ es i j,
      (f i).eval (w ^ a.val) = (f j).eval (w ^ a.val) ∧
      (g i).eval (w ^ a.val) = (g j).eval (w ^ a.val))
    (hcard : ∀ i j k : Fin 4, i < j → j < k → (es i j ∪ es i k ∪ es j k).card = 6)
    (hsym : ∀ i j : Fin 4, es i j = es j i)
    (hcap : ∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      (∀ k : Fin 4, k ≠ i → k ≠ j → a ∈ es i j ∪ es i k ∪ es j k) → a ∈ es i j) :
    (∀ i j k : Fin 4, i < j → j < k → triDet f g i j k ≠ 0) ∧
    (∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      ((f i).eval (w ^ a.val) = (f j).eval (w ^ a.val) ∧
       (g i).eval (w ^ a.val) = (g j).eval (w ^ a.val)) ↔ a ∈ es i j) := by
  have hne : ∀ i j k : Fin 4, i < j → j < k → triDet f g i j k ≠ 0 := by
    intro i j k hij hjk heq
    have h0 : (triDet f g i j k).coeff 6 = 0 := by rw [heq, coeff_zero]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.lt_def] at hij hjk <;> try omega
    · exact hc.1 h0
    · exact hc.2.1 h0
    · exact hc.2.2.1 h0
    · exact hc.2.2.2 h0
  have hinj := pow_zmod32_injective hw h2
  have htri_zero_iff : ∀ i j k : Fin 4, i < j → j < k → ∀ a : ZMod 32,
      (triDet f g i j k).eval (w ^ a.val) = 0 ↔ a ∈ es i j ∪ es i k ∪ es j k := by
    intro i j k hij hjk a
    let tz := es i j ∪ es i k ∪ es j k
    have hsub : tz.image (fun b : ZMod 32 => w ^ b.val) ⊆ (triDet f g i j k).roots.toFinset := by
      intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne i j k hij hjk), Polynomial.IsRoot]
      simp only [tz, Finset.mem_union] at hb; unfold triDet; simp only [eval_sub, eval_mul]
      rcases hb with (hb | hb) | hb
      · obtain ⟨hf', hg'⟩ := hedges i j hij b hb; rw [hf', hg']; ring
      · obtain ⟨hf', hg'⟩ := hedges i k (lt_trans hij hjk) b hb; rw [hf', hg']; ring
      · obtain ⟨hf', hg'⟩ := hedges j k hjk b hb; rw [hf', hg']; ring
    have hcard_im : (tz.image (fun b : ZMod 32 => w ^ b.val)).card = 6 := by
      rw [Finset.card_image_of_injective _ hinj, hcard i j k hij hjk]
    have hcard_r : (triDet f g i j k).roots.toFinset.card ≤ 6 :=
      le_trans (Multiset.toFinset_card_le _)
        (le_trans (Polynomial.card_roots' _) (triDet_natDegree_le_of_le hf hg i j k))
    have heq_set : tz.image (fun b : ZMod 32 => w ^ b.val) = (triDet f g i j k).roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    constructor
    · intro h0
      have hm : w ^ a.val ∈ (triDet f g i j k).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne i j k hij hjk)]; exact h0
      rw [← heq_set] at hm; obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hm
      exact hinj hba ▸ hb
    · intro ha
      have hm : w ^ a.val ∈ (triDet f g i j k).roots.toFinset := by
        rw [← heq_set]; exact Finset.mem_image_of_mem _ ha
      exact (Polynomial.mem_roots (hne i j k hij hjk)).mp (Multiset.mem_toFinset.mp hm)
  refine ⟨hne, fun i j hij a => ⟨?_, hedges i j hij a⟩⟩
  rintro ⟨hfa, hga⟩
  have hvan : ∀ k : Fin 4, k ≠ i → k ≠ j → a ∈ es i j ∪ es i k ∪ es j k := by
    intro k hki hkj
    have hdet0 : (triDet f g i j k).eval (w ^ a.val) = 0 := by
      unfold triDet; simp only [eval_sub, eval_mul, hfa, hga]; ring
    by_cases h1 : j < k
    · exact (htri_zero_iff i j k hij h1 a).mp hdet0
    · by_cases h2' : i < k
      · have hkj' : k < j := lt_of_le_of_ne (le_of_not_gt h1) hkj
        have hdet' : (triDet f g i k j).eval (w ^ a.val) = 0 := by
          have : triDet f g i k j = -triDet f g i j k := by unfold triDet; ring
          rw [this, eval_neg, hdet0, neg_zero]
        have hm := (htri_zero_iff i k j h2' hkj' a).mp hdet'
        rw [hsym k j] at hm
        simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hm
      · have hki' : k < i := lt_of_le_of_ne (le_of_not_gt h2') hki
        have hdet' : (triDet f g k i j).eval (w ^ a.val) = 0 := by
          have : triDet f g k i j = triDet f g i j k := by unfold triDet; ring
          rw [this, hdet0]
        have hm := (htri_zero_iff k i j hki' hij a).mp hdet'
        rw [hsym k i, hsym k j] at hm
        simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hm
  exact hcap i j hij a hvan

private lemma cw_step_pows {w : F} (hw : w ^ 16 = -1) :
    (∀ k : ℕ, (C w : F[X]) ^ (16 + k) = -(C w : F[X]) ^ k) ∧
    (∀ k : ℕ, (C w : F[X]) ^ (32 + k) = (C w : F[X]) ^ k) ∧
    (∀ k : ℕ, (C w : F[X]) ^ (48 + k) = -(C w : F[X]) ^ k) := by
  have h16 : (C w : F[X]) ^ 16 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (C : F →+* F[X]) hw
  have s16 : ∀ k : ℕ, (C w : F[X]) ^ (16 + k) = -(C w : F[X]) ^ k :=
    fun k => by rw [pow_add, h16, neg_one_mul]
  have s32 : ∀ k : ℕ, (C w : F[X]) ^ (32 + k) = (C w : F[X]) ^ k :=
    fun k => by rw [show 32 + k = 16 + (16 + k) by omega, s16, s16, neg_neg]
  have s48 : ∀ k : ℕ, (C w : F[X]) ^ (48 + k) = -(C w : F[X]) ^ k :=
    fun k => by rw [show 48 + k = 32 + (16 + k) by omega, s32, s16]
  exact ⟨s16, s32, s48⟩

end SharedHelpers

section Class4

variable {F : Type*} [Field F]

lemma class4_f_natDegree_le (w : F) (k : Fin 4) : (class4F w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class4F] <;> compute_degree!

lemma class4_g_natDegree_le (w : F) (k : Fin 4) : (class4G w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class4G] <;> compute_degree!

/-- All four triangle-determinant `X ^ 6` coefficients of Class 4 divide `2` in `ℤ[w ^ 2]`. -/
theorem class4_triDet_coeff_six_ne_zero {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (triDet (class4F w) (class4G w) 0 1 2).coeff 6 ≠ 0 ∧
    (triDet (class4F w) (class4G w) 0 1 3).coeff 6 ≠ 0 ∧
    (triDet (class4F w) (class4G w) 0 2 3).coeff 6 ≠ 0 ∧
    (triDet (class4F w) (class4G w) 1 2 3).coeff 6 ≠ 0 := by
  obtain ⟨hz8, hz9, hz10, hz11, hz12, hz13, hz14, _⟩ := z_pows hw
  have hf1 : (class4F w 1).coeff 3 = -1 + z w ^ 6 :=
    coeff3_of_quad_lin (z w - z w ^ 5) (-(z w ^ 6)) _ _
  have hf2 : (class4F w 2).coeff 3 = 0 := by
    simp only [class4F]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hf3 : (class4F w 3).coeff 3 = -z w - z w ^ 5 := by
    have : class4F w 3 = (X ^ 2 + C (0 : F) * X + C (-z w)) * (C (1 + z w ^ 5) + C (-z w - z w ^
      5) * X) := by
      simp only [class4F, map_zero, zero_mul, add_zero, map_neg]; ring
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hg1 : (class4G w 1).coeff 3 = 1 - z w ^ 3 - z w ^ 7 :=
    coeff3_of_quad_lin (z w - z w ^ 5) (-(z w ^ 6)) _ _
  have hg2 : (class4G w 2).coeff 3 = 1 - z w ^ 2 := by
    have : class4G w 2 = (X ^ 2 + C (-1 - z w ^ 4) * X + C (z w ^ 4)) *
        (C (0 : F) + C (1 - z w ^ 2) * X) := by
      simp only [class4G, map_zero, zero_add, map_sub, map_neg, map_one]; ring
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hg3 : (class4G w 3).coeff 3 = 1 + z w ^ 5 := by
    have : class4G w 3 = (X ^ 2 + C (0 : F) * X + C (-z w)) * (C (-1 - z w ^ 4) + C (1 + z w ^ 5)
      * X) := by
      simp only [class4G, map_zero, zero_mul, add_zero, map_neg]; ring
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hc012 : (triDet (class4F w) (class4G w) 0 1 2).coeff 6 = z w ^ 2 + z w ^ 6 := by
    have hd : triDet (class4F w) (class4G w) 0 1 2 =
        class4F w 1 * class4G w 2 - class4G w 1 * class4F w 2 := by
      simp [triDet, class4F, class4G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (class4_f_natDegree_le w 1) (class4_g_natDegree_le w 2),
        coeff_mul_three_three (class4_g_natDegree_le w 1) (class4_f_natDegree_le w 2),
        hf1, hf2, hg1, hg2]; ring_nf; simp only [hz8]; ring
  have hc013 : (triDet (class4F w) (class4G w) 0 1 3).coeff 6 = 1 + z w - z w ^ 3 + z w ^ 6 := by
    have hd : triDet (class4F w) (class4G w) 0 1 3 =
        class4F w 1 * class4G w 3 - class4G w 1 * class4F w 3 := by
      simp [triDet, class4F, class4G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (class4_f_natDegree_le w 1) (class4_g_natDegree_le w 3),
        coeff_mul_three_three (class4_g_natDegree_le w 1) (class4_f_natDegree_le w 3),
        hf1, hf3, hg1, hg3]; ring_nf; simp only [hz8, hz11, hz12]; ring
  have hc023 : (triDet (class4F w) (class4G w) 0 2 3).coeff 6 = z w - z w ^ 3 + z w ^ 5 - z w ^ 7
    := by
    have hd : triDet (class4F w) (class4G w) 0 2 3 =
        class4F w 2 * class4G w 3 - class4G w 2 * class4F w 3 := by
      simp [triDet, class4F, class4G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (class4_f_natDegree_le w 2) (class4_g_natDegree_le w 3),
        coeff_mul_three_three (class4_g_natDegree_le w 2) (class4_f_natDegree_le w 3),
        hf2, hf3, hg2, hg3]; ring
  have hc123 : (triDet (class4F w) (class4G w) 1 2 3).coeff 6 = -1 + z w ^ 2 + z w ^ 5 - z w ^ 7
    := by
    have hfour : triDet (class4F w) (class4G w) 1 2 3 =
        triDet (class4F w) (class4G w) 0 2 3 - triDet (class4F w) (class4G w) 0 1 3 +
        triDet (class4F w) (class4G w) 0 1 2 := by unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc012]
    intro heq
    have hmul : (z w ^ 2 + z w ^ 6) * (-z w ^ 2 - z w ^ 6) = (2 : F) := by
      ring_nf; simp only [hz8, hz12]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)
  · rw [hc013]
    intro heq
    have hmul : (1 + z w - z w ^ 3 + z w ^ 6) * (1 + z w ^ 3 - z w ^ 4 - z w ^ 7) = (2 : F) := by
      ring_nf; simp only [hz8, hz9, hz13]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)
  · rw [hc023]
    intro heq
    have hmul : (z w - z w ^ 3 + z w ^ 5 - z w ^ 7) * (z w - z w ^ 7) = (2 : F) := by
      ring_nf; simp only [hz8, hz10, hz12, hz14]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)
  · rw [hc123]
    intro heq
    have hmul : (-1 + z w ^ 2 + z w ^ 5 - z w ^ 7) * (-1 + z w - z w ^ 4 - z w ^ 5) = (2 : F) :=
      by
      ring_nf; simp only [hz8, hz9, hz10, hz11, hz12]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)

/-- All six pairwise coincidence equalities of Class 4 on `μ_32` hold whenever `w ^ 16 = -1`. -/
theorem class4_pair_eq_on_edges {w : F} (hw : w ^ 16 = -1) :
    ∀ (i j : Fin 4), i < j → ∀ a ∈ class4EdgeSet i j,
      (class4F w i).eval (w ^ a.val) = (class4F w j).eval (w ^ a.val) ∧
      (class4G w i).eval (w ^ a.val) = (class4G w j).eval (w ^ a.val) := by
  have wp16 : w ^ 16 = -1 := (by simpa using w_pow_step hw 0 : w ^ 16 = -1)
  have wp17 : w ^ 17 = -w := (by simpa using w_pow_step hw 1 : w ^ 17 = -w)
  have wp18 : w ^ 18 = -w ^ 2 := (by simpa using w_pow_step hw 2 : w ^ 18 = -w ^ 2)
  have wp20 : w ^ 20 = -w ^ 4 := (by simpa using w_pow_step hw 4 : w ^ 20 = -w ^ 4)
  have wp22 : w ^ 22 = -w ^ 6 := (by simpa using w_pow_step hw 6 : w ^ 22 = -w ^ 6)
  have wp23 : w ^ 23 = -w ^ 7 := (by simpa using w_pow_step hw 7 : w ^ 23 = -w ^ 7)
  have wp24 : w ^ 24 = -w ^ 8 := (by simpa using w_pow_step hw 8 : w ^ 24 = -w ^ 8)
  have wp26 : w ^ 26 = -w ^ 10 := (by simpa using w_pow_step hw 10 : w ^ 26 = -w ^ 10)
  have wp28 : w ^ 28 = -w ^ 12 := (by simpa using w_pow_step hw 12 : w ^ 28 = -w ^ 12)
  have wp30 : w ^ 30 = -w ^ 14 := (by simpa using w_pow_step hw 14 : w ^ 30 = -w ^ 14)
  have wp31 : w ^ 31 = -w ^ 15 := (by simpa using w_pow_step hw 15 : w ^ 31 = -w ^ 15)
  have wp32 : w ^ 32 = 1 := (by simpa using w_pow_step32 hw 0 : w ^ 32 = 1)
  have wp34 : w ^ 34 = w ^ 2 := (by simpa using w_pow_step32 hw 2 : w ^ 34 = w ^ 2)
  have wp36 : w ^ 36 = w ^ 4 := (by simpa using w_pow_step32 hw 4 : w ^ 36 = w ^ 4)
  have wp38 : w ^ 38 = w ^ 6 := (by simpa using w_pow_step32 hw 6 : w ^ 38 = w ^ 6)
  have wp40 : w ^ 40 = w ^ 8 := (by simpa using w_pow_step32 hw 8 : w ^ 40 = w ^ 8)
  have wp42 : w ^ 42 = w ^ 10 := (by simpa using w_pow_step32 hw 10 : w ^ 42 = w ^ 10)
  have wp46 : w ^ 46 = w ^ 14 := (by simpa using w_pow_step32 hw 14 : w ^ 46 = w ^ 14)
  have wp47 : w ^ 47 = w ^ 15 := (by simpa using w_pow_step32 hw 15 : w ^ 47 = w ^ 15)
  have wp48 : w ^ 48 = -1 := (by simpa using w_pow_step48 hw 0 : w ^ 48 = -1)
  have wp49 : w ^ 49 = -w := (by simpa using w_pow_step48 hw 1 : w ^ 49 = -w)
  have wp50 : w ^ 50 = -w ^ 2 := (by simpa using w_pow_step48 hw 2 : w ^ 50 = -w ^ 2)
  have wp52 : w ^ 52 = -w ^ 4 := (by simpa using w_pow_step48 hw 4 : w ^ 52 = -w ^ 4)
  have wp54 : w ^ 54 = -w ^ 6 := (by simpa using w_pow_step48 hw 6 : w ^ 54 = -w ^ 6)
  have wp55 : w ^ 55 = -w ^ 7 := (by simpa using w_pow_step48 hw 7 : w ^ 55 = -w ^ 7)
  have wp56 : w ^ 56 = -w ^ 8 := (by simpa using w_pow_step48 hw 8 : w ^ 56 = -w ^ 8)
  have he01 : ∀ a ∈ ({10, 18} : Finset (ZMod 32)),
      (class4F w 0).eval (w ^ a.val) = (class4F w 1).eval (w ^ a.val) ∧
      (class4G w 0).eval (w ^ a.val) = (class4G w 1).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 10 ∨ a = 18) with rfl | rfl
    · rw [show (10 : ZMod 32).val = 10 by decide]
      have hq : (w ^ 10) ^ 2 + (z w - z w ^ 5) * w ^ 10 + -(z w ^ 6) = 0 := by
        simp only [z]; ring
      constructor <;> simp only [class4F, class4G, eval_mul, eval_add,
        eval_pow, eval_C, eval_X, eval_zero, hq, zero_mul]
    · rw [show (18 : ZMod 32).val = 18 by decide, wp18]
      have hq : (-w ^ 2) ^ 2 + (z w - z w ^ 5) * (-w ^ 2) + -(z w ^ 6) = 0 := by
        simp only [z]; ring
      constructor <;> simp only [class4F, class4G, eval_mul, eval_add,
        eval_pow, eval_C, eval_X, eval_zero, hq, zero_mul]
  have he02 : ∀ a ∈ ({0, 8} : Finset (ZMod 32)),
      (class4F w 0).eval (w ^ a.val) = (class4F w 2).eval (w ^ a.val) ∧
      (class4G w 0).eval (w ^ a.val) = (class4G w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 0 ∨ a = 8) with rfl | rfl
    · rw [show (0 : ZMod 32).val = 0 by decide]
      constructor <;> simp only [class4F, class4G, eval_mul, eval_sub, eval_C, eval_X,
        eval_one, eval_zero, pow_zero, sub_self, zero_mul, mul_zero]
    · rw [show (8 : ZMod 32).val = 8 by decide]
      have hq : w ^ 8 - z w ^ 4 = 0 := by simp only [z]; ring
      constructor <;> simp only [class4F, class4G, eval_mul, eval_sub, eval_C, eval_X,
        eval_one, eval_zero, hq, mul_zero]
  have he03 : ∀ a ∈ ({1, 17} : Finset (ZMod 32)),
      (class4F w 0).eval (w ^ a.val) = (class4F w 3).eval (w ^ a.val) ∧
      (class4G w 0).eval (w ^ a.val) = (class4G w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 1 ∨ a = 17) with rfl | rfl
    · rw [show (1 : ZMod 32).val = 1 by decide]
      have hq : (w ^ 1) ^ 2 - z w = 0 := by simp only [z]; ring
      constructor <;> simp only [class4F, class4G, eval_mul, eval_sub, eval_pow, eval_C,
        eval_X, eval_zero, hq, zero_mul]
    · rw [show (17 : ZMod 32).val = 17 by decide, wp17]
      have hq : (-w) ^ 2 - z w = 0 := by simp only [z]; ring
      constructor <;> simp only [class4F, class4G, eval_mul, eval_sub, eval_pow, eval_C,
        eval_X, eval_zero, hq, zero_mul]
  have he12 : ∀ a ∈ ({6, 14} : Finset (ZMod 32)),
      (class4F w 1).eval (w ^ a.val) = (class4F w 2).eval (w ^ a.val) ∧
      (class4G w 1).eval (w ^ a.val) = (class4G w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 6 ∨ a = 14) with rfl | rfl
    · rw [show (6 : ZMod 32).val = 6 by decide]
      constructor
      · simp only [class4F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp18, wp22, wp34]; ring
      · simp only [class4G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp20, wp24, wp36]; ring
    · rw [show (14 : ZMod 32).val = 14 by decide]
      constructor
      · simp only [class4F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp16, wp24, wp32, wp34, wp38, wp50, wp54]; ring
      · simp only [class4G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp20, wp22, wp24, wp28, wp30, wp32, wp38, wp46, wp48, wp52, wp56];
        ring
  have he13 : ∀ a ∈ ({4, 20} : Finset (ZMod 32)),
      (class4F w 1).eval (w ^ a.val) = (class4F w 3).eval (w ^ a.val) ∧
      (class4G w 1).eval (w ^ a.val) = (class4G w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 4 ∨ a = 20) with rfl | rfl
    · rw [show (4 : ZMod 32).val = 4 by decide]
      constructor
      · simp only [class4F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp18, wp22, wp28, wp30]; ring
      · simp only [class4G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp16, wp18, wp26, wp30, wp32]; ring
    · rw [show (20 : ZMod 32).val = 20 by decide, wp20]
      constructor
      · simp only [class4F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp18, wp22, wp28, wp30]; ring
      · simp only [class4G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp16, wp18, wp26, wp30, wp32]; ring
  have he23 : ∀ a ∈ ({15, 31} : Finset (ZMod 32)),
      (class4F w 2).eval (w ^ a.val) = (class4F w 3).eval (w ^ a.val) ∧
      (class4G w 2).eval (w ^ a.val) = (class4G w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 15 ∨ a = 31) with rfl | rfl
    · rw [show (15 : ZMod 32).val = 15 by decide]
      constructor
      · simp only [class4F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp23, wp34, wp40, wp47, wp55]; ring
      · simp only [class4G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp17, wp23, wp34, wp42, wp49, wp55]; ring
    · rw [show (31 : ZMod 32).val = 31 by decide, wp31]
      constructor
      · simp only [class4F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp23, wp34, wp40, wp47, wp55]; ring
      · simp only [class4G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp17, wp23, wp34, wp42, wp49, wp55]; ring
  intro i j hij a ha
  fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
  · exact he01 a (by change a ∈ class4EdgeSet 0 1 at ha; exact ha)
  · exact he02 a (by change a ∈ class4EdgeSet 0 2 at ha; exact ha)
  · exact he03 a (by change a ∈ class4EdgeSet 0 3 at ha; exact ha)
  · exact he12 a (by change a ∈ class4EdgeSet 1 2 at ha; exact ha)
  · exact he13 a (by change a ∈ class4EdgeSet 1 3 at ha; exact ha)
  · exact he23 a (by change a ∈ class4EdgeSet 2 3 at ha; exact ha)

/-- **Universal Saturated Planar Quartet on `μ_32` (`Class 4`).** -/
theorem class4_universal_saturated_quartet {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (∀ i j k : Fin 4, i < j → j < k → triDet (class4F w) (class4G w) i j k ≠ 0) ∧
    (∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      ((class4F w i).eval (w ^ a.val) = (class4F w j).eval (w ^ a.val) ∧
       (class4G w i).eval (w ^ a.val) = (class4G w j).eval (w ^ a.val)) ↔
      a ∈ class4EdgeSet i j) := by
  refine universal_saturated_of_parts hw h2 (class4F w) (class4G w) class4EdgeSet
    (class4_f_natDegree_le w) (class4_g_natDegree_le w)
    (class4_triDet_coeff_six_ne_zero hw h2) (class4_pair_eq_on_edges hw) ?_ ?_ ?_
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.lt_def] at hij hjk <;> try omega
    all_goals decide
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · decide

end Class4

section Class5

variable {F : Type*} [Field F]

lemma class5_f_natDegree_le (w : F) (k : Fin 4) : (class5F w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class5F] <;> compute_degree!

lemma class5_g_natDegree_le (w : F) (k : Fin 4) : (class5G w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class5G] <;> compute_degree!

/-- All four triangle-determinant `X ^ 6` coefficients of Class 5 divide `2` or `4` in `ℤ[w ^
  2]`. -/
theorem class5_triDet_coeff_six_ne_zero {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (triDet (class5F w) (class5G w) 0 1 2).coeff 6 ≠ 0 ∧
    (triDet (class5F w) (class5G w) 0 1 3).coeff 6 ≠ 0 ∧
    (triDet (class5F w) (class5G w) 0 2 3).coeff 6 ≠ 0 ∧
    (triDet (class5F w) (class5G w) 1 2 3).coeff 6 ≠ 0 := by
  obtain ⟨hz8, hz9, hz10, hz11, hz12, hz13, hz14, _⟩ := z_pows hw
  have hf1 : (class5F w 1).coeff 3 = -z w ^ 2 + z w ^ 3 - z w ^ 6 + z w ^ 7 := by
    have : class5F w 1 = (X ^ 2 + C (0 : F) * X + C (z w ^ 7)) * (C (1 + z w - z w ^ 6 + z w ^ 7)
      + C (-z w ^ 2 + z w ^ 3 - z w ^ 6 + z w ^ 7) * X) := by
      simp only [class5F, map_zero, zero_mul, add_zero]
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hf2 : (class5F w 2).coeff 3 = 0 := by
    simp only [class5F]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hf3 : (class5F w 3).coeff 3 = -1 + z w ^ 3 - z w ^ 4 - z w ^ 7 := by
    have : class5F w 3 = (X ^ 2 + C (0 : F) * X + C (-z w)) * (C (1 - z w ^ 5 - z w ^ 6 + z w ^
      7) + C (-1 + z w ^ 3 - z w ^ 4 - z w ^ 7) * X) := by
      simp only [class5F, map_zero, zero_mul, add_zero, map_neg]; ring
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hg1 : (class5G w 1).coeff 3 = -1 + z w - z w ^ 6 - z w ^ 7 := by
    have : class5G w 1 = (X ^ 2 + C (0 : F) * X + C (z w ^ 7)) * (C (-1 + z w - z w ^ 4 + z w ^
      5) + C (-1 + z w - z w ^ 6 - z w ^ 7) * X) := by
      simp only [class5G, map_zero, zero_mul, add_zero]
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hg2 : (class5G w 2).coeff 3 = 1 - z w ^ 6 := by
    have : class5G w 2 = (X ^ 2 + C (0 : F) * X + C (-1 : F)) *
        (C (0 : F) + C (1 - z w ^ 6) * X) := by
      simp only [class5G, map_zero, zero_mul, add_zero, zero_add, map_neg, map_one]; ring
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hg3 : (class5G w 3).coeff 3 = 1 - z w ^ 5 + z w ^ 6 - z w ^ 7 := by
    have : class5G w 3 = (X ^ 2 + C (0 : F) * X + C (-z w)) * (C (z w - z w ^ 2 + z w ^ 5 - z w ^
      6) + C (1 - z w ^ 5 + z w ^ 6 - z w ^ 7) * X) := by
      simp only [class5G, map_zero, zero_mul, add_zero, map_neg]; ring
    rw [this]; exact coeff3_of_quad_lin _ _ _ _
  have hc012 : (triDet (class5F w) (class5G w) 0 1 2).coeff 6 = -1 + z w - z w ^ 2 + z w ^ 3 - z
    w ^ 4 + z w ^ 5 - z w ^ 6 + z w ^ 7 := by
    have hd : triDet (class5F w) (class5G w) 0 1 2 =
        class5F w 1 * class5G w 2 - class5G w 1 * class5F w 2 := by
      simp [triDet, class5F, class5G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (class5_f_natDegree_le w 1) (class5_g_natDegree_le w 2),
        coeff_mul_three_three (class5_g_natDegree_le w 1) (class5_f_natDegree_le w 2),
        hf1, hf2, hg1, hg2]; ring_nf; simp only [hz8, hz9, hz12, hz13]; ring
  have hc013 : (triDet (class5F w) (class5G w) 0 1 3).coeff 6 = -2 * z w + 2 * z w ^ 3 := by
    have hd : triDet (class5F w) (class5G w) 0 1 3 =
        class5F w 1 * class5G w 3 - class5G w 1 * class5F w 3 := by
      simp [triDet, class5F, class5G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (class5_f_natDegree_le w 1) (class5_g_natDegree_le w 3),
        coeff_mul_three_three (class5_g_natDegree_le w 1) (class5_f_natDegree_le w 3),
        hf1, hf3, hg1, hg3]; ring_nf; simp only [hz8, hz9, hz10, hz12, hz13, hz14]; ring
  have hc023 : (triDet (class5F w) (class5G w) 0 2 3).coeff 6 = 1 - z w + z w ^ 2 - z w ^ 3 + z w
    ^ 4 + z w ^ 5 - z w ^ 6 + z w ^ 7 := by
    have hd : triDet (class5F w) (class5G w) 0 2 3 =
        class5F w 2 * class5G w 3 - class5G w 2 * class5F w 3 := by
      simp [triDet, class5F, class5G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (class5_f_natDegree_le w 2) (class5_g_natDegree_le w 3),
        coeff_mul_three_three (class5_g_natDegree_le w 2) (class5_f_natDegree_le w 3),
        hf2, hf3, hg2, hg3]; ring_nf; simp only [hz9, hz10, hz13]; ring
  have hc123 : (triDet (class5F w) (class5G w) 1 2 3).coeff 6 = 2 * z w - 2 * z w ^ 3 + 2 * z w ^
    5 - 2 * z w ^ 6 + 2 * z w ^ 7 := by
    have hfour : triDet (class5F w) (class5G w) 1 2 3 =
        triDet (class5F w) (class5G w) 0 2 3 - triDet (class5F w) (class5G w) 0 1 3 +
        triDet (class5F w) (class5G w) 0 1 2 := by unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc012]
    intro heq
    have hmul : (-1 + z w - z w ^ 2 + z w ^ 3 - z w ^ 4 + z w ^ 5 - z w ^ 6 + z w ^ 7) * (-1 - z
      w) = (2 : F) := by
      ring_nf; simp only [hz8]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)
  · rw [hc013]
    intro heq
    have hmul : (-2 * z w + 2 * z w ^ 3) * (-z w - z w ^ 3 - z w ^ 5 + z w ^ 7) = (4 : F) := by
      ring_nf; simp only [hz8, hz10]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 2 h2) (by norm_num; exact hmul.symm)
  · rw [hc023]
    intro heq
    have hmul : (1 - z w + z w ^ 2 - z w ^ 3 + z w ^ 4 + z w ^ 5 - z w ^ 6 + z w ^ 7) * (-z w ^ 3
      - z w ^ 4) = (2 : F) := by
      ring_nf; simp only [hz8, hz11]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)
  · rw [hc123]
    intro heq
    have hmul : (2 * z w - 2 * z w ^ 3 + 2 * z w ^ 5 - 2 * z w ^ 6 + 2 * z w ^ 7) * (-2 - 3 * z w
      - 3 * z w ^ 2 - 3 * z w ^ 3 - 2 * z w ^ 4 - z w ^ 5 + z w ^ 7) = (2 : F) := by
      ring_nf; simp only [hz8, hz9, hz10, hz11, hz13, hz14]; ring
    rw [heq, zero_mul] at hmul
    exact (pow_ne_zero 1 h2) (by norm_num; exact hmul.symm)

/-- All six pairwise coincidence equalities of Class 5 on `μ_32` hold whenever `w ^ 16 = -1`. -/
theorem class5_pair_eq_on_edges {w : F} (hw : w ^ 16 = -1) :
    ∀ (i j : Fin 4), i < j → ∀ a ∈ class5EdgeSet i j,
      (class5F w i).eval (w ^ a.val) = (class5F w j).eval (w ^ a.val) ∧
      (class5G w i).eval (w ^ a.val) = (class5G w j).eval (w ^ a.val) := by
  have wp16 : w ^ 16 = -1 := (by simpa using w_pow_step hw 0 : w ^ 16 = -1)
  have wp17 : w ^ 17 = -w := (by simpa using w_pow_step hw 1 : w ^ 17 = -w)
  have wp18 : w ^ 18 = -w ^ 2 := (by simpa using w_pow_step hw 2 : w ^ 18 = -w ^ 2)
  have wp20 : w ^ 20 = -w ^ 4 := (by simpa using w_pow_step hw 4 : w ^ 20 = -w ^ 4)
  have wp22 : w ^ 22 = -w ^ 6 := (by simpa using w_pow_step hw 6 : w ^ 22 = -w ^ 6)
  have wp24 : w ^ 24 = -w ^ 8 := (by simpa using w_pow_step hw 8 : w ^ 24 = -w ^ 8)
  have wp26 : w ^ 26 = -w ^ 10 := (by simpa using w_pow_step hw 10 : w ^ 26 = -w ^ 10)
  have wp28 : w ^ 28 = -w ^ 12 := (by simpa using w_pow_step hw 12 : w ^ 28 = -w ^ 12)
  have wp30 : w ^ 30 = -w ^ 14 := (by simpa using w_pow_step hw 14 : w ^ 30 = -w ^ 14)
  have wp31 : w ^ 31 = -w ^ 15 := (by simpa using w_pow_step hw 15 : w ^ 31 = -w ^ 15)
  have wp32 : w ^ 32 = 1 := (by simpa using w_pow_step32 hw 0 : w ^ 32 = 1)
  have wp34 : w ^ 34 = w ^ 2 := (by simpa using w_pow_step32 hw 2 : w ^ 34 = w ^ 2)
  have wp36 : w ^ 36 = w ^ 4 := (by simpa using w_pow_step32 hw 4 : w ^ 36 = w ^ 4)
  have wp38 : w ^ 38 = w ^ 6 := (by simpa using w_pow_step32 hw 6 : w ^ 38 = w ^ 6)
  have wp40 : w ^ 40 = w ^ 8 := (by simpa using w_pow_step32 hw 8 : w ^ 40 = w ^ 8)
  have wp42 : w ^ 42 = w ^ 10 := (by simpa using w_pow_step32 hw 10 : w ^ 42 = w ^ 10)
  have wp44 : w ^ 44 = w ^ 12 := (by simpa using w_pow_step32 hw 12 : w ^ 44 = w ^ 12)
  have wp46 : w ^ 46 = w ^ 14 := (by simpa using w_pow_step32 hw 14 : w ^ 46 = w ^ 14)
  have wp48 : w ^ 48 = -1 := (by simpa using w_pow_step48 hw 0 : w ^ 48 = -1)
  have wp50 : w ^ 50 = -w ^ 2 := (by simpa using w_pow_step48 hw 2 : w ^ 50 = -w ^ 2)
  have wp52 : w ^ 52 = -w ^ 4 := (by simpa using w_pow_step48 hw 4 : w ^ 52 = -w ^ 4)
  have wp54 : w ^ 54 = -w ^ 6 := (by simpa using w_pow_step48 hw 6 : w ^ 54 = -w ^ 6)
  have wp56 : w ^ 56 = -w ^ 8 := (by simpa using w_pow_step48 hw 8 : w ^ 56 = -w ^ 8)
  have he01 : ∀ a ∈ ({15, 31} : Finset (ZMod 32)),
      (class5F w 0).eval (w ^ a.val) = (class5F w 1).eval (w ^ a.val) ∧
      (class5G w 0).eval (w ^ a.val) = (class5G w 1).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 15 ∨ a = 31) with rfl | rfl
    · rw [show (15 : ZMod 32).val = 15 by decide]
      have hq : (w ^ 15) ^ 2 + z w ^ 7 = 0 := by simp only [z]; ring_nf; rw [wp30]; ring
      constructor <;> simp only [class5F, class5G, eval_mul, eval_add, eval_pow, eval_C,
        eval_X, eval_zero, hq, zero_mul]
    · rw [show (31 : ZMod 32).val = 31 by decide, wp31]
      have hq : (-w ^ 15) ^ 2 + z w ^ 7 = 0 := by simp only [z]; ring_nf; rw [wp30]; ring
      constructor <;> simp only [class5F, class5G, eval_mul, eval_add, eval_pow, eval_C,
        eval_X, eval_zero, hq, zero_mul]
  have he02 : ∀ a ∈ ({0, 16} : Finset (ZMod 32)),
      (class5F w 0).eval (w ^ a.val) = (class5F w 2).eval (w ^ a.val) ∧
      (class5G w 0).eval (w ^ a.val) = (class5G w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 0 ∨ a = 16) with rfl | rfl
    · rw [show (0 : ZMod 32).val = 0 by decide]
      constructor <;> simp only [class5F, class5G, eval_mul, eval_sub, eval_pow, eval_C,
        eval_X, eval_one, eval_zero, pow_zero, one_pow, sub_self, mul_zero]
    · rw [show (16 : ZMod 32).val = 16 by decide, wp16]
      constructor <;> simp only [class5F, class5G, eval_mul, eval_sub, eval_pow, eval_C,
        eval_X, eval_one, eval_zero, neg_one_sq, sub_self, mul_zero]
  have he03 : ∀ a ∈ ({1, 17} : Finset (ZMod 32)),
      (class5F w 0).eval (w ^ a.val) = (class5F w 3).eval (w ^ a.val) ∧
      (class5G w 0).eval (w ^ a.val) = (class5G w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 1 ∨ a = 17) with rfl | rfl
    · rw [show (1 : ZMod 32).val = 1 by decide]
      have hq : (w ^ 1) ^ 2 - z w = 0 := by simp only [z]; ring
      constructor <;> simp only [class5F, class5G, eval_mul, eval_sub, eval_pow, eval_C,
        eval_X, eval_zero, hq, zero_mul]
    · rw [show (17 : ZMod 32).val = 17 by decide, wp17]
      have hq : (-w) ^ 2 - z w = 0 := by simp only [z]; ring
      constructor <;> simp only [class5F, class5G, eval_mul, eval_sub, eval_pow, eval_C,
        eval_X, eval_zero, hq, zero_mul]
  have he12 : ∀ a ∈ ({2, 10} : Finset (ZMod 32)),
      (class5F w 1).eval (w ^ a.val) = (class5F w 2).eval (w ^ a.val) ∧
      (class5G w 1).eval (w ^ a.val) = (class5G w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 2 ∨ a = 10) with rfl | rfl
    · rw [show (2 : ZMod 32).val = 2 by decide]
      constructor
      · simp only [class5F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp16, wp22, wp26, wp30]; ring
      · simp only [class5G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp18, wp20, wp22, wp24, wp28, wp30]; ring
    · rw [show (10 : ZMod 32).val = 10 by decide]
      constructor
      · simp only [class5F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp16, wp22, wp26, wp30, wp38, wp42, wp44]; ring
      · simp only [class5G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp16, wp20, wp22, wp26, wp28, wp30, wp32, wp36, wp38, wp44]; ring
  have he13 : ∀ a ∈ ({4, 12} : Finset (ZMod 32)),
      (class5F w 1).eval (w ^ a.val) = (class5F w 3).eval (w ^ a.val) ∧
      (class5G w 1).eval (w ^ a.val) = (class5G w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 4 ∨ a = 12) with rfl | rfl
    · rw [show (4 : ZMod 32).val = 4 by decide]
      constructor
      · simp only [class5F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp16, wp18, wp22, wp26, wp28, wp30, wp32]; ring
      · simp only [class5G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp16, wp20, wp24, wp30, wp32]; ring
    · rw [show (12 : ZMod 32).val = 12 by decide]
      constructor
      · simp only [class5F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp16, wp20, wp22, wp30, wp32, wp34, wp36, wp38, wp44, wp48, wp50]; ring
      · simp only [class5G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring_nf;
        simp only [wp16, wp22, wp24, wp28, wp32, wp36, wp40, wp46, wp48]; ring
  have he23 : ∀ a ∈ ({6, 14} : Finset (ZMod 32)),
      (class5F w 2).eval (w ^ a.val) = (class5F w 3).eval (w ^ a.val) ∧
      (class5G w 2).eval (w ^ a.val) = (class5G w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 6 ∨ a = 14) with rfl | rfl
    · rw [show (6 : ZMod 32).val = 6 by decide]
      constructor
      · simp only [class5F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp18, wp24, wp32]; ring
      · simp only [class5G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp16, wp20, wp22, wp24, wp28, wp30, wp32]; ring
    · rw [show (14 : ZMod 32).val = 14 by decide]
      constructor
      · simp only [class5F, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp22, wp24, wp30, wp38, wp48, wp50, wp56]; ring
      · simp only [class5G, z, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one];
        ring_nf; simp only [wp16, wp28, wp30, wp32, wp38, wp40, wp52, wp54, wp56]; ring
  intro i j hij a ha
  fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
  · exact he01 a (by change a ∈ class5EdgeSet 0 1 at ha; exact ha)
  · exact he02 a (by change a ∈ class5EdgeSet 0 2 at ha; exact ha)
  · exact he03 a (by change a ∈ class5EdgeSet 0 3 at ha; exact ha)
  · exact he12 a (by change a ∈ class5EdgeSet 1 2 at ha; exact ha)
  · exact he13 a (by change a ∈ class5EdgeSet 1 3 at ha; exact ha)
  · exact he23 a (by change a ∈ class5EdgeSet 2 3 at ha; exact ha)

/-- **Universal Saturated Planar Quartet on `μ_32` (`Class 5`).** -/
theorem class5_universal_saturated_quartet {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (∀ i j k : Fin 4, i < j → j < k → triDet (class5F w) (class5G w) i j k ≠ 0) ∧
    (∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      ((class5F w i).eval (w ^ a.val) = (class5F w j).eval (w ^ a.val) ∧
       (class5G w i).eval (w ^ a.val) = (class5G w j).eval (w ^ a.val)) ↔
      a ∈ class5EdgeSet i j) := by
  refine universal_saturated_of_parts hw h2 (class5F w) (class5G w) class5EdgeSet
    (class5_f_natDegree_le w) (class5_g_natDegree_le w)
    (class5_triDet_coeff_six_ne_zero hw h2) (class5_pair_eq_on_edges hw) ?_ ?_ ?_
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.lt_def] at hij hjk <;> try omega
    all_goals decide
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · decide

end Class5

section Class3RawMap

variable {F : Type*} [Field F]

lemma class3Raw_f_natDegree_le (w : F) (k : Fin 4) : (class3RawF w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class3RawF] <;> compute_degree!

lemma class3Raw_g_natDegree_le (w : F) (k : Fin 4) : (class3RawG w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class3RawG] <;> compute_degree!

/-- **Exact `GL_2(F)` equivalence between `Fam2(w ^ 8, w ^ 2)` and raw `Class 3`**
(`x ↦ x`, `head_perm = id`, zero shift, unit `det = z - z ^ 5 + z ^ 7`). -/
theorem class3_gl2_equiv_fam2 {w : F} (hw : w ^ 16 = -1) :
    let i := w ^ 8
    let t := w ^ 2
    let b := (-z w + z w ^ 3 - z w ^ 5 - z w ^ 7 : F)
    let c := (-2 * z w ^ 4 + 2 * z w ^ 6 : F)
    let d := (-1 + z w + z w ^ 2 + z w ^ 3 + z w ^ 4 - z w ^ 5 - z w ^ 6 + z w ^ 7 : F)
    let ai := (1 + z w + z w ^ 2 + z w ^ 3 + z w ^ 4 + z w ^ 5 + z w ^ 6 + z w ^ 7 : F)
    let bi := (-1 - z w ^ 2 + z w ^ 4 + z w ^ 6 : F)
    let ci := (2 * z w + 2 * z w ^ 3 : F)
    ((z w - z w ^ 5 + z w ^ 7) * (z w + z w ^ 3 - z w ^ 7) = (1 : F)) ∧
    (∀ k : Fin 4,
      C (2 : F) * class3RawF w k = C b * fam2G i t k ∧
      C (2 : F) * class3RawG w k = C c * fam2F i t k + C d * fam2G i t k) ∧
    (∀ k : Fin 4,
      C (2 : F) * fam2F i t k = C ai * class3RawF w k + C bi * class3RawG w k ∧
      C (2 : F) * fam2G i t k = C ci * class3RawF w k) := by
  intro i t b c d ai bi ci
  obtain ⟨hz8, _, hz10, _, hz12, _, hz14, _⟩ := z_pows hw
  obtain ⟨s16, s32, _⟩ := cw_step_pows hw
  have hunit : (z w - z w ^ 5 + z w ^ 7) * (z w + z w ^ 3 - z w ^ 7) = (1 : F) := by
    ring_nf; simp only [hz8, hz10, hz12, hz14]; ring
  have c_16 : (C w : F[X]) ^ 16 = -1 := by simpa using s16 0
  have c_18 : (C w : F[X]) ^ 18 = -(C w : F[X]) ^ 2 := by simpa using s16 2
  have c_20 : (C w : F[X]) ^ 20 = -(C w : F[X]) ^ 4 := by simpa using s16 4
  have c_22 : (C w : F[X]) ^ 22 = -(C w : F[X]) ^ 6 := by simpa using s16 6
  have c_24 : (C w : F[X]) ^ 24 = -(C w : F[X]) ^ 8 := by simpa using s16 8
  have c_26 : (C w : F[X]) ^ 26 = -(C w : F[X]) ^ 10 := by simpa using s16 10
  have c_28 : (C w : F[X]) ^ 28 = -(C w : F[X]) ^ 12 := by simpa using s16 12
  have c_30 : (C w : F[X]) ^ 30 = -(C w : F[X]) ^ 14 := by simpa using s16 14
  have c_32 : (C w : F[X]) ^ 32 = 1 := by simpa using s32 0
  have c_34 : (C w : F[X]) ^ 34 = (C w : F[X]) ^ 2 := by simpa using s32 2
  have c_36 : (C w : F[X]) ^ 36 = (C w : F[X]) ^ 4 := by simpa using s32 4
  have c_38 : (C w : F[X]) ^ 38 = (C w : F[X]) ^ 6 := by simpa using s32 6
  have c_42 : (C w : F[X]) ^ 42 = (C w : F[X]) ^ 10 := by simpa using s32 10
  refine ⟨hunit, ?_, ?_⟩
  · intro k; fin_cases k
    · exact ⟨by simp [class3RawF, fam2G], by simp [class3RawG, fam2F, fam2G]⟩
    all_goals
      refine ⟨?_, ?_⟩ <;>
        (simp only [class3RawF, class3RawG, fam2F, fam2G, z, i, t, b, c, d,
           map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
         ring_nf
         simp only [c_16, c_18, c_20, c_22, c_24, c_26, c_28, c_30,
           c_32, c_34, c_36, c_38, c_42]
         ring)
  · intro k; fin_cases k
    · exact ⟨by simp [class3RawF, class3RawG, fam2F], by simp [class3RawF, fam2G]⟩
    all_goals
      refine ⟨?_, ?_⟩ <;>
        (simp only [class3RawF, class3RawG, fam2F, fam2G, z, i, t, ai, bi, ci,
           map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
         ring_nf
         simp only [c_16, c_18, c_20, c_22, c_24, c_26, c_28, c_30]
         ring)

/-- **Universal Saturated Planar Quartet on `μ_32` (raw `Class 3`).** -/
theorem class3_universal_saturated_quartet {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (∀ i j k : Fin 4, i < j → j < k → triDet (class3RawF w) (class3RawG w) i j k ≠ 0) ∧
    (∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      ((class3RawF w i).eval (w ^ a.val) = (class3RawF w j).eval (w ^ a.val) ∧
       (class3RawG w i).eval (w ^ a.val) = (class3RawG w j).eval (w ^ a.val)) ↔
      a ∈ class3EdgeSet i j) := by
  have hi : (w ^ 8) ^ 2 = -1 := by rw [← pow_mul]; simpa using hw
  have ht : (w ^ 2) * ((w ^ 2) ^ 4 - 1) ≠ 0 := by
    have hpow2 : w ^ 2 ≠ 0 := pow_ne_zero 2 (fun h0 => by simp [h0] at hw)
    have ht4 : (w ^ 2) ^ 4 - 1 ≠ 0 := by
      intro h; have h8 : w ^ 8 = 1 := by linear_combination h
      have h16 : w ^ 16 = 1 := by rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]; ring
      rw [hw] at h16; exact h2 (by linear_combination -h16)
    exact mul_ne_zero hpow2 ht4
  obtain ⟨hfam_c, he01, he02, he03, he12, he13, he23⟩ := fam2_universal hi h2 ht
  obtain ⟨hunit, hfwd, _⟩ := class3_gl2_equiv_fam2 hw
  have hdet_ne : -(-z w + z w ^ 3 - z w ^ 5 - z w ^ 7 : F) * (-2 * z w ^ 4 + 2 * z w ^ 6 : F) ≠ 0
    := by
    obtain ⟨hz8, hz9, hz10, hz11, hz12, hz13, _, _⟩ := z_pows hw
    have heq : -(-z w + z w ^ 3 - z w ^ 5 - z w ^ 7 : F) * (-2 * z w ^ 4 + 2 * z w ^ 6 : F) = 4 *
      (z w - z w ^ 5 + z w ^ 7) := by
      ring_nf; simp only [hz9, hz13]; ring
    rw [heq]
    have h4 : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
    exact mul_ne_zero h4 (fun h0 => one_ne_zero (by rw [h0, zero_mul] at hunit; exact hunit.symm))
  have htri_scale : ∀ a b c : Fin 4,
      C (4 : F) * triDet (class3RawF w) (class3RawG w) a b c =
      C (-(-z w + z w ^ 3 - z w ^ 5 - z w ^ 7 : F) * (-2 * z w ^ 4 + 2 * z w ^ 6 : F)) *
        triDet (fam2F (w ^ 8) (w ^ 2)) (fam2G (w ^ 8) (w ^ 2)) a b c := by
    intro a b c
    obtain ⟨ha1, ha2⟩ := hfwd a; obtain ⟨hb1, hb2⟩ := hfwd b; obtain ⟨hc1, hc2⟩ := hfwd c
    have : C (4 : F) * triDet (class3RawF w) (class3RawG w) a b c =
        (C (2 : F) * class3RawF w b - C (2 : F) * class3RawF w a) *
        (C (2 : F) * class3RawG w c - C (2 : F) * class3RawG w a) -
        (C (2 : F) * class3RawG w b - C (2 : F) * class3RawG w a) *
        (C (2 : F) * class3RawF w c - C (2 : F) * class3RawF w a) := by
      unfold triDet; simp only [show (4 : F) = 2 * 2 by norm_num, map_mul]; ring
    rw [this, ha1, ha2, hb1, hb2, hc1, hc2]; unfold triDet; simp only [map_mul, map_neg]; ring
  have hc_raw : ∀ a b c : Fin 4,
      (triDet (fam2F (w ^ 8) (w ^ 2)) (fam2G (w ^ 8) (w ^ 2)) a b c).coeff 6 ≠ 0 →
      (triDet (class3RawF w) (class3RawG w) a b c).coeff 6 ≠ 0 := by
    intro a b c hne h0
    have hs := congrArg (fun p : F[X] => p.coeff 6) (htri_scale a b c)
    simp only [coeff_C_mul, h0, mul_zero] at hs
    exact (mul_ne_zero hdet_ne hne) hs.symm
  have hpair_fam : ∀ i j : Fin 4, ∀ x : F,
      (fam2F (w ^ 8) (w ^ 2) i).eval x = (fam2F (w ^ 8) (w ^ 2) j).eval x →
      (fam2G (w ^ 8) (w ^ 2) i).eval x = (fam2G (w ^ 8) (w ^ 2) j).eval x →
      (class3RawF w i).eval x = (class3RawF w j).eval x ∧
      (class3RawG w i).eval x = (class3RawG w j).eval x := by
    intro i j x hfx hgx
    obtain ⟨hi1, hi2⟩ := hfwd i; obtain ⟨hj1, hj2⟩ := hfwd j
    refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩
    · have h1 := congrArg (Polynomial.eval x) hi1
      have h2' := congrArg (Polynomial.eval x) hj1
      simp only [eval_mul, eval_C] at h1 h2'; rw [h1, h2', hgx]
    · have h1 := congrArg (Polynomial.eval x) hi2
      have h2' := congrArg (Polynomial.eval x) hj2
      simp only [eval_add, eval_mul, eval_C] at h1 h2'; rw [h1, h2', hfx, hgx]
  have hw24 : w ^ 24 = -w ^ 8 := by simpa using w_pow_step hw 8
  have hw26 : w ^ 26 = -w ^ 10 := by simpa using w_pow_step hw 10
  have hw34 : w ^ 34 = w ^ 2 := by simpa using w_pow_step32 hw 2
  have hw42 : w ^ 42 = w ^ 10 := by simpa using w_pow_step32 hw 10
  have hw58 : w ^ 58 = -w ^ 10 := by simpa using w_pow_step48 hw 10
  have h01 : ∀ a ∈ class3EdgeSet 0 1,
      (class3RawF w 0).eval (w ^ a.val) = (class3RawF w 1).eval (w ^ a.val) ∧
      (class3RawG w 0).eval (w ^ a.val) = (class3RawG w 1).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class3EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 13 ∨ a = 29) with rfl | rfl
    · have hp := he01 (w ^ (13 : ZMod 32).val) (by
        rw [show (13 : ZMod 32).val = 13 by decide, ← pow_mul]; norm_num; rw [hw26]; ring)
      exact hpair_fam 0 1 _ hp.1.symm hp.2.symm
    · have hp := he01 (w ^ (29 : ZMod 32).val) (by
        rw [show (29 : ZMod 32).val = 29 by decide, ← pow_mul]; norm_num; rw [hw58]; ring)
      exact hpair_fam 0 1 _ hp.1.symm hp.2.symm
  have h02 : ∀ a ∈ class3EdgeSet 0 2,
      (class3RawF w 0).eval (w ^ a.val) = (class3RawF w 2).eval (w ^ a.val) ∧
      (class3RawG w 0).eval (w ^ a.val) = (class3RawG w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class3EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 0 ∨ a = 2) with rfl | rfl
    · have hp := he02 (w ^ (0 : ZMod 32).val) (Or.inl (by
        rw [show (0 : ZMod 32).val = 0 by decide]; simp))
      exact hpair_fam 0 2 _ hp.1.symm hp.2.symm
    · have hp := he02 (w ^ (2 : ZMod 32).val) (Or.inr (by
        rw [show (2 : ZMod 32).val = 2 by decide]))
      exact hpair_fam 0 2 _ hp.1.symm hp.2.symm
  have h03 : ∀ a ∈ class3EdgeSet 0 3,
      (class3RawF w 0).eval (w ^ a.val) = (class3RawF w 3).eval (w ^ a.val) ∧
      (class3RawG w 0).eval (w ^ a.val) = (class3RawG w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class3EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 8 ∨ a = 10) with rfl | rfl
    · have hp := he03 (w ^ (8 : ZMod 32).val) (Or.inl (by
        rw [show (8 : ZMod 32).val = 8 by decide]))
      exact hpair_fam 0 3 _ hp.1.symm hp.2.symm
    · have hp := he03 (w ^ (10 : ZMod 32).val) (Or.inr (by
        rw [show (10 : ZMod 32).val = 10 by decide]; ring))
      exact hpair_fam 0 3 _ hp.1.symm hp.2.symm
  have h12 : ∀ a ∈ class3EdgeSet 1 2,
      (class3RawF w 1).eval (w ^ a.val) = (class3RawF w 2).eval (w ^ a.val) ∧
      (class3RawG w 1).eval (w ^ a.val) = (class3RawG w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class3EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 5 ∨ a = 21) with rfl | rfl
    · have hp := he12 (w ^ (5 : ZMod 32).val) (by
        rw [show (5 : ZMod 32).val = 5 by decide, ← pow_mul]; norm_num; ring)
      exact hpair_fam 1 2 _ hp.1 hp.2
    · have hp := he12 (w ^ (21 : ZMod 32).val) (by
        rw [show (21 : ZMod 32).val = 21 by decide, ← pow_mul]; norm_num; rw [hw42]; ring)
      exact hpair_fam 1 2 _ hp.1 hp.2
  have h13 : ∀ a ∈ class3EdgeSet 1 3,
      (class3RawF w 1).eval (w ^ a.val) = (class3RawF w 3).eval (w ^ a.val) ∧
      (class3RawG w 1).eval (w ^ a.val) = (class3RawG w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class3EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 1 ∨ a = 17) with rfl | rfl
    · have hp := he13 (w ^ (1 : ZMod 32).val) (by
        rw [show (1 : ZMod 32).val = 1 by decide]; ring)
      exact hpair_fam 1 3 _ hp.1 hp.2
    · have hp := he13 (w ^ (17 : ZMod 32).val) (by
        rw [show (17 : ZMod 32).val = 17 by decide, ← pow_mul]; norm_num; exact hw34)
      exact hpair_fam 1 3 _ hp.1 hp.2
  have h23 : ∀ a ∈ class3EdgeSet 2 3,
      (class3RawF w 2).eval (w ^ a.val) = (class3RawF w 3).eval (w ^ a.val) ∧
      (class3RawG w 2).eval (w ^ a.val) = (class3RawG w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class3EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 24 ∨ a = 26) with rfl | rfl
    · have hp := he23 (w ^ (24 : ZMod 32).val) (Or.inl (by
        rw [show (24 : ZMod 32).val = 24 by decide]; exact hw24))
      exact hpair_fam 2 3 _ hp.1 hp.2
    · have hp := he23 (w ^ (26 : ZMod 32).val) (Or.inr (by
        rw [show (26 : ZMod 32).val = 26 by decide]; rw [hw26]; ring))
      exact hpair_fam 2 3 _ hp.1 hp.2
  refine universal_saturated_of_parts hw h2 (class3RawF w) (class3RawG w) class3EdgeSet
    (class3Raw_f_natDegree_le w) (class3Raw_g_natDegree_le w)
    ⟨hc_raw 0 1 2 hfam_c.1, hc_raw 0 1 3 hfam_c.2.1,
     hc_raw 0 2 3 hfam_c.2.2.1, hc_raw 1 2 3 hfam_c.2.2.2⟩ ?_ ?_ ?_ ?_
  · intro i j hij a ha
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
    · exact h01 a (by change a ∈ class3EdgeSet 0 1 at ha; exact ha)
    · exact h02 a (by change a ∈ class3EdgeSet 0 2 at ha; exact ha)
    · exact h03 a (by change a ∈ class3EdgeSet 0 3 at ha; exact ha)
    · exact h12 a (by change a ∈ class3EdgeSet 1 2 at ha; exact ha)
    · exact h13 a (by change a ∈ class3EdgeSet 1 3 at ha; exact ha)
    · exact h23 a (by change a ∈ class3EdgeSet 2 3 at ha; exact ha)
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.lt_def] at hij hjk <;> try omega
    all_goals decide
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · decide

end Class3RawMap

section Class2RawAndSeparation

variable {F : Type*} [Field F]

lemma class2Raw_f_natDegree_le (w : F) (k : Fin 4) : (class2RawF w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class2RawF] <;> compute_degree!

lemma class2Raw_g_natDegree_le (w : F) (k : Fin 4) : (class2RawG w k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [class2RawG] <;> compute_degree!

/-- **Exact `GL_2(F)` equivalence between `σ_5(Fam2(w ^ 8, w ^ 4))(-i * X)`
(shifted, `perm = (2,1,3,0)`) and raw `Class 2`.** -/
theorem class2_gl2_equiv_fam2_sigma5 {w : F} (hw : w ^ 16 = -1) :
    let w' := w ^ 5
    let i := w ^ 8
    let fSrc : Fin 4 → F[X] := fun k =>
      (fam2F (w' ^ 8) (w' ^ 4) (class2InvPerm k)).comp (C (-i) * X) -
      (fam2F (w' ^ 8) (w' ^ 4) 3).comp (C (-i) * X)
    let gSrc : Fin 4 → F[X] := fun k =>
      (fam2G (w' ^ 8) (w' ^ 4) (class2InvPerm k)).comp (C (-i) * X) -
      (fam2G (w' ^ 8) (w' ^ 4) 3).comp (C (-i) * X)
    let a := (-2 + 2 * z w ^ 2 - 2 * z w ^ 4 + 2 * z w ^ 6 : F)
    let b := (-2 + z w ^ 2 + 2 * z w ^ 4 - z w ^ 6 : F)
    let c := (2 - 4 * z w ^ 4 + 4 * z w ^ 6 : F)
    let d := (-3 + 3 * z w ^ 2 - z w ^ 4 - z w ^ 6 : F)
    let ai := (-2 + 2 * z w ^ 2 - z w ^ 4 - z w ^ 6 : F)
    let bi := (1 + 2 * z w ^ 6 : F)
    let ci := (-2 - z w ^ 2 + 2 * z w ^ 4 - 3 * z w ^ 6 : F)
    let di := (2 * z w ^ 2 - 2 * z w ^ 4 : F)
    (w' ^ 16 = -1 ∧ w' ^ 8 = w ^ 8 ∧ w' ^ 4 = -w ^ 4) ∧
    (a * d - b * c = 2 * (-z w ^ 2 + z w ^ 6) ∧
     ai * di - bi * ci = -z w ^ 2 + z w ^ 6 ∧
     (-z w ^ 2 + z w ^ 6) ^ 2 = (2 : F)) ∧
    (∀ k : Fin 4,
      C (2 : F) * class2RawF w k = C a * fSrc k + C b * gSrc k ∧
      C (2 : F) * class2RawG w k = C c * fSrc k + C d * gSrc k) ∧
    (∀ k : Fin 4,
      fSrc k = C ai * class2RawF w k + C bi * class2RawG w k ∧
      gSrc k = C ci * class2RawF w k + C di * class2RawG w k) := by
  intro w' i fSrc gSrc a b c d ai bi ci di
  obtain ⟨hz8, _, hz10, _, hz12, _, _, _⟩ := z_pows hw
  obtain ⟨s16, s32, _⟩ := cw_step_pows hw
  have c16 : (C w : F[X]) ^ 16 = -1 := by simpa using s16 0
  have c20 : (C w : F[X]) ^ 20 = -(C w : F[X]) ^ 4 := by simpa using s16 4
  have c24 : (C w : F[X]) ^ 24 = -(C w : F[X]) ^ 8 := by simpa using s16 8
  have c28 : (C w : F[X]) ^ 28 = -(C w : F[X]) ^ 12 := by simpa using s16 12
  have c32 : (C w : F[X]) ^ 32 = 1 := by simpa using s32 0
  have c36 : (C w : F[X]) ^ 36 = (C w : F[X]) ^ 4 := by simpa using s32 4
  have c40 : (C w : F[X]) ^ 40 = (C w : F[X]) ^ 8 := by simpa using s32 8
  have c44 : (C w : F[X]) ^ 44 = (C w : F[X]) ^ 12 := by simpa using s32 12
  have hw'16 : w' ^ 16 = -1 := by
    calc w' ^ 16 = (w ^ 16) ^ 5 := by simp only [w']; ring
      _ = (-1) ^ 5 := by rw [hw]
      _ = -1 := by ring
  have hw'8 : w' ^ 8 = w ^ 8 := by
    calc w' ^ 8 = (w ^ 16) ^ 2 * w ^ 8 := by simp only [w']; ring
      _ = (-1) ^ 2 * w ^ 8 := by rw [hw]
      _ = w ^ 8 := by ring
  have hw'4 : w' ^ 4 = -w ^ 4 := by
    calc w' ^ 4 = w ^ 16 * w ^ 4 := by simp only [w']; ring
      _ = -1 * w ^ 4 := by rw [hw]
      _ = -w ^ 4 := by ring
  have hdet1 : a * d - b * c = 2 * (-z w ^ 2 + z w ^ 6) := by
    simp only [a, b, c, d]; ring_nf; simp only [hz8, hz10, hz12]; ring
  have hdet2 : ai * di - bi * ci = -z w ^ 2 + z w ^ 6 := by
    simp only [ai, bi, ci, di]; ring_nf; simp only [hz8, hz10, hz12]; ring
  have hsq : (-z w ^ 2 + z w ^ 6) ^ 2 = (2 : F) := by ring_nf; simp only [hz8, hz12]; ring
  have hf0 : (fam2F (w' ^ 8) (w' ^ 4) 0).comp (C (-i) * X) = 0 := by simp [fam2F]
  have hg0 : (fam2G (w' ^ 8) (w' ^ 4) 0).comp (C (-i) * X) = 0 := by simp [fam2G]
  have hf1 : (fam2F (w' ^ 8) (w' ^ 4) 1).comp (C (-i) * X) =
      C (-1 + z w ^ 2 - z w ^ 4 - z w ^ 6) + C (-1 + z w ^ 2 - z w ^ 4 + z w ^ 6) * X ^ 2 := by
    simp only [fam2F, hw'8, hw'4, z, i, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one]
    ring_nf; simp only [c16, c20, c24, c28]; ring
  have hg1 : (fam2G (w' ^ 8) (w' ^ 4) 1).comp (C (-i) * X) =
      C (2 + 2 * z w ^ 6) * X + C (2 - 2 * z w ^ 2) * X ^ 3 := by
    simp only [fam2G, hw'8, hw'4, z, i, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    ring_nf; simp only [c20, c24, c28, c32, c36, c40, c44]; ring
  have hf2 : (fam2F (w' ^ 8) (w' ^ 4) 2).comp (C (-i) * X) =
      C (2 - 2 * z w ^ 2 - 2 * z w ^ 4 + 2 * z w ^ 6) +
      C (-2 * z w ^ 2 + 4 * z w ^ 4 - 2 * z w ^ 6) * X +
      C (-4 + 4 * z w ^ 2 - 4 * z w ^ 4) * X ^ 2 + C (2 - 2 * z w ^ 4 + 4 * z w ^ 6) * X ^ 3 := by
    simp only [fam2F, hw'8, hw'4, z, i, sub_comp, mul_comp, C_comp, X_comp, one_comp]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    ring_nf; simp only [c16, c20, c24, c28, c32]; ring
  have hg2 : (fam2G (w' ^ 8) (w' ^ 4) 2).comp (C (-i) * X) =
      C (4 * z w ^ 2 - 4 * z w ^ 4 + 4 * z w ^ 6) + C (8 - 4 * z w ^ 2 + 4 * z w ^ 6) * X +
      C (-4 + 4 * z w ^ 4 - 4 * z w ^ 6) * X ^ 2 + C (4 * z w ^ 2 - 4 * z w ^ 4) * X ^ 3 := by
    simp only [fam2G, hw'8, hw'4, z, i, sub_comp, mul_comp, C_comp, X_comp, one_comp]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    ring_nf; simp only [c16, c20, c24, c28, c32, c36, c40]; ring
  have hf3 : (fam2F (w' ^ 8) (w' ^ 4) 3).comp (C (-i) * X) =
      C (2 * z w ^ 6) * X + C (-2 * z w ^ 4 + 2 * z w ^ 6) * X ^ 2 + C (-2 * z w ^ 4) * X ^ 3 :=
        by
    simp only [fam2F, hw'8, hw'4, z, i, sub_comp, mul_comp, C_comp, X_comp]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    ring_nf; simp only [c24, c28, c40, c44]; ring
  have hg3 : (fam2G (w' ^ 8) (w' ^ 4) 3).comp (C (-i) * X) =
      C (2 - 2 * z w ^ 4) + C (2 + 2 * z w ^ 2 - 2 * z w ^ 4 + 2 * z w ^ 6) * X +
      C (2 * z w ^ 2 + 2 * z w ^ 6) * X ^ 2 := by
    simp only [fam2G, hw'8, hw'4, z, i, sub_comp, mul_comp, C_comp, X_comp]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    ring_nf; simp only [c20, c24, c28, c32]; ring
  refine ⟨⟨hw'16, hw'8, hw'4⟩, ⟨hdet1, hdet2, hsq⟩, ?_, ?_⟩
  · intro k; fin_cases k
    · exact ⟨by simp [class2RawF, fSrc, gSrc, class2InvPerm],
        by simp [class2RawG, fSrc, gSrc, class2InvPerm]⟩
    all_goals
      refine ⟨?_, ?_⟩ <;>
        (simp only [class2RawF, class2RawG, fSrc, gSrc, class2InvPerm,
           hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3]
         simp only [z, a, b, c, d,
           map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
         ring_nf; simp only [c16, c20, c24]; ring)
  · intro k; fin_cases k
    · exact ⟨by simp [class2RawF, class2RawG, fSrc, class2InvPerm],
        by simp [class2RawF, class2RawG, gSrc, class2InvPerm]⟩
    all_goals
      refine ⟨?_, ?_⟩ <;>
        (simp only [class2RawF, class2RawG, fSrc, gSrc, class2InvPerm,
           hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3]
         simp only [z, ai, bi, ci, di,
           map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
         ring_nf; simp only [c16, c20, c24]; ring)

/-- **Universal Saturated Planar Quartet on `μ_32` (raw `Class 2`).** -/
theorem class2_universal_saturated_quartet {w : F} (hw : w ^ 16 = -1) (h2 : (2 : F) ≠ 0) :
    (∀ i j k : Fin 4, i < j → j < k → triDet (class2RawF w) (class2RawG w) i j k ≠ 0) ∧
    (∀ i j : Fin 4, i < j → ∀ a : ZMod 32,
      ((class2RawF w i).eval (w ^ a.val) = (class2RawF w j).eval (w ^ a.val) ∧
       (class2RawG w i).eval (w ^ a.val) = (class2RawG w j).eval (w ^ a.val)) ↔
      a ∈ class2EdgeSet i j) := by
  let w' := w ^ 5; let i := w ^ 8; let t := -w ^ 4
  let fSrc : Fin 4 → F[X] := fun k =>
    (fam2F (w' ^ 8) (w' ^ 4) (class2InvPerm k)).comp (C (-i) * X) -
    (fam2F (w' ^ 8) (w' ^ 4) 3).comp (C (-i) * X)
  let gSrc : Fin 4 → F[X] := fun k =>
    (fam2G (w' ^ 8) (w' ^ 4) (class2InvPerm k)).comp (C (-i) * X) -
    (fam2G (w' ^ 8) (w' ^ 4) 3).comp (C (-i) * X)
  obtain ⟨⟨_, hw'8, hw'4⟩, ⟨hdet1, _, hsq⟩, hfwd, _⟩ := class2_gl2_equiv_fam2_sigma5 hw
  have hi : i ^ 2 = -1 := by simp only [i, ← pow_mul]; simpa using hw
  have ht : t * (t ^ 4 - 1) ≠ 0 := by
    have ht0 : t ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 4 (fun h0 => by simp [h0] at hw))
    have ht4 : t ^ 4 - 1 ≠ 0 := by
      intro h
      have h16 : w ^ 16 = 1 := by
        have : t ^ 4 = w ^ 16 := by simp only [t]; ring
        rw [this] at h; exact sub_eq_zero.mp h
      rw [hw] at h16; exact h2 (by linear_combination -h16)
    exact mul_ne_zero ht0 ht4
  obtain ⟨hfam_c, he01, he02, he03, he12, he13, he23⟩ := fam2_universal hi h2 ht
  have hdet_ne : (-2 + 2 * z w ^ 2 - 2 * z w ^ 4 + 2 * z w ^ 6 : F) * (-3 + 3 * z w ^ 2 - z w ^ 4
    - z w ^ 6 : F) - (-2 + z w ^ 2 + 2 * z w ^ 4 - z w ^ 6 : F) * (2 - 4 * z w ^ 4 + 4 * z w ^ 6
    : F) ≠ 0 := by
    rw [hdet1]; refine mul_ne_zero h2 (fun h0 => h2 ?_)
    rw [h0] at hsq; norm_num at hsq; exact hsq.symm
  have htri_src : ∀ a b c : Fin 4,
      triDet fSrc gSrc a b c =
      (triDet (fam2F i t) (fam2G i t) (class2InvPerm a) (class2InvPerm b) (class2InvPerm c)).comp
        (C (-i) * X) := by
    intro a b c
    change ((fSrc b - fSrc a) * (gSrc c - gSrc a) - (gSrc b - gSrc a) * (fSrc c - fSrc a)) = _
    dsimp only [fSrc, gSrc]
    rw [hw'8, hw'4]
    change _ = (((fam2F i t (class2InvPerm b) - fam2F i t (class2InvPerm a)) *
      (fam2G i t (class2InvPerm c) - fam2G i t (class2InvPerm a)) -
      (fam2G i t (class2InvPerm b) - fam2G i t (class2InvPerm a)) *
      (fam2F i t (class2InvPerm c) - fam2F i t (class2InvPerm a))).comp (C (-i) * X))
    simp only [sub_comp, mul_comp]
    dsimp only [i, t]
    ring
  have hni6_ne : (-i) ^ 6 ≠ 0 :=
    pow_ne_zero 6 (neg_ne_zero.mpr (pow_ne_zero 8 (fun h0 => by simp [h0] at hw)))
  have htri_raw : ∀ a b c : Fin 4,
      C (4 : F) * triDet (class2RawF w) (class2RawG w) a b c =
      C ((-2 + 2 * z w ^ 2 - 2 * z w ^ 4 + 2 * z w ^ 6 : F) * (-3 + 3 * z w ^ 2 - z w ^ 4 - z w ^
        6 : F) - (-2 + z w ^ 2 + 2 * z w ^ 4 - z w ^ 6 : F) * (2 - 4 * z w ^ 4 + 4 * z w ^ 6 :
        F)) *
        triDet fSrc gSrc a b c := by
    intro a b c
    obtain ⟨ha1, ha2⟩ := hfwd a; obtain ⟨hb1, hb2⟩ := hfwd b; obtain ⟨hc1, hc2⟩ := hfwd c
    have : C (4 : F) * triDet (class2RawF w) (class2RawG w) a b c =
        (C (2 : F) * class2RawF w b - C (2 : F) * class2RawF w a) *
        (C (2 : F) * class2RawG w c - C (2 : F) * class2RawG w a) -
        (C (2 : F) * class2RawG w b - C (2 : F) * class2RawG w a) *
        (C (2 : F) * class2RawF w c - C (2 : F) * class2RawF w a) := by
      unfold triDet; simp only [show (4 : F) = 2 * 2 by norm_num, map_mul]; ring
    rw [this, ha1, ha2, hb1, hb2, hc1, hc2]; unfold triDet; simp only [map_sub, map_mul]; ring
  have hc_from_fam : ∀ a b c : Fin 4,
      (triDet (fam2F i t) (fam2G i t) (class2InvPerm a) (class2InvPerm b) (class2InvPerm
        c)).coeff 6
        ≠ 0 →
      (triDet (class2RawF w) (class2RawG w) a b c).coeff 6 ≠ 0 := by
    intro a b c hne h0
    have hs := congrArg (fun p : F[X] => p.coeff 6) (htri_raw a b c)
    simp only [coeff_C_mul, h0, mul_zero] at hs
    rw [htri_src, comp_C_mul_X_coeff_six] at hs
    exact (mul_ne_zero hdet_ne (mul_ne_zero hni6_ne hne)) hs.symm
  have hpair_raw : ∀ u v : Fin 4, ∀ x : F,
      (fam2F i t (class2InvPerm u)).eval (-i * x) = (fam2F i t (class2InvPerm v)).eval (-i * x) →
      (fam2G i t (class2InvPerm u)).eval (-i * x) = (fam2G i t (class2InvPerm v)).eval (-i * x) →
      (class2RawF w u).eval x = (class2RawF w v).eval x ∧
      (class2RawG w u).eval x = (class2RawG w v).eval x := by
    intro u v x hfx hgx
    obtain ⟨hu1, hu2⟩ := hfwd u; obtain ⟨hv1, hv2⟩ := hfwd v
    have hsf : (fSrc u).eval x = (fSrc v).eval x := by
      dsimp only [fSrc]; rw [hw'8, hw'4]; simp only [eval_sub, eval_comp, eval_mul, eval_C,
        eval_X]
      exact congrArg (· - (fam2F i t 3).eval (-i * x)) hfx
    have hsg : (gSrc u).eval x = (gSrc v).eval x := by
      dsimp only [gSrc]; rw [hw'8, hw'4]; simp only [eval_sub, eval_comp, eval_mul, eval_C,
        eval_X]
      exact congrArg (· - (fam2G i t 3).eval (-i * x)) hgx
    refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩
    · have h1 := congrArg (Polynomial.eval x) hu1
      have h2' := congrArg (Polynomial.eval x) hv1
      simp only [eval_add, eval_mul, eval_C] at h1 h2'; rw [h1, h2', hsf, hsg]
    · have h1 := congrArg (Polynomial.eval x) hu2
      have h2' := congrArg (Polynomial.eval x) hv2
      simp only [eval_add, eval_mul, eval_C] at h1 h2'; rw [h1, h2', hsf, hsg]
  have hw20 : w ^ 20 = -w ^ 4 := by simpa using w_pow_step hw 4
  have hw24 : w ^ 24 = -w ^ 8 := by simpa using w_pow_step hw 8
  have hw28 : w ^ 28 = -w ^ 12 := by simpa using w_pow_step hw 12
  have hw36 : w ^ 36 = w ^ 4 := by simpa using w_pow_step32 hw 4
  have hw44 : w ^ 44 = w ^ 12 := by simpa using w_pow_step32 hw 12
  have hw52 : w ^ 52 = -w ^ 4 := by simpa using w_pow_step48 hw 4
  have hw60 : w ^ 60 = -w ^ 12 := by simpa using w_pow_step48 hw 12
  have hw76 : w ^ 76 = w ^ 12 := by simpa using w_pow_step64 hw 12
  have h01 : ∀ a ∈ class2EdgeSet 0 1,
      (class2RawF w 0).eval (w ^ a.val) = (class2RawF w 1).eval (w ^ a.val) ∧
      (class2RawG w 0).eval (w ^ a.val) = (class2RawG w 1).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class2EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 2 ∨ a = 18) with rfl | rfl
    · have hp := he13 (-i * w ^ (2 : ZMod 32).val) (by
        rw [show (2 : ZMod 32).val = 2 by decide]; simp only [i, t]; ring_nf; rw [hw20])
      exact hpair_raw 0 1 _ hp.1.symm hp.2.symm
    · have hp := he13 (-i * w ^ (18 : ZMod 32).val) (by
        rw [show (18 : ZMod 32).val = 18 by decide]; simp only [i, t]; ring_nf; rw [hw52])
      exact hpair_raw 0 1 _ hp.1.symm hp.2.symm
  have h02 : ∀ a ∈ class2EdgeSet 0 2,
      (class2RawF w 0).eval (w ^ a.val) = (class2RawF w 2).eval (w ^ a.val) ∧
      (class2RawG w 0).eval (w ^ a.val) = (class2RawG w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class2EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 4 ∨ a = 16) with rfl | rfl
    · have hp := he03 (-i * w ^ (4 : ZMod 32).val) (Or.inr (by
        rw [show (4 : ZMod 32).val = 4 by decide]; simp only [i, t]; ring_nf))
      exact hpair_raw 0 2 _ hp.1 hp.2
    · have hp := he03 (-i * w ^ (16 : ZMod 32).val) (Or.inl (by
        rw [show (16 : ZMod 32).val = 16 by decide]; simp only [i]; ring_nf; rw [hw24]
        ring))
      exact hpair_raw 0 2 _ hp.1 hp.2
  have h03 : ∀ a ∈ class2EdgeSet 0 3,
      (class2RawF w 0).eval (w ^ a.val) = (class2RawF w 3).eval (w ^ a.val) ∧
      (class2RawG w 0).eval (w ^ a.val) = (class2RawG w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class2EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 0 ∨ a = 20) with rfl | rfl
    · have hp := he23 (-i * w ^ (0 : ZMod 32).val) (Or.inl (by
        rw [show (0 : ZMod 32).val = 0 by decide]; simp only [i]; ring))
      exact hpair_raw 0 3 _ hp.1.symm hp.2.symm
    · have hp := he23 (-i * w ^ (20 : ZMod 32).val) (Or.inr (by
        rw [show (20 : ZMod 32).val = 20 by decide]; simp only [i, t]; ring_nf; rw [hw28]
        ring))
      exact hpair_raw 0 3 _ hp.1.symm hp.2.symm
  have h12 : ∀ a ∈ class2EdgeSet 1 2,
      (class2RawF w 1).eval (w ^ a.val) = (class2RawF w 2).eval (w ^ a.val) ∧
      (class2RawG w 1).eval (w ^ a.val) = (class2RawG w 2).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class2EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 14 ∨ a = 30) with rfl | rfl
    · have hp := he01 (-i * w ^ (14 : ZMod 32).val) (by
        rw [show (14 : ZMod 32).val = 14 by decide]; simp only [i, t]; ring_nf; rw [hw44])
      exact hpair_raw 1 2 _ hp.1 hp.2
    · have hp := he01 (-i * w ^ (30 : ZMod 32).val) (by
        rw [show (30 : ZMod 32).val = 30 by decide]; simp only [i, t]; ring_nf; rw [hw76])
      exact hpair_raw 1 2 _ hp.1 hp.2
  have h13 : ∀ a ∈ class2EdgeSet 1 3,
      (class2RawF w 1).eval (w ^ a.val) = (class2RawF w 3).eval (w ^ a.val) ∧
      (class2RawG w 1).eval (w ^ a.val) = (class2RawG w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class2EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 6 ∨ a = 22) with rfl | rfl
    · have hp := he12 (-i * w ^ (6 : ZMod 32).val) (by
        rw [show (6 : ZMod 32).val = 6 by decide]; simp only [i, t]; ring_nf; rw [hw28])
      exact hpair_raw 1 3 _ hp.1 hp.2
    · have hp := he12 (-i * w ^ (22 : ZMod 32).val) (by
        rw [show (22 : ZMod 32).val = 22 by decide]; simp only [i, t]; ring_nf; rw [hw60])
      exact hpair_raw 1 3 _ hp.1 hp.2
  have h23 : ∀ a ∈ class2EdgeSet 2 3,
      (class2RawF w 2).eval (w ^ a.val) = (class2RawF w 3).eval (w ^ a.val) ∧
      (class2RawG w 2).eval (w ^ a.val) = (class2RawG w 3).eval (w ^ a.val) := by
    intro a ha
    rcases (by simpa only [class2EdgeSet, Finset.mem_insert, Finset.mem_singleton] using ha :
        a = 8 ∨ a = 28) with rfl | rfl
    · have hp := he02 (-i * w ^ (8 : ZMod 32).val) (Or.inl (by
        rw [show (8 : ZMod 32).val = 8 by decide]; simp only [i]; ring_nf; rw [hw]
        ring))
      exact hpair_raw 2 3 _ hp.1.symm hp.2.symm
    · have hp := he02 (-i * w ^ (28 : ZMod 32).val) (Or.inr (by
        rw [show (28 : ZMod 32).val = 28 by decide]; simp only [i, t]; ring_nf; rw [hw36]))
      exact hpair_raw 2 3 _ hp.1.symm hp.2.symm
  refine universal_saturated_of_parts hw h2 (class2RawF w) (class2RawG w) class2EdgeSet
    (class2Raw_f_natDegree_le w) (class2Raw_g_natDegree_le w) ?_ ?_ ?_ ?_ ?_
  · refine ⟨hc_from_fam 0 1 2 ?_, hc_from_fam 0 1 3 ?_,
      hc_from_fam 0 2 3 ?_, hc_from_fam 1 2 3 ?_⟩
    · have : triDet (fam2F i t) (fam2G i t) 3 1 0 = -triDet (fam2F i t) (fam2G i t) 0 1 3 := by
        unfold triDet; ring
      simp only [class2InvPerm, this, coeff_neg]; exact neg_ne_zero.mpr hfam_c.2.1
    · have : triDet (fam2F i t) (fam2G i t) 3 1 2 = triDet (fam2F i t) (fam2G i t) 1 2 3 := by
        unfold triDet; ring
      simp only [class2InvPerm, this]; exact hfam_c.2.2.2
    · have : triDet (fam2F i t) (fam2G i t) 3 0 2 = triDet (fam2F i t) (fam2G i t) 0 2 3 := by
        unfold triDet; ring
      simp only [class2InvPerm, this]; exact hfam_c.2.2.1
    · have : triDet (fam2F i t) (fam2G i t) 1 0 2 = -triDet (fam2F i t) (fam2G i t) 0 1 2 := by
        unfold triDet; ring
      simp only [class2InvPerm, this, coeff_neg]; exact neg_ne_zero.mpr hfam_c.1
  · intro u v hij a ha
    fin_cases u <;> fin_cases v <;> simp only [Fin.lt_def] at hij <;> try omega
    · exact h01 a (by change a ∈ class2EdgeSet 0 1 at ha; exact ha)
    · exact h02 a (by change a ∈ class2EdgeSet 0 2 at ha; exact ha)
    · exact h03 a (by change a ∈ class2EdgeSet 0 3 at ha; exact ha)
    · exact h12 a (by change a ∈ class2EdgeSet 1 2 at ha; exact ha)
    · exact h13 a (by change a ∈ class2EdgeSet 1 3 at ha; exact ha)
    · exact h23 a (by change a ∈ class2EdgeSet 2 3 at ha; exact ha)
  · intro u v k huv hvk
    fin_cases u <;> fin_cases v <;> fin_cases k <;>
      simp only [Fin.lt_def] at huv hvk <;> try omega
    all_goals decide
  · intro u v; fin_cases u <;> fin_cases v <;> rfl
  · decide

/-- **Universal Möbius invariance of the cross-ratio `j`-function** in symmetric coordinates. -/
theorem jSP_mobius_eq (a b c d r1 r2 r3 r4 : F)
    (hdet : a * d - b * c ≠ 0)
    (hd1 : c * r1 + d ≠ 0) (hd2 : c * r2 + d ≠ 0)
    (hd3 : c * r3 + d ≠ 0) (hd4 : c * r4 + d ≠ 0) :
    let m : F → F := fun r => (a * r + b) / (c * r + d)
    let s1 := r1 + r2; let p1 := r1 * r2
    let s2 := r3 + r4; let p2 := r3 * r4
    let s1' := m r1 + m r2; let p1' := m r1 * m r2
    let s2' := m r3 + m r4; let p2' := m r3 * m r4
    jNumSP s1' p1' s2' p2' * jDenSP s1 p1 s2 p2 =
    jNumSP s1 p1 s2 p2 * jDenSP s1' p1' s2' p2' ∧
    (jDenSP s1' p1' s2' p2' ≠ 0 ↔ jDenSP s1 p1 s2 p2 ≠ 0) := by
  intro m s1 p1 s2 p2 s1' p1' s2' p2'
  let P : F := (c * r1 + d) * (c * r2 + d) * (c * r3 + d) * (c * r4 + d)
  let δ : F := a * d - b * c
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4
  have h12 : (c * r1 + d) * (c * r2 + d) ≠ 0 := mul_ne_zero hd1 hd2
  have h34 : (c * r3 + d) * (c * r4 + d) ≠ 0 := mul_ne_zero hd3 hd4
  have hS : (δ ^ 4 / P ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 4 hdet) (pow_ne_zero 2 hP)
  have hs1_eq : s1' = ((a * r1 + b) * (c * r2 + d) + (c * r1 + d) * (a * r2 + b)) /
      ((c * r1 + d) * (c * r2 + d)) := div_add_div _ _ hd1 hd2
  have hp1_eq : p1' = ((a * r1 + b) * (a * r2 + b)) / ((c * r1 + d) * (c * r2 + d)) :=
    div_mul_div_comm _ _ _ _
  have hs2_eq : s2' = ((a * r3 + b) * (c * r4 + d) + (c * r3 + d) * (a * r4 + b)) /
      ((c * r3 + d) * (c * r4 + d)) := div_add_div _ _ hd3 hd4
  have hp2_eq : p2' = ((a * r3 + b) * (a * r4 + b)) / ((c * r3 + d) * (c * r4 + d)) :=
    div_mul_div_comm _ _ _ _
  have hH' : s1' * s2' - 2 * (p1' + p2') = (δ ^ 2 / P) * (s1 * s2 - 2 * (p1 + p2)) := by
    rw [hs1_eq, hp1_eq, hs2_eq, hp2_eq]
    have hmul : (((a * r1 + b) * (c * r2 + d) + (c * r1 + d) * (a * r2 + b)) /
          ((c * r1 + d) * (c * r2 + d)) *
        (((a * r3 + b) * (c * r4 + d) + (c * r3 + d) * (a * r4 + b)) /
          ((c * r3 + d) * (c * r4 + d))) -
        2 * (((a * r1 + b) * (a * r2 + b)) / ((c * r1 + d) * (c * r2 + d)) +
          ((a * r3 + b) * (a * r4 + b)) / ((c * r3 + d) * (c * r4 + d)))) * P =
        δ ^ 2 * (s1 * s2 - 2 * (p1 + p2)) := by
      rw [div_mul_div_comm, div_add_div _ _ h12 h34]
      rw [show P = ((c * r1 + d) * (c * r2 + d)) * ((c * r3 + d) * (c * r4 + d)) by
        dsimp only [P]; ring]
      rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero h12 h34),
          mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h12 h34)]
      dsimp only [s1, p1, s2, p2, δ]; ring
    exact mul_right_cancel₀ hP (by rw [hmul, mul_right_comm, div_mul_cancel₀ _ hP])
  have hD1' : s1' ^ 2 - 4 * p1' =
      (δ ^ 2 / ((c * r1 + d) ^ 2 * (c * r2 + d) ^ 2)) * (s1 ^ 2 - 4 * p1) := by
    rw [hs1_eq, hp1_eq]
    have h12sq : (c * r1 + d) ^ 2 * (c * r2 + d) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)
    let N1 := (a * r1 + b) * (c * r2 + d) + (c * r1 + d) * (a * r2 + b)
    let Q1 := (a * r1 + b) * (a * r2 + b)
    let D1 := (c * r1 + d) * (c * r2 + d)
    have hmul : ((N1 / D1) ^ 2 - 4 * (Q1 / D1)) * D1 ^ 2 = δ ^ 2 * (s1 ^ 2 - 4 * p1) := by
      have hsq_c : (N1 / D1) ^ 2 * D1 ^ 2 = N1 ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h12)]
      have hln_c : 4 * (Q1 / D1) * D1 ^ 2 = 4 * Q1 * D1 := by
        calc 4 * (Q1 / D1) * D1 ^ 2 = 4 * (Q1 / D1 * D1) * D1 := by ring
          _ = 4 * Q1 * D1 := by rw [div_mul_cancel₀ _ h12]
      rw [sub_mul, hsq_c, hln_c]
      dsimp only [N1, Q1, D1, s1, p1, δ]; ring
    have hDsq : (c * r1 + d) ^ 2 * (c * r2 + d) ^ 2 = D1 ^ 2 := by dsimp only [D1]; ring
    exact mul_right_cancel₀ h12sq (by rw [hDsq, hmul, ← hDsq, mul_right_comm, div_mul_cancel₀ _
      h12sq])
  have hD2' : s2' ^ 2 - 4 * p2' =
      (δ ^ 2 / ((c * r3 + d) ^ 2 * (c * r4 + d) ^ 2)) * (s2 ^ 2 - 4 * p2) := by
    rw [hs2_eq, hp2_eq]
    have h34sq : (c * r3 + d) ^ 2 * (c * r4 + d) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hd3) (pow_ne_zero 2 hd4)
    let N2 := (a * r3 + b) * (c * r4 + d) + (c * r3 + d) * (a * r4 + b)
    let Q2 := (a * r3 + b) * (a * r4 + b)
    let D2 := (c * r3 + d) * (c * r4 + d)
    have hmul : ((N2 / D2) ^ 2 - 4 * (Q2 / D2)) * D2 ^ 2 = δ ^ 2 * (s2 ^ 2 - 4 * p2) := by
      have hsq_c : (N2 / D2) ^ 2 * D2 ^ 2 = N2 ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h34)]
      have hln_c : 4 * (Q2 / D2) * D2 ^ 2 = 4 * Q2 * D2 := by
        calc 4 * (Q2 / D2) * D2 ^ 2 = 4 * (Q2 / D2 * D2) * D2 := by ring
          _ = 4 * Q2 * D2 := by rw [div_mul_cancel₀ _ h34]
      rw [sub_mul, hsq_c, hln_c]
      dsimp only [N2, Q2, D2, s2, p2, δ]; ring
    have hDsq : (c * r3 + d) ^ 2 * (c * r4 + d) ^ 2 = D2 ^ 2 := by dsimp only [D2]; ring
    exact mul_right_cancel₀ h34sq (by rw [hDsq, hmul, ← hDsq, mul_right_comm, div_mul_cancel₀ _
      h34sq])
  have hDD' : (s1' ^ 2 - 4 * p1') * (s2' ^ 2 - 4 * p2') =
      (δ ^ 4 / P ^ 2) * ((s1 ^ 2 - 4 * p1) * (s2 ^ 2 - 4 * p2)) := by
    rw [hD1', hD2']
    have hPsq : ((c * r1 + d) ^ 2 * (c * r2 + d) ^ 2) *
        ((c * r3 + d) ^ 2 * (c * r4 + d) ^ 2) = P ^ 2 := by dsimp only [P]; ring
    rw [show (δ ^ 2 / ((c * r1 + d) ^ 2 * (c * r2 + d) ^ 2)) * (s1 ^ 2 - 4 * p1) *
        ((δ ^ 2 / ((c * r3 + d) ^ 2 * (c * r4 + d) ^ 2)) * (s2 ^ 2 - 4 * p2)) =
        ((δ ^ 2 / ((c * r1 + d) ^ 2 * (c * r2 + d) ^ 2)) *
        (δ ^ 2 / ((c * r3 + d) ^ 2 * (c * r4 + d) ^ 2))) *
        ((s1 ^ 2 - 4 * p1) * (s2 ^ 2 - 4 * p2)) by ring,
        div_mul_div_comm, hPsq, ← pow_add]
  have hH2' : (s1' * s2' - 2 * (p1' + p2')) ^ 2 =
      (δ ^ 4 / P ^ 2) * (s1 * s2 - 2 * (p1 + p2)) ^ 2 := by
    rw [hH', mul_pow, div_pow, ← pow_mul]
  have hnum_alg : ∀ S H DD : F, (S * H ^ 2 + 3 * (S * DD)) ^ 3 = S ^ 3 * (H ^ 2 + 3 * DD) ^ 3 :=
    fun _ _ _ => by ring
  have hden_alg : ∀ S H DD : F,
      4 * (S * DD) * (S * H ^ 2 - S * DD) ^ 2 = S ^ 3 * (4 * DD * (H ^ 2 - DD) ^ 2) :=
    fun _ _ _ => by ring
  have hnum' : jNumSP s1' p1' s2' p2' = (δ ^ 4 / P ^ 2) ^ 3 * jNumSP s1 p1 s2 p2 := by
    unfold jNumSP; dsimp only; rw [hH2', hDD']; exact hnum_alg _ _ _
  have hden' : jDenSP s1' p1' s2' p2' = (δ ^ 4 / P ^ 2) ^ 3 * jDenSP s1 p1 s2 p2 := by
    unfold jDenSP; dsimp only; rw [hH2', hDD']; exact hden_alg _ _ _
  exact ⟨by rw [hnum', hden']; ring, by rw [hden']; exact mul_ne_zero_iff.trans (and_iff_right
    (pow_ne_zero 3 hS))⟩

private lemma fam2_w4_j0123 {w : F} (hw : w ^ 16 = -1) :
    4 * jNumSP (w ^ 14 + w ^ 30) (w ^ 14 * w ^ 30) (w ^ 24 + w ^ 28) (w ^ 24 * w ^ 28) =
    (157 - 79 * (z w ^ 2 - z w ^ 6)) *
      jDenSP (w ^ 14 + w ^ 30) (w ^ 14 * w ^ 30) (w ^ 24 + w ^ 28) (w ^ 24 * w ^ 28) := by
  have h16 : w ^ 16 = -1 := (by simpa using w_pow_step hw 0 : w ^ 16 = -1)
  have h20 : w ^ 20 = -w ^ 4 := (by simpa using w_pow_step hw 4 : w ^ 20 = -w ^ 4)
  have h24 : w ^ 24 = -w ^ 8 := (by simpa using w_pow_step hw 8 : w ^ 24 = -w ^ 8)
  have h28 : w ^ 28 = -w ^ 12 := (by simpa using w_pow_step hw 12 : w ^ 28 = -w ^ 12)
  have h32 : w ^ 32 = 1 := (by simpa using w_pow_step32 hw 0 : w ^ 32 = 1)
  have h36 : w ^ 36 = w ^ 4 := (by simpa using w_pow_step32 hw 4 : w ^ 36 = w ^ 4)
  have h40 : w ^ 40 = w ^ 8 := (by simpa using w_pow_step32 hw 8 : w ^ 40 = w ^ 8)
  have h44 : w ^ 44 = w ^ 12 := (by simpa using w_pow_step32 hw 12 : w ^ 44 = w ^ 12)
  have h48 : w ^ 48 = -1 := (by simpa using w_pow_step48 hw 0 : w ^ 48 = -1)
  have h52 : w ^ 52 = -w ^ 4 := (by simpa using w_pow_step48 hw 4 : w ^ 52 = -w ^ 4)
  have h56 : w ^ 56 = -w ^ 8 := (by simpa using w_pow_step48 hw 8 : w ^ 56 = -w ^ 8)
  have h60 : w ^ 60 = -w ^ 12 := (by simpa using w_pow_step48 hw 12 : w ^ 60 = -w ^ 12)
  have h64 : w ^ 64 = 1 := (by simpa using w_pow_step64 hw 0 : w ^ 64 = 1)
  have h68 : w ^ 68 = w ^ 4 := (by simpa using w_pow_step64 hw 4 : w ^ 68 = w ^ 4)
  have h72 : w ^ 72 = w ^ 8 := (by simpa using w_pow_step64 hw 8 : w ^ 72 = w ^ 8)
  have h76 : w ^ 76 = w ^ 12 := (by simpa using w_pow_step64 hw 12 : w ^ 76 = w ^ 12)
  have h80 : w ^ 80 = -1 := (by simpa using w_pow_step80 hw 0 : w ^ 80 = -1)
  have h84 : w ^ 84 = -w ^ 4 := (by simpa using w_pow_step80 hw 4 : w ^ 84 = -w ^ 4)
  have h88 : w ^ 88 = -w ^ 8 := (by simpa using w_pow_step80 hw 8 : w ^ 88 = -w ^ 8)
  have h92 : w ^ 92 = -w ^ 12 := (by simpa using w_pow_step80 hw 12 : w ^ 92 = -w ^ 12)
  have h96 : w ^ 96 = 1 := (by simpa using w_pow_step96 hw 0 : w ^ 96 = 1)
  have h100 : w ^ 100 = w ^ 4 := (by simpa using w_pow_step96 hw 4 : w ^ 100 = w ^ 4)
  have h104 : w ^ 104 = w ^ 8 := (by simpa using w_pow_step96 hw 8 : w ^ 104 = w ^ 8)
  have h108 : w ^ 108 = w ^ 12 := (by simpa using w_pow_step96 hw 12 : w ^ 108 = w ^ 12)
  have h112 : w ^ 112 = -1 := (by simpa using w_pow_step112 hw 0 : w ^ 112 = -1)
  have h116 : w ^ 116 = -w ^ 4 := (by simpa using w_pow_step112 hw 4 : w ^ 116 = -w ^ 4)
  have h120 : w ^ 120 = -w ^ 8 := (by simpa using w_pow_step112 hw 8 : w ^ 120 = -w ^ 8)
  have h30 : w ^ 30 = -w ^ 14 := by simpa using w_pow_step hw 14
  unfold jNumSP jDenSP; dsimp only [z]
  have hs1 : w ^ 14 + w ^ 30 = 0 := by rw [h30]; ring
  have hp1 : w ^ 14 * w ^ 30 = w ^ 12 := by rw [← pow_add, show 14 + 30 = 44 by rfl, h44]
  have hs2 : w ^ 24 + w ^ 28 = -w ^ 8 - w ^ 12 := by rw [h24, h28]; ring
  have hp2 : w ^ 24 * w ^ 28 = -w ^ 4 := by rw [← pow_add, show 24 + 28 = 52 by rfl, h52]
  rw [hs1, hp1, hs2, hp2]; ring_nf
  simp only [h24, h32, h36, h40, h44, h48, h52, h56, h60,
    h64, h68, h72, h76, h80, h84, h88, h92, h96, h100, h104, h108, h112, h116, h120]; ring

private lemma class2_j_values {w : F} (hw : w ^ 16 = -1) :
    (4 * jNumSP (w ^ 2 + w ^ 18) (w ^ 2 * w ^ 18) (w ^ 8 + w ^ 28) (w ^ 8 * w ^ 28) =
      27 * jDenSP (w ^ 2 + w ^ 18) (w ^ 2 * w ^ 18) (w ^ 8 + w ^ 28) (w ^ 8 * w ^ 28)) ∧
    (4 * jNumSP (w ^ 4 + w ^ 16) (w ^ 4 * w ^ 16) (w ^ 6 + w ^ 22) (w ^ 6 * w ^ 22) =
      (157 + 79 * (z w ^ 2 - z w ^ 6)) *
      jDenSP (w ^ 4 + w ^ 16) (w ^ 4 * w ^ 16) (w ^ 6 + w ^ 22) (w ^ 6 * w ^ 22)) ∧
    (4 * jNumSP (w ^ 0 + w ^ 20) (w ^ 0 * w ^ 20) (w ^ 14 + w ^ 30) (w ^ 14 * w ^ 30) =
      (157 + 79 * (z w ^ 2 - z w ^ 6)) *
      jDenSP (w ^ 0 + w ^ 20) (w ^ 0 * w ^ 20) (w ^ 14 + w ^ 30) (w ^ 14 * w ^ 30)) := by
  have h16 : w ^ 16 = -1 := hw
  have h18 : w ^ 18 = -w ^ 2 := by simpa using w_pow_step hw 2
  have h20 : w ^ 20 = -w ^ 4 := by simpa using w_pow_step hw 4
  have h22 : w ^ 22 = -w ^ 6 := by simpa using w_pow_step hw 6
  have h24 : w ^ 24 = -w ^ 8 := by simpa using w_pow_step hw 8
  have h28 : w ^ 28 = -w ^ 12 := by simpa using w_pow_step hw 12
  have h30 : w ^ 30 = -w ^ 14 := by simpa using w_pow_step hw 14
  have h32 : w ^ 32 = 1 := by simpa using w_pow_step32 hw 0
  have h36 : w ^ 36 = w ^ 4 := by simpa using w_pow_step32 hw 4
  have h40 : w ^ 40 = w ^ 8 := by simpa using w_pow_step32 hw 8
  have h44 : w ^ 44 = w ^ 12 := by simpa using w_pow_step32 hw 12
  have h48 : w ^ 48 = -1 := by simpa using w_pow_step48 hw 0
  have h52 : w ^ 52 = -w ^ 4 := by simpa using w_pow_step48 hw 4
  have h56 : w ^ 56 = -w ^ 8 := by simpa using w_pow_step48 hw 8
  have h60 : w ^ 60 = -w ^ 12 := by simpa using w_pow_step48 hw 12
  have h64 : w ^ 64 = 1 := by simpa using w_pow_step64 hw 0
  have h68 : w ^ 68 = w ^ 4 := by simpa using w_pow_step64 hw 4
  have h72 : w ^ 72 = w ^ 8 := by simpa using w_pow_step64 hw 8
  have h76 : w ^ 76 = w ^ 12 := by simpa using w_pow_step64 hw 12
  have h80 : w ^ 80 = -1 := by simpa using w_pow_step80 hw 0
  refine ⟨?_, ?_, ?_⟩
  · unfold jNumSP jDenSP; dsimp only
    have hs1 : w ^ 2 + w ^ 18 = 0 := by rw [h18]; ring
    have hp1 : w ^ 2 * w ^ 18 = -w ^ 4 := by rw [← pow_add, show 2 + 18 = 20 by rfl, h20]
    have hs2 : w ^ 8 + w ^ 28 = w ^ 8 - w ^ 12 := by rw [h28]; ring
    have hp2 : w ^ 8 * w ^ 28 = w ^ 4 := by rw [← pow_add, show 8 + 28 = 36 by rfl, h36]
    rw [hs1, hp1, hs2, hp2]; ring
  · unfold jNumSP jDenSP; dsimp only [z]
    have hs1 : w ^ 4 + w ^ 16 = w ^ 4 - 1 := by rw [h16]; ring
    have hp1 : w ^ 4 * w ^ 16 = -w ^ 4 := by rw [← pow_add, show 4 + 16 = 20 by rfl, h20]
    have hs2 : w ^ 6 + w ^ 22 = 0 := by rw [h22]; ring
    have hp2 : w ^ 6 * w ^ 22 = -w ^ 12 := by rw [← pow_add, show 6 + 22 = 28 by rfl, h28]
    rw [hs1, hp1, hs2, hp2]; ring_nf
    simp only [h24, h28, h32, h36, h40, h44, h48, h52, h56, h60, h64, h68, h72, h80]; ring
  · unfold jNumSP jDenSP; dsimp only [z]
    have hs1 : w ^ 0 + w ^ 20 = 1 - w ^ 4 := by rw [h20]; ring
    have hp1 : w ^ 0 * w ^ 20 = -w ^ 4 := by rw [← pow_add, show 0 + 20 = 20 by rfl, h20]
    have hs2 : w ^ 14 + w ^ 30 = 0 := by rw [h30]; ring
    have hp2 : w ^ 14 * w ^ 30 = w ^ 12 := by rw [← pow_add, show 14 + 30 = 44 by rfl, h44]
    rw [hs1, hp1, hs2, hp2]; ring_nf
    simp only [h24, h28, h32, h36, h40, h44, h48, h52, h56, h60, h64, h68, h72, h76, h80]; ring

open scoped Classical in
/-- **`Fam2(w ^ 8, w ^ 4)` and `Class 2` are strictly NOT `PGL_2(F) × S_4` equivalent**
whenever `char F ≠ 2, 47, 79` and `w ^ 16 = -1`. -/
theorem fam2_w4_not_pgl2_equiv_class2 {w : F} (hw : w ^ 16 = -1)
    (h2 : (2 : F) ≠ 0) (h47 : (47 : F) ≠ 0) (h79 : (79 : F) ≠ 0)
    (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    let m : F → F := fun r => (a * r + b) / (c * r + d)
    let r1 := w ^ 14; let r2 := w ^ 30; let r3 := w ^ 24; let r4 := w ^ 28
    ¬ (c * r1 + d ≠ 0 ∧ c * r2 + d ≠ 0 ∧ c * r3 + d ≠ 0 ∧ c * r4 + d ≠ 0 ∧
       ((({m r1, m r2} : Finset F) = {w ^ 2, w ^ 18} ∧
         ({m r3, m r4} : Finset F) = {w ^ 8, w ^ 28}) ∨
        (({m r1, m r2} : Finset F) = {w ^ 8, w ^ 28} ∧
         ({m r3, m r4} : Finset F) = {w ^ 2, w ^ 18}) ∨
        (({m r1, m r2} : Finset F) = {w ^ 4, w ^ 16} ∧
         ({m r3, m r4} : Finset F) = {w ^ 6, w ^ 22}) ∨
        (({m r1, m r2} : Finset F) = {w ^ 6, w ^ 22} ∧
         ({m r3, m r4} : Finset F) = {w ^ 4, w ^ 16}) ∨
        (({m r1, m r2} : Finset F) = {w ^ 0, w ^ 20} ∧
         ({m r3, m r4} : Finset F) = {w ^ 14, w ^ 30}) ∨
        (({m r1, m r2} : Finset F) = {w ^ 14, w ^ 30} ∧
         ({m r3, m r4} : Finset F) = {w ^ 0, w ^ 20}))) := by
  intro m r1 r2 r3 r4
  rintro ⟨hd1, hd2, hd3, hd4, hmatch⟩
  obtain ⟨hz8, _, _, _, hz12, _, _, _⟩ := z_pows hw
  have hsq2 : (z w ^ 2 - z w ^ 6) ^ 2 = (2 : F) := by ring_nf; simp only [hz8, hz12]; ring
  have hrt_ne : z w ^ 2 - z w ^ 6 ≠ 0 := by
    intro h0; rw [h0] at hsq2; norm_num at hsq2; exact h2 hsq2.symm
  have h4ne : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hsp_eq : ∀ u v x y : F, ({u, v} : Finset F) = {x, y} → x ≠ y →
      u + v = x + y ∧ u * v = x * y := by
    intro u v x y hset hxy
    have hu : u = x ∨ u = y := by
      simpa using (hset ▸ Finset.mem_insert_self u {v} : u ∈ ({x, y} : Finset F))
    have hv : v = x ∨ v = y := by
      simpa using (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) :
        v ∈ ({x, y} : Finset F))
    have hne : u ≠ v := by
      intro heq
      have hx : x ∈ ({u, v} : Finset F) := hset.symm ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({u, v} : Finset F) :=
        hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      rw [heq] at hx hy; simp at hx hy; exact hxy (hx.trans hy.symm)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hu.trans hv.symm) hne
    · rw [hu, hv]; exact ⟨rfl, rfl⟩
    · rw [hu, hv]; exact ⟨add_comm _ _, mul_comm _ _⟩
    · exact absurd (hu.trans hv.symm) hne
  have hinj := pow_zmod32_injective hw h2
  have hpw_ne : ∀ (a' b' : ℕ), a' < 32 → b' < 32 → a' ≠ b' → w ^ a' ≠ w ^ b' := by
    intro a' b' ha hb hne heq
    have h1 : (a' : ZMod 32).val = a' := ZMod.val_natCast_of_lt ha
    have h2' : (b' : ZMod 32).val = b' := ZMod.val_natCast_of_lt hb
    have hz : (a' : ZMod 32) = (b' : ZMod 32) := hinj (by dsimp only; rwa [h1, h2'])
    exact hne (by simpa only [h1, h2'] using congrArg ZMod.val hz)
  have hswap_j : ∀ s1 p1 s2 p2 : F,
      jNumSP s2 p2 s1 p1 = jNumSP s1 p1 s2 p2 ∧ jDenSP s2 p2 s1 p1 = jDenSP s1 p1 s2 p2 :=
    fun s1 p1 s2 p2 => ⟨by unfold jNumSP; dsimp only; ring, by unfold jDenSP; dsimp only; ring⟩
  have hden_ne : ∀ u1 u2 u3 u4 : F,
      u1 ≠ u2 → u3 ≠ u4 → u1 ≠ u3 → u1 ≠ u4 → u2 ≠ u3 → u2 ≠ u4 →
      jDenSP (u1 + u2) (u1 * u2) (u3 + u4) (u3 * u4) ≠ 0 := by
    intro u1 u2 u3 u4 h12 h34 h13 h14 h23 h24
    unfold jDenSP; dsimp only
    have hd1' : (u1 + u2) ^ 2 - 4 * (u1 * u2) = (u1 - u2) ^ 2 := by ring
    have hd2' : (u3 + u4) ^ 2 - 4 * (u3 * u4) = (u3 - u4) ^ 2 := by ring
    have hdiff : ((u1 + u2) * (u3 + u4) - 2 * (u1 * u2 + u3 * u4)) ^ 2 -
        ((u1 + u2) ^ 2 - 4 * (u1 * u2)) * ((u3 + u4) ^ 2 - 4 * (u3 * u4)) =
        4 * (u1 - u3) * (u2 - u4) * (u1 - u4) * (u2 - u3) := by ring
    rw [hdiff, hd1', hd2']
    exact mul_ne_zero (mul_ne_zero h4ne (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h12))
      (pow_ne_zero 2 (sub_ne_zero.mpr h34))))
      (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne
        (sub_ne_zero.mpr h13)) (sub_ne_zero.mpr h24)) (sub_ne_zero.mpr h14))
        (sub_ne_zero.mpr h23)))
  have hjsrc := fam2_w4_j0123 hw
  obtain ⟨hjp1, hjp2, hjp3⟩ := class2_j_values hw
  have hden_src : jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) ≠ 0 :=
    hden_ne _ _ _ _ (hpw_ne 14 30 (by omega) (by omega) (by omega))
      (hpw_ne 24 28 (by omega) (by omega) (by omega)) (hpw_ne 14 24 (by omega) (by omega) (by
        omega))
      (hpw_ne 14 28 (by omega) (by omega) (by omega)) (hpw_ne 30 24 (by omega) (by omega) (by
        omega))
      (hpw_ne 30 28 (by omega) (by omega) (by omega))
  have hpair1_den :
      jDenSP (w ^ 2 + w ^ 18) (w ^ 2 * w ^ 18) (w ^ 8 + w ^ 28) (w ^ 8 * w ^ 28) ≠ 0 :=
    hden_ne _ _ _ _ (hpw_ne 2 18 (by omega) (by omega) (by omega))
      (hpw_ne 8 28 (by omega) (by omega) (by omega)) (hpw_ne 2 8 (by omega) (by omega) (by omega))
      (hpw_ne 2 28 (by omega) (by omega) (by omega)) (hpw_ne 18 8 (by omega) (by omega) (by
        omega))
      (hpw_ne 18 28 (by omega) (by omega) (by omega))
  have hpair2_den :
      jDenSP (w ^ 4 + w ^ 16) (w ^ 4 * w ^ 16) (w ^ 6 + w ^ 22) (w ^ 6 * w ^ 22) ≠ 0 :=
    hden_ne _ _ _ _ (hpw_ne 4 16 (by omega) (by omega) (by omega))
      (hpw_ne 6 22 (by omega) (by omega) (by omega)) (hpw_ne 4 6 (by omega) (by omega) (by omega))
      (hpw_ne 4 22 (by omega) (by omega) (by omega)) (hpw_ne 16 6 (by omega) (by omega) (by
        omega))
      (hpw_ne 16 22 (by omega) (by omega) (by omega))
  have hpair3_den :
      jDenSP (w ^ 0 + w ^ 20) (w ^ 0 * w ^ 20) (w ^ 14 + w ^ 30) (w ^ 14 * w ^ 30) ≠ 0 :=
    hden_ne _ _ _ _ (hpw_ne 0 20 (by omega) (by omega) (by omega))
      (hpw_ne 14 30 (by omega) (by omega) (by omega)) (hpw_ne 0 14 (by omega) (by omega) (by
        omega))
      (hpw_ne 0 30 (by omega) (by omega) (by omega)) (hpw_ne 20 14 (by omega) (by omega) (by
        omega))
      (hpw_ne 20 30 (by omega) (by omega) (by omega))
  have hmob := (jSP_mobius_eq a b c d r1 r2 r3 r4 hdet hd1 hd2 hd3 hd4).1
  have hclash_27 : 157 - 79 * (z w ^ 2 - z w ^ 6) ≠ 27 := by
    intro h
    have hprod : (130 - 79 * (z w ^ 2 - z w ^ 6)) * (130 + 79 * (z w ^ 2 - z w ^ 6)) =
        (2 * 47 ^ 2 : F) := by linear_combination -(79 ^ 2 : F) * hsq2
    have h0 : (130 - 79 * (z w ^ 2 - z w ^ 6)) = 0 := by linear_combination h
    rw [h0, zero_mul] at hprod; exact (mul_ne_zero h2 (pow_ne_zero 2 h47)) hprod.symm
  have hclash_plus : 157 - 79 * (z w ^ 2 - z w ^ 6) ≠ 157 + 79 * (z w ^ 2 - z w ^ 6) := by
    intro h; have h0 : 2 * 79 * (z w ^ 2 - z w ^ 6) = 0 := by linear_combination -h
    exact (mul_ne_zero (mul_ne_zero h2 h79) hrt_ne) h0
  have hcontra : ∀ (s1 p1 s2 p2 val : F),
      jNumSP s1 p1 s2 p2 * jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) =
        jNumSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) * jDenSP s1 p1 s2 p2 →
      jDenSP s1 p1 s2 p2 ≠ 0 →
      4 * jNumSP s1 p1 s2 p2 = val * jDenSP s1 p1 s2 p2 →
      157 - 79 * (z w ^ 2 - z w ^ 6) ≠ val → False := by
    intro s1 p1 s2 p2 val hm' hd' hj' hneq; apply hneq
    exact mul_right_cancel₀ (mul_ne_zero hden_src hd') (calc
      (157 - 79 * (z w ^ 2 - z w ^ 6)) *
          (jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) * jDenSP s1 p1 s2 p2)
        = (4 * jNumSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4)) * jDenSP s1 p1 s2 p2 := by
            rw [hjsrc]; ring
      _ = 4 * (jNumSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) * jDenSP s1 p1 s2 p2) := by ring
      _ = 4 * (jNumSP s1 p1 s2 p2 * jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4)) := by rw [←
        hm']
      _ = (4 * jNumSP s1 p1 s2 p2) * jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) := by ring
      _ = val * (jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) * jDenSP s1 p1 s2 p2) := by
            rw [hj']; ring)
  have hmob' : ∀ s1' p1' s2' p2' : F,
      m r1 + m r2 = s1' → m r1 * m r2 = p1' → m r3 + m r4 = s2' → m r3 * m r4 = p2' →
      jNumSP s1' p1' s2' p2' * jDenSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) =
      jNumSP (r1 + r2) (r1 * r2) (r3 + r4) (r3 * r4) * jDenSP s1' p1' s2' p2' := by
    intro s1' p1' s2' p2' h1 h2' h3 h4; rw [← h1, ← h2', ← h3, ← h4]; exact hmob
  have hne2_18 := hpw_ne 2 18 (by omega) (by omega) (by omega)
  have hne8_28 := hpw_ne 8 28 (by omega) (by omega) (by omega)
  have hne4_16 := hpw_ne 4 16 (by omega) (by omega) (by omega)
  have hne6_22 := hpw_ne 6 22 (by omega) (by omega) (by omega)
  have hne0_20 := hpw_ne 0 20 (by omega) (by omega) (by omega)
  have hne14_30 := hpw_ne 14 30 (by omega) (by omega) (by omega)
  rcases hmatch with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨hs1, hp1⟩ := hsp_eq _ _ _ _ hA hne2_18; obtain ⟨hs2, hp2⟩ := hsp_eq _ _ _ _ hB hne8_28
    exact hcontra _ _ _ _ 27 (hmob' _ _ _ _ hs1 hp1 hs2 hp2) hpair1_den hjp1 hclash_27
  · obtain ⟨hs1, hp1⟩ := hsp_eq _ _ _ _ hA hne8_28; obtain ⟨hs2, hp2⟩ := hsp_eq _ _ _ _ hB hne2_18
    have hm' := hmob' _ _ _ _ hs1 hp1 hs2 hp2
    have hsw := hswap_j (w ^ 2 + w ^ 18) (w ^ 2 * w ^ 18) (w ^ 8 + w ^ 28) (w ^ 8 * w ^ 28)
    rw [hsw.1, hsw.2] at hm'
    exact hcontra _ _ _ _ 27 hm' hpair1_den hjp1 hclash_27
  · obtain ⟨hs1, hp1⟩ := hsp_eq _ _ _ _ hA hne4_16; obtain ⟨hs2, hp2⟩ := hsp_eq _ _ _ _ hB hne6_22
    exact hcontra _ _ _ _ (157 + 79 * (z w ^ 2 - z w ^ 6))
      (hmob' _ _ _ _ hs1 hp1 hs2 hp2) hpair2_den hjp2 hclash_plus
  · obtain ⟨hs1, hp1⟩ := hsp_eq _ _ _ _ hA hne6_22; obtain ⟨hs2, hp2⟩ := hsp_eq _ _ _ _ hB hne4_16
    have hm' := hmob' _ _ _ _ hs1 hp1 hs2 hp2
    have hsw := hswap_j (w ^ 4 + w ^ 16) (w ^ 4 * w ^ 16) (w ^ 6 + w ^ 22) (w ^ 6 * w ^ 22)
    rw [hsw.1, hsw.2] at hm'
    exact hcontra _ _ _ _ (157 + 79 * (z w ^ 2 - z w ^ 6)) hm' hpair2_den hjp2 hclash_plus
  · obtain ⟨hs1, hp1⟩ := hsp_eq _ _ _ _ hA hne0_20
    obtain ⟨hs2, hp2⟩ := hsp_eq _ _ _ _ hB hne14_30
    exact hcontra _ _ _ _ (157 + 79 * (z w ^ 2 - z w ^ 6))
      (hmob' _ _ _ _ hs1 hp1 hs2 hp2) hpair3_den hjp3 hclash_plus
  · obtain ⟨hs1, hp1⟩ := hsp_eq _ _ _ _ hA hne14_30
    obtain ⟨hs2, hp2⟩ := hsp_eq _ _ _ _ hB hne0_20
    have hm' := hmob' _ _ _ _ hs1 hp1 hs2 hp2
    have hsw := hswap_j (w ^ 0 + w ^ 20) (w ^ 0 * w ^ 20) (w ^ 14 + w ^ 30) (w ^ 14 * w ^ 30)
    rw [hsw.1, hsw.2] at hm'
    exact hcontra _ _ _ _ (157 + 79 * (z w ^ 2 - z w ^ 6)) hm' hpair3_den hjp3 hclash_plus

end Class2RawAndSeparation

#print axioms ProximityGap.Mu32SporadicAndRawMaps.class4_triDet_coeff_six_ne_zero
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class4_pair_eq_on_edges
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class4_universal_saturated_quartet
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class5_triDet_coeff_six_ne_zero
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class5_pair_eq_on_edges
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class5_universal_saturated_quartet
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class3_gl2_equiv_fam2
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class3_universal_saturated_quartet
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class2_gl2_equiv_fam2_sigma5
#print axioms ProximityGap.Mu32SporadicAndRawMaps.class2_universal_saturated_quartet
#print axioms ProximityGap.Mu32SporadicAndRawMaps.jSP_mobius_eq
#print axioms ProximityGap.Mu32SporadicAndRawMaps.fam2_w4_not_pgl2_equiv_class2

end ProximityGap.Mu32SporadicAndRawMaps
