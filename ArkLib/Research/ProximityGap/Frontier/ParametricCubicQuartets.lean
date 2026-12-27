import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Two Continuous 1-Parameter Families of Saturated Degree-3 Planar Quartets (`(2,2,2)`)

Discovered in the Track B1a `μ_128, D = 12, (8,8,8)` census. Over **every** field `F` with
`(2 : F) ≠ 0`, `i : F` satisfying `i ^ 2 = -1`, and **any** parameter `t : F` with
`t * (t ^ 4 - 1) ≠ 0`, there exist **two** explicit integral `ℤ[i, t][X]` degree-`≤ 3`
polynomial quartets `W₀, W₁, W₂, W₃ : F[X] × F[X]`, both with profile `(2,2,2)`:

1. **Family I (`E32` family):**
   - `S₀₁ = {-t, i·t}`, `S₀₂ = {X² - t = 0}`, `S₀₃ = {1, i}`,
     `S₁₂ = {X² + t = 0}`, `S₁₃ = {-1, -i}`, `S₂₃ = {X² - i = 0}`.
   - Specializing `t = w²` (`w¹⁶ = -1`) recovers `E32` (`Class 1`, `Mu32SaturatedQuartet.lean`).
   - All four triangle determinants have exact degree `6` (`coeff 6 ≠ 0`); whenever additionally
     `t ^ 4 + 1 ≠ 0` (so `t * (t ^ 8 - 1) ≠ 0`, e.g. `t = ζ_{2^{ν-1}}` for `ν ≥ 5`), over any `u`
     with `u² = t` and `ζ₈` with `ζ₈² = i` all six `2`-point edge sets are pairwise disjoint
     (`12` double sites, exact meeting excess `12 = 4·3`, 100% saturated).
     *(At `t² = ±i`, `S₀₁` meets `S₂₃`.)*

2. **Family II (`μ₁₆ (2,2,2) ∪ Class 3` family):**
   - `S₀₁ = {X² + i·t = 0}`, `S₀₂ = {1, t}`, `S₀₃ = {i, i·t}`,
     `S₁₂ = {X² - i·t = 0}`, `S₁₃ = {X² - t = 0}`, `S₂₃ = {-i, -i·t}`.
   - Specializing `t = ζ₈` (`u = ζ₁₆`) recovers the `μ₁₆` `(2,2,2)` orbit of
     `sixteen-rich-quartets.md`; specializing `t = ζ₁₆` (`u = ζ₃₂`) recovers `Class 3`
     (`[2,2,2,16,16,16]`); specializing `t = ζ_{2^{ν-1}}` yields a `μ_{2^ν}`-native
     saturated planar quartet of degree `3` for **every** `ν ≥ 4`.
   - All four triangle determinants have exact degree `6` (`coeff 6 ≠ 0`).

This refutes the classification wording in `p2-mca-eighth-window.md` §3 (*"the pullbacks of the
generic `D=1` quartet and of the `μ_16` cubic quartet"*): `μ₁₆ (2,2,2)` is a single fiber of
a continuous 1-parameter family over `ℚ(i, t)`, alongside a second independent 1-parameter
family containing `E32` (and two sporadic `μ₃₂` orbits `Classes 4–5`).
-/

namespace ProximityGap.ParametricCubicQuartets

open Polynomial

section Defs

variable {F : Type*} [CommRing F] (i t : F)

/-- Triangle determinant `Δ_{abc}` of a polynomial quartet `(f, g)`. -/
noncomputable def triDet (f g : Fin 4 → F[X]) (a b c : Fin 4) : F[X] :=
  (f b - f a) * (g c - g a) - (g b - g a) * (f c - f a)

/-- Family I first coordinate (integral in `ℤ[i, t][X]`, degree `≤ 3`). -/
noncomputable def fam1F : Fin 4 → F[X]
  | 0 => 0
  | 1 => (X + C t) * (X - C (i * t)) *
      (C (4 * i) * X + C (-2 + 2 * i - 2 * (1 + i) * t))
  | 2 => C ((1 - t ^ 2) * (i - 1)) * (X ^ 2 - C t)
  | 3 => C ((1 - t ^ 2) * (i - t)) * (X - 1) * (X - C i) * (X + C (1 + i))

/-- Family I second coordinate (integral in `ℤ[i, t][X]`, degree `≤ 3`). -/
noncomputable def fam1G : Fin 4 → F[X]
  | 0 => 0
  | 1 => (X + C t) * (X - C (i * t)) *
      (C (2 * (1 + i + (1 - i) * t)) * X + C (4 * i))
  | 2 => C (1 - t ^ 2) * (X ^ 2 - C t) * (C (2 * i) - C (1 + i) * X)
  | 3 => C ((1 - t ^ 2) * (i - t)) * (X - 1) * (X - C i)

/-- Family II first coordinate (integral in `ℤ[i, t][X]`, degree `≤ 3`). -/
noncomputable def fam2F : Fin 4 → F[X]
  | 0 => 0
  | 1 => C ((t + 1) * (t ^ 2 + 1)) * (X ^ 2 + C (i * t))
  | 2 => C (2 * (t + 1)) * (X - 1) * (X - C t) *
      (C (-(t + 1)) * X - C ((1 + i) * t))
  | 3 => C ((i - 1) * (t ^ 2 + 1)) * X * (X - C i) * (X - C (i * t))

/-- Family II second coordinate (integral in `ℤ[i, t][X]`, degree `≤ 3`). -/
noncomputable def fam2G : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (-(1 + i) * (t + 1) * (t ^ 2 + 1)) * X * (X ^ 2 + C (i * t))
  | 2 => C (2 * (t + 1)) * (X - 1) * (X - C t) *
      (C (2 * i * t) * X - C ((1 - i) * t * (t + 1)))
  | 3 => C (2 * t * (t ^ 2 + 1)) * (X - C i) * (X - C (i * t))

end Defs

section Proofs

variable {F : Type*} [Field F]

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

private lemma ired {i : F} (hi : i ^ 2 = -1) :
    i ^ 2 = -1 ∧ i ^ 3 = -i ∧ i ^ 4 = 1 := by
  refine ⟨hi, ?_, ?_⟩
  · calc i ^ 3 = i * i ^ 2 := by ring
      _ = i * (-1) := by rw [hi]
      _ = -i := by ring
  · calc i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hi]
      _ = 1 := by ring

private lemma coeff3_cubic (a b c d : F) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : F[X]).coeff 3 = a := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma fam1_natDegree_le (i t : F) (k : Fin 4) :
    (fam1F i t k).natDegree ≤ 3 ∧ (fam1G i t k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [fam1F, fam1G] <;> constructor <;> compute_degree!

lemma fam2_natDegree_le (i t : F) (k : Fin 4) :
    (fam2F i t k).natDegree ≤ 3 ∧ (fam2G i t k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [fam2F, fam2G] <;> constructor <;> compute_degree!

private lemma t_factors_ne_zero {i t : F} (hi : i ^ 2 = -1) (ht : t * (t ^ 4 - 1) ≠ 0) :
    t ≠ 0 ∧ (1 - t ^ 2) ≠ 0 ∧ (t + 1) ≠ 0 ∧ (t ^ 2 + 1) ≠ 0 ∧
    (i - t) ≠ 0 ∧ (i + t) ≠ 0 := by
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht4 : t ^ 4 - 1 ≠ 0 := fun h => ht (by simp [h])
  have h1 : 1 - t ^ 2 ≠ 0 := fun h => ht4 (by linear_combination -(1 + t ^ 2) * h)
  have h2 : t + 1 ≠ 0 := fun h => ht4 (by linear_combination (t - 1) * (t ^ 2 + 1) * h)
  have h3 : t ^ 2 + 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 - 1) * h)
  have h4 : i - t ≠ 0 := fun h => h3 (by linear_combination -(i + t) * h + hi)
  have h5 : i + t ≠ 0 := fun h => h3 (by linear_combination -(i - t) * h + hi)
  exact ⟨ht0, h1, h2, h3, h4, h5⟩

private lemma one_pm_i_ne_zero {i : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) :
    (1 + i) ≠ 0 ∧ (1 - i) ≠ 0 ∧ i ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact h2 (by linear_combination (1 - i) * h + hi)
  · intro h; exact h2 (by linear_combination (1 + i) * h + hi)
  · intro h; exact one_ne_zero (by linear_combination hi - i * h)

/-- **Family I Universal Theorem (`E32` continuous 1-parameter family):**
Over every field `F` with `char F ≠ 2`, `i² = -1`, and `t(t⁴ - 1) ≠ 0`:
1. All four triangle determinants have nonzero `X⁶` coefficient (no collinear triple);
2. All six pairwise edge identities vanish on the exact `(2,2,2)` quadratic locators
   `S₀₁ = {-t, it}`, `S₀₂ = {X² = t}`, `S₀₃ = {1, i}`,
   `S₁₂ = {X² = -t}`, `S₁₃ = {-1, -i}`, `S₂₃ = {X² = i}`. -/
theorem fam1_universal {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (ht : t * (t ^ 4 - 1) ≠ 0) :
    let f := fam1F i t
    let g := fam1G i t
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ x, (x = -t ∨ x = i * t) → (f 1).eval x = 0 ∧ (g 1).eval x = 0) ∧
    (∀ x, x ^ 2 = t → (f 2).eval x = 0 ∧ (g 2).eval x = 0) ∧
    (∀ x, (x = 1 ∨ x = i) → (f 3).eval x = 0 ∧ (g 3).eval x = 0) ∧
    (∀ x, x ^ 2 = -t → (f 1).eval x = (f 2).eval x ∧ (g 1).eval x = (g 2).eval x) ∧
    (∀ x, (x = -1 ∨ x = -i) → (f 1).eval x = (f 3).eval x ∧ (g 1).eval x = (g 3).eval x) ∧
    (∀ x, x ^ 2 = i → (f 2).eval x = (f 3).eval x ∧ (g 2).eval x = (g 3).eval x) := by
  intro f g
  obtain ⟨_, h1t2, _, ht2p1, himt, hipt⟩ := t_factors_ne_zero hi ht
  obtain ⟨h1pi, h1mi, _⟩ := one_pm_i_ne_zero hi h2
  obtain ⟨hi2, hi3, hi4⟩ := ired hi
  have hcoeff3 : ∀ (a b c d : F),
      ((X + C a) * (X - C b) * (C c * X + C d) : F[X]).coeff 3 = c := by
    intro a b c d
    have hp : (X + C a) * (X - C b) * (C c * X + C d) =
        C c * X ^ 3 + C (d + c * (a - b)) * X ^ 2 +
        C (d * (a - b) - c * a * b) * X + C (-d * a * b) := by
      simp only [map_add, map_sub, map_mul, map_neg]; ring
    rw [hp]; exact coeff3_cubic _ _ _ _
  have hf1 : (f 1).coeff 3 = 4 * i := hcoeff3 t (i * t) _ _
  have hf2 : (f 2).coeff 3 = 0 := by
    simp only [f, fam1F]
    exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hf3 : (f 3).coeff 3 = (1 - t ^ 2) * (i - t) := by
    have : f 3 = C ((1 - t ^ 2) * (i - t)) * X ^ 3 +
        C ((1 - t ^ 2) * (i - t) * (-1 - i + 1 + i)) * X ^ 2 +
        C ((1 - t ^ 2) * (i - t) * (i + (-1 - i) * (1 + i))) * X +
        C ((1 - t ^ 2) * (i - t) * (i * (1 + i))) := by
      simp only [f, fam1F, map_add, map_sub, map_mul, map_neg, map_one]; ring
    rw [this]; exact coeff3_cubic _ _ _ _
  have hg1 : (g 1).coeff 3 = 2 * (1 + i + (1 - i) * t) := hcoeff3 t (i * t) _ _
  have hg2 : (g 2).coeff 3 = -(1 - t ^ 2) * (1 + i) := by
    have : g 2 = C (-(1 - t ^ 2) * (1 + i)) * X ^ 3 +
        C ((1 - t ^ 2) * (2 * i)) * X ^ 2 +
        C ((1 - t ^ 2) * t * (1 + i)) * X +
        C (-(1 - t ^ 2) * t * (2 * i)) := by
      simp only [g, fam1G, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]; ring
    rw [this]; exact coeff3_cubic _ _ _ _
  have hg3 : (g 3).coeff 3 = 0 := by
    simp only [g, fam1G]
    exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hc012 : (triDet f g 0 1 2).coeff 6 = 4 * (1 - i) * (1 - t ^ 2) := by
    have hd : triDet f g 0 1 2 = f 1 * g 2 - g 1 * f 2 := by simp [triDet, f, g, fam1F, fam1G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fam1_natDegree_le i t 1).1 (fam1_natDegree_le i t 2).2,
        coeff_mul_three_three (fam1_natDegree_le i t 1).2 (fam1_natDegree_le i t 2).1,
        hf1, hf2, hg1, hg2]
    ring_nf; simp only [hi2]; ring
  have hc013 : (triDet f g 0 1 3).coeff 6 = 2 * (1 - i) * (1 - t ^ 2) * (t ^ 2 + 1) := by
    have hd : triDet f g 0 1 3 = f 1 * g 3 - g 1 * f 3 := by simp [triDet, f, g, fam1F, fam1G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fam1_natDegree_le i t 1).1 (fam1_natDegree_le i t 3).2,
        coeff_mul_three_three (fam1_natDegree_le i t 1).2 (fam1_natDegree_le i t 3).1,
        hf1, hf3, hg1, hg3]
    ring_nf; simp only [hi2]; ring
  have hc023 : (triDet f g 0 2 3).coeff 6 = (1 + i) * (1 - t ^ 2) ^ 2 * (i - t) := by
    have hd : triDet f g 0 2 3 = f 2 * g 3 - g 2 * f 3 := by simp [triDet, f, g, fam1F, fam1G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fam1_natDegree_le i t 2).1 (fam1_natDegree_le i t 3).2,
        coeff_mul_three_three (fam1_natDegree_le i t 2).2 (fam1_natDegree_le i t 3).1,
        hf2, hf3, hg2, hg3]; ring
  have hc123 : (triDet f g 1 2 3).coeff 6 = -(1 + i) * (1 - t ^ 2) ^ 2 * (i + t) := by
    have hfour : triDet f g 1 2 3 = triDet f g 0 2 3 - triDet f g 0 1 3 + triDet f g 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]
    ring_nf; simp only [hi2]; ring
  have h4ne : (4 : F) ≠ 0 := by
    have := pow_ne_zero 2 h2; norm_num at this; exact this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc012]; exact mul_ne_zero (mul_ne_zero h4ne h1mi) h1t2
  · rw [hc013]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h1mi) h1t2) ht2p1
  · rw [hc023]; exact mul_ne_zero (mul_ne_zero h1pi (pow_ne_zero 2 h1t2)) himt
  · rw [hc123]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1pi) (pow_ne_zero 2 h1t2)) hipt
  · rintro x (rfl | rfl) <;> (constructor <;> simp only [f, g, fam1F, fam1G, eval_mul, eval_add,
      eval_sub, eval_C, eval_X] <;> ring)
  · intro x hx; constructor <;>
      (simp only [f, g, fam1F, fam1G, eval_mul, eval_sub, eval_pow, eval_C, eval_X, hx]; ring)
  · rintro x (rfl | rfl) <;> (constructor <;> simp only [f, g, fam1F, fam1G, eval_mul, eval_add,
      eval_sub, eval_C, eval_X, eval_one] <;> ring)
  · intro x hx
    have hx3 : x ^ 3 = -t * x := by calc x ^ 3 = x * x ^ 2 := by ring
      _ = x * (-t) := by rw [hx]
      _ = -t * x := by ring
    constructor <;>
      (simp only [f, g, fam1F, fam1G, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
       ring_nf; simp only [hx3, hx]; ring_nf; simp only [hi2]; ring)
  · rintro x (rfl | rfl) <;> (constructor <;> simp only [f, g, fam1F, fam1G, eval_mul, eval_add,
      eval_sub, eval_C, eval_X, eval_one] <;>
      ring_nf <;> simp only [hi2, hi3, hi4] <;> ring)
  · intro x hx
    have hx3 : x ^ 3 = i * x := by calc x ^ 3 = x * x ^ 2 := by ring
      _ = x * i := by rw [hx]
      _ = i * x := by ring
    constructor
    · simp only [f, fam1F, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
      ring_nf; simp only [hx3, hx]; ring_nf; simp only [hi2, hi3]; ring
    · simp only [g, fam1G, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one]
      ring_nf; simp only [hx3, hx]; ring

/-- **Family II Universal Theorem (`μ₁₆ (2,2,2) ∪ Class 3` continuous 1-parameter family):**
Over every field `F` with `char F ≠ 2`, `i² = -1`, and `t(t⁴ - 1) ≠ 0`:
1. All four triangle determinants have nonzero `X⁶` coefficient (no collinear triple);
2. All six pairwise edge identities vanish on the exact `(2,2,2)` quadratic locators
   `S₀₁ = {X² = -i·t}`, `S₀₂ = {1, t}`, `S₀₃ = {i, i·t}`,
   `S₁₂ = {X² = i·t}`, `S₁₃ = {X² = t}`, `S₂₃ = {-i, -i·t}`. -/
theorem fam2_universal {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (ht : t * (t ^ 4 - 1) ≠ 0) :
    let f := fam2F i t
    let g := fam2G i t
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ x, x ^ 2 = -i * t → (f 1).eval x = 0 ∧ (g 1).eval x = 0) ∧
    (∀ x, (x = 1 ∨ x = t) → (f 2).eval x = 0 ∧ (g 2).eval x = 0) ∧
    (∀ x, (x = i ∨ x = i * t) → (f 3).eval x = 0 ∧ (g 3).eval x = 0) ∧
    (∀ x, x ^ 2 = i * t → (f 1).eval x = (f 2).eval x ∧ (g 1).eval x = (g 2).eval x) ∧
    (∀ x, x ^ 2 = t → (f 1).eval x = (f 3).eval x ∧ (g 1).eval x = (g 3).eval x) ∧
    (∀ x, (x = -i ∨ x = -i * t) → (f 2).eval x = (f 3).eval x ∧ (g 2).eval x = (g 3).eval x) := by
  intro f g
  obtain ⟨ht0, _, htp1, ht2p1, _, _⟩ := t_factors_ne_zero hi ht
  obtain ⟨h1pi, _, hi0⟩ := one_pm_i_ne_zero hi h2
  obtain ⟨hi2, hi3, hi4⟩ := ired hi
  have h4ne : (4 : F) ≠ 0 := by
    have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hcoeff3 : ∀ (a b c d e : F),
      (C a * (X - C b) * (X - C c) * (C d * X - C e) : F[X]).coeff 3 = a * d := by
    intro a b c d e
    have hp : C a * (X - C b) * (X - C c) * (C d * X - C e) =
        C (a * d) * X ^ 3 + C (a * (-e - d * (b + c))) * X ^ 2 +
        C (a * (e * (b + c) + d * b * c)) * X + C (-a * e * b * c) := by
      simp only [map_add, map_sub, map_mul, map_neg]; ring
    rw [hp]; exact coeff3_cubic _ _ _ _
  have hf1 : (f 1).coeff 3 = 0 := by
    simp only [f, fam2F]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hf2 : (f 2).coeff 3 = -2 * (t + 1) ^ 2 := by
    have h := hcoeff3 (2 * (t + 1)) 1 t (-(t + 1)) ((1 + i) * t)
    have h2 : f 2 = C (2 * (t + 1)) * (X - C 1) * (X - C t) *
        (C (-(t + 1)) * X - C ((1 + i) * t)) := by simp only [f, fam2F, map_one]
    rw [h2, h]; ring
  have hf3 : (f 3).coeff 3 = (i - 1) * (t ^ 2 + 1) := by
    have : f 3 = C ((i - 1) * (t ^ 2 + 1)) * X ^ 3 +
        C (-(i - 1) * (t ^ 2 + 1) * (i + i * t)) * X ^ 2 +
        C ((i - 1) * (t ^ 2 + 1) * (i * (i * t))) * X + C 0 := by
      simp only [f, fam2F, map_add, map_sub, map_mul, map_neg, map_zero]; ring
    rw [this]; exact coeff3_cubic _ _ _ _
  have hg1 : (g 1).coeff 3 = -(1 + i) * (t + 1) * (t ^ 2 + 1) := by
    have : g 1 = C (-(1 + i) * (t + 1) * (t ^ 2 + 1)) * X ^ 3 + C 0 * X ^ 2 +
        C (-(1 + i) * (t + 1) * (t ^ 2 + 1) * (i * t)) * X + C 0 := by
      simp only [g, fam2G, map_add, map_mul, map_neg, map_zero]; ring
    rw [this]; exact coeff3_cubic _ _ _ _
  have hg2 : (g 2).coeff 3 = 4 * i * t * (t + 1) := by
    have h := hcoeff3 (2 * (t + 1)) 1 t (2 * i * t) ((1 - i) * t * (t + 1))
    have h2 : g 2 = C (2 * (t + 1)) * (X - C 1) * (X - C t) *
        (C (2 * i * t) * X - C ((1 - i) * t * (t + 1))) := by simp only [g, fam2G, map_one]
    rw [h2, h]; ring
  have hg3 : (g 3).coeff 3 = 0 := by
    simp only [g, fam2G]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hc012 : (triDet f g 0 1 2).coeff 6 = -2 * (1 + i) * (t + 1) ^ 3 * (t ^ 2 + 1) := by
    have hd : triDet f g 0 1 2 = f 1 * g 2 - g 1 * f 2 := by simp [triDet, f, g, fam2F, fam2G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fam2_natDegree_le i t 1).1 (fam2_natDegree_le i t 2).2,
        coeff_mul_three_three (fam2_natDegree_le i t 1).2 (fam2_natDegree_le i t 2).1,
        hf1, hf2, hg1, hg2]; ring
  have hc013 : (triDet f g 0 1 3).coeff 6 = -2 * (t + 1) * (t ^ 2 + 1) ^ 2 := by
    have hd : triDet f g 0 1 3 = f 1 * g 3 - g 1 * f 3 := by simp [triDet, f, g, fam2F, fam2G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fam2_natDegree_le i t 1).1 (fam2_natDegree_le i t 3).2,
        coeff_mul_three_three (fam2_natDegree_le i t 1).2 (fam2_natDegree_le i t 3).1,
        hf1, hf3, hg1, hg3]
    ring_nf; simp only [hi2]; ring
  have hc023 : (triDet f g 0 2 3).coeff 6 = 4 * (1 + i) * t * (t + 1) * (t ^ 2 + 1) := by
    have hd : triDet f g 0 2 3 = f 2 * g 3 - g 2 * f 3 := by simp [triDet, f, g, fam2F, fam2G]
    rw [hd, coeff_sub,
        coeff_mul_three_three (fam2_natDegree_le i t 2).1 (fam2_natDegree_le i t 3).2,
        coeff_mul_three_three (fam2_natDegree_le i t 2).2 (fam2_natDegree_le i t 3).1,
        hf2, hf3, hg2, hg3]
    ring_nf; simp only [hi2]; ring
  have hc123 : (triDet f g 1 2 3).coeff 6 = -2 * i * (t + 1) * (t ^ 2 + 1) ^ 2 := by
    have hfour : triDet f g 1 2 3 = triDet f g 0 2 3 - triDet f g 0 1 3 + triDet f g 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc012]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) h1pi)
      (pow_ne_zero 3 htp1)) ht2p1
  · rw [hc013]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) htp1) (pow_ne_zero 2 ht2p1)
  · rw [hc023]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne h1pi) ht0) htp1) ht2p1
  · rw [hc123]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hi0) htp1)
      (pow_ne_zero 2 ht2p1)
  · intro x hx; constructor <;>
      (simp only [f, g, fam2F, fam2G, eval_mul, eval_add, eval_pow, eval_C, eval_X, hx]; ring)
  · rintro x (rfl | rfl) <;> (constructor <;> simp only [f, g, fam2F, fam2G, eval_mul, eval_sub,
      eval_C, eval_X, eval_one] <;> ring)
  · rintro x (rfl | rfl) <;> (constructor <;> simp only [f, g, fam2F, fam2G, eval_mul, eval_sub,
      eval_C, eval_X] <;> ring)
  · intro x hx
    have hx3 : x ^ 3 = i * t * x := by calc x ^ 3 = x * x ^ 2 := by ring
      _ = x * (i * t) := by rw [hx]
      _ = i * t * x := by ring
    constructor <;>
      (simp only [f, g, fam2F, fam2G, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X,
         eval_one]
       ring_nf; simp only [hx3, hx]; ring_nf; simp only [hi2]; ring)
  · intro x hx
    have hx3 : x ^ 3 = t * x := by calc x ^ 3 = x * x ^ 2 := by ring
      _ = x * t := by rw [hx]
      _ = t * x := by ring
    constructor <;>
      (simp only [f, g, fam2F, fam2G, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
       ring_nf; simp only [hx3, hx, hi2, hi3]; ring)
  · rintro x (rfl | rfl) <;> (constructor <;> simp only [f, g, fam2F, fam2G, eval_mul,
      eval_sub, eval_C, eval_X, eval_one] <;>
      ring_nf <;> simp only [hi2, hi3, hi4] <;> ring)

end Proofs

#print axioms ProximityGap.ParametricCubicQuartets.fam1_universal
#print axioms ProximityGap.ParametricCubicQuartets.fam2_universal

end ProximityGap.ParametricCubicQuartets
