import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import ArkLib.Research.ProximityGap.Frontier.ParametricCubicQuartets
import ArkLib.Research.ProximityGap.Frontier.Mu32SporadicAndRawMaps

/-!
# Unified Parametric Cubic Quartet Families (`U_{2,2,2}` and `U_{3,2,1}`)

Formalizes the two unified master families of saturated degree-`3` planar quartets over fields
`F` with `(2 : F) ≠ 0`:

1. **`U_{2,2,2}(i, A, B, C₀)` (`ℤ[i, A, B, C₀][X]`, 2 essential parameters `[A : B : C₀]`):**
   `u222_universal` plus exact `GL_2(F)` specializations to `Fam1(i, t)`
   (`u222_specializes_to_fam1`), `Class 4` (`u222_specializes_to_class4`, `σ_5` + anti-diagonal
   swap), and `Class 5` (`u222_specializes_to_class5`, `X ↦ -w^14 * X` + explicit `GL_2(F)`).
2. **`U_{3,2,1}(u, s)` (`ℤ[u, s][X]`, `s = v^2`, no `i = √-1` in coefficients):**
   `u321_universal` and `u321_u2_ne_zero` (unconditional non-vanishing of `u_2`).

The `(3,2,1)` specialization `u321_specializes_to_fam321B`, `Fam321_A/B/C`, partner-`j` minimal
polynomials, and pairwise `PGL_2(F) × V_4` non-equivalence theorems live in
`ArkLib.Research.ProximityGap.Frontier.Fam321CubicQuartets`.
-/

namespace ProximityGap.UnifiedCubicQuartets

open Polynomial ProximityGap.ParametricCubicQuartets ProximityGap.Mu32SporadicAndRawMaps

section Defs

variable {F : Type*} [CommRing F]

/-- Monic edge locators of `U_{2,2,2}(i, A, B, C)` (`(2,2,2)` profile). -/
noncomputable def u222Q (i A B C₀ : F) : Fin 4 → Fin 4 → F[X]
  | 0, 1 | 1, 0 => (X - C A) * (X - C (i * A))
  | 0, 2 | 2, 0 => X ^ 2 + C (i * A * B)
  | 0, 3 | 3, 0 => (X - C B) * (X - C (i * B))
  | 1, 2 | 2, 1 => X ^ 2 + C (i * A * C₀)
  | 1, 3 | 3, 1 => (X - C C₀) * (X - C (i * C₀))
  | 2, 3 | 3, 2 => X ^ 2 + C (i * B * C₀)
  | _, _ => 1

/-- `U_{2,2,2}(i, A, B, C₀)` first coordinate (`ℤ[i, A, B, C₀][X]`, deg `≤ 3`). -/
noncomputable def u222F (i A B C₀ : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (B - C₀) * u222Q i A B C₀ 0 1 *
      (C (A * B - A * C₀ + B * C₀ + C₀ ^ 2) * X + C ((1 + i) * (A - B) * C₀ ^ 2))
  | 2 => C (A ^ 2 + C₀ ^ 2) * u222Q i A B C₀ 0 2 * (C (B - C₀) * X + C ((1 + i) * B * C₀))
  | 3 => C ((A - C₀) * (A ^ 2 + C₀ ^ 2)) * u222Q i A B C₀ 0 3 * X

/-- `U_{2,2,2}(i, A, B, C₀)` second coordinate (`ℤ[i, A, B, C₀][X]`, deg `≤ 3`). -/
noncomputable def u222G (i A B C₀ : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (B - C₀) * u222Q i A B C₀ 0 1 *
      (C ((-1 + i) * (A - B)) * X + C (A * B + A * C₀ - B * C₀ + C₀ ^ 2))
  | 2 => C (A ^ 2 + C₀ ^ 2) * u222Q i A B C₀ 0 2 * (C (-1 + i) * X + C (B - C₀))
  | 3 => C ((A - C₀) * (A ^ 2 + C₀ ^ 2)) * u222Q i A B C₀ 0 3

/-- Non-degeneracy predicate for `U_{2,2,2}(i, A, B, C₀)`. -/
def U222Valid (A B C₀ : F) : Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ C₀ ≠ 0 ∧ A ≠ B ∧ A ≠ C₀ ∧ B ≠ C₀ ∧
  A ^ 2 + B ^ 2 ≠ 0 ∧ A ^ 2 + C₀ ^ 2 ≠ 0 ∧ B ^ 2 + C₀ ^ 2 ≠ 0 ∧
  A ^ 4 + B ^ 2 * C₀ ^ 2 ≠ 0 ∧ B ^ 4 + A ^ 2 * C₀ ^ 2 ≠ 0 ∧ C₀ ^ 4 + A ^ 2 * B ^ 2 ≠ 0

/-- Edge locators of `U_{3,2,1}(u, s)` (`s = v^2`, `ℤ[u, s][X]`, no `i`). -/
noncomputable def u321Q (u s : F) : Fin 4 → Fin 4 → F[X]
  | 0, 1 | 1, 0 => (X ^ 2 - C (u ^ 2)) * (X - C (u ^ 4 * s))
  | 0, 2 | 2, 0 => (X + C (u ^ 2)) * (X - C (u ^ 2 * s))
  | 0, 3 | 3, 0 => X - 1
  | 1, 2 | 2, 1 => C s * X - 1
  | 1, 3 | 3, 1 => X ^ 2 - C (u ^ 4 * s)
  | 2, 3 | 3, 2 => (X ^ 2 + C (u ^ 2)) * (X - C (u ^ 4 * s ^ 2))
  | _, _ => 1

/-- `U_{3,2,1}(u, s)` first coordinate (`ℤ[u, s][X]`, deg `≤ 3`, no `i`). -/
noncomputable def u321F (u s : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => C (-s * (s - 1) * (u ^ 2 * s + 1)) * u321Q u s 0 1
  | 2 => C (-(s - 1) * (u ^ 2 * s - 1) * (u ^ 2 * s + 1)) * (-X + C (u ^ 2 * s)) * (X + C (u ^ 2))
  | 3 => C ((s - 1) * (u ^ 2 * s - 1)) * (X - 1) *
      (-X ^ 2 + C (u ^ 2 * s * (u ^ 2 * s + 1)) * X + C (u ^ 4 * s))

/-- `U_{3,2,1}(u, s)` second coordinate (`ℤ[u, s][X]`, deg `≤ 3`, no `i`). -/
noncomputable def u321G (u s : F) : Fin 4 → F[X]
  | 0 => 0
  | 1 => 0
  | 2 => C (-(u ^ 2 * s - 1) * (u ^ 2 * s + 1)) * (-X + C (u ^ 2 * s)) *
      (X + C (u ^ 2)) * (C s * X - 1)
  | 3 => C (-(u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1)) * (X - 1) * (-X ^ 2 + C (u ^ 4 * s))

/-- Non-degeneracy predicate for `U_{3,2,1}(u, s)` (`s = v^2`). -/
def U321Valid (u s : F) : Prop :=
  u ≠ 0 ∧ s ≠ 0 ∧ u ^ 2 - 1 ≠ 0 ∧ u ^ 2 + 1 ≠ 0 ∧ s - 1 ≠ 0 ∧ s + 1 ≠ 0 ∧
  u ^ 2 * s - 1 ≠ 0 ∧ u ^ 2 * s + 1 ≠ 0 ∧ u ^ 2 * s ^ 2 - 1 ≠ 0 ∧ u ^ 2 * s ^ 2 + 1 ≠ 0 ∧
  u ^ 4 * s - 1 ≠ 0 ∧ u ^ 4 * s ^ 3 - 1 ≠ 0 ∧ u ^ 6 * s ^ 4 - 1 ≠ 0 ∧
  u ^ 6 * s ^ 2 - 1 ≠ 0 ∧ u ^ 6 * s ^ 2 + 1 ≠ 0

end Defs

section Helpers

variable {F : Type*} [Field F]

lemma one_pm_i_ne {i : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) :
    i ≠ 0 ∧ 1 + i ≠ 0 ∧ 1 - i ≠ 0 :=
  ⟨fun h => one_ne_zero (by linear_combination hi - i * h),
   fun h => h2 (by linear_combination (1 - i) * h + hi),
   fun h => h2 (by linear_combination (1 + i) * h + hi)⟩

lemma ci_pows {i : F} (hi : i ^ 2 = -1) :
    i ^ 3 = -i ∧ i ^ 4 = 1 ∧ (C i : F[X]) ^ 2 = -1 ∧ (C i : F[X]) ^ 3 = -C i ∧
    (C i : F[X]) ^ 4 = 1 := by
  have hi3 : i ^ 3 = -i := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hi]; ring
  have hi4 : i ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hi]; ring
  have hc2 : (C i : F[X]) ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (C : F →+* F[X]) hi
  exact ⟨hi3, hi4, hc2, by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hc2]; ring,
    by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hc2]; ring⟩

lemma ci_hi_pows {i : F} (hi : i ^ 2 = -1) :
    (C i : F[X]) ^ 5 = C i ∧ (C i : F[X]) ^ 6 = -1 ∧ (C i : F[X]) ^ 7 = -C i := by
  obtain ⟨_, _, hc2, hc3, hc4⟩ := ci_pows hi
  exact ⟨by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hc4]; ring,
    by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hc4, hc2]; ring,
    by rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, hc4, hc3]; ring⟩

lemma nz_of_eq {x y : F} (h : x = y) (hy : y ≠ 0) : x ≠ 0 := h ▸ hy

lemma edge_cases {a b : Fin 4} (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
  revert a b h; decide

lemma pair_lt_cases : ∀ (a b c d : Fin 4), a < b → c < d →
    4 * a.val + b.val < 4 * c.val + d.val →
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 3) ∨
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 3) ∨
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 3) ∨ (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) ∨
    (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 3) ∨ (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 3) ∨
    (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 3) ∨
    (a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 3) := by
  intro a b c d hab hcd hlt
  rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases edge_cases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first | (exfalso; revert hlt; decide) | simp

lemma disj_of_lt {q : Fin 4 → Fin 4 → F[X]}
    (h : ∀ a b c d : Fin 4, a < b → c < d → 4 * a.val + b.val < 4 * c.val + d.val →
      ∀ x, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0)) :
    ∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      ∀ x, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0) := by
  intro a b c d hab hcd hne x ⟨h1, h2⟩
  have hne' : 4 * a.val + b.val ≠ 4 * c.val + d.val := fun he =>
    hne ((by decide : ∀ x y z w : Fin 4,
      4 * x.val + y.val = 4 * z.val + w.val → (x, y) = (z, w)) a b c d he)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact h a b c d hab hcd hlt x ⟨h1, h2⟩
  · exact h c d a b hcd hab hgt x ⟨h2, h1⟩

lemma coeff_mul_33 {p q : F[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3) :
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

lemma coeff3_of_cubic (a b c d : F) :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : F[X]).coeff 3 = a := by
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

lemma lin_ncz (a b c d x : F) (hd : a * d - b * c ≠ 0)
    (h1 : a * x + b = 0) (h2 : c * x + d = 0) : False := by
  by_cases hx : x = 0
  · subst hx; simp only [mul_zero, zero_add] at h1 h2; exact hd (by rw [h1, h2]; ring)
  · exact hd ((mul_eq_zero.mp (by linear_combination d * h1 - b * h2 :
      x * (a * d - b * c) = 0)).resolve_left hx)

lemma quad_ncz (a2 a1 a0 b2 b1 b0 x : F)
    (h1 : a2 * x ^ 2 + a1 * x + a0 = 0) (h2 : b2 * x ^ 2 + b1 * x + b0 = 0)
    (hr : (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1) - (a2 * b0 - a0 * b2) ^ 2 ≠ 0) : False := by
  have hr1 : (a2 * b1 - a1 * b2) * x + (a2 * b0 - a0 * b2) = 0 := by
    linear_combination -b2 * h1 + a2 * h2
  have hr2 : x * ((a2 * b0 - a0 * b2) * x + (a1 * b0 - a0 * b1)) = 0 := by
    linear_combination b0 * h1 - a0 * h2
  by_cases hx : x = 0
  · subst hx; simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h1 h2
    exact hr (by simp only [h1, h2]; ring)
  · exact hr (by linear_combination (a2 * b1 - a1 * b2) *
      ((mul_eq_zero.mp hr2).resolve_left hx) - (a2 * b0 - a0 * b2) * hr1)

lemma iff_of_lin (f g : Fin 4 → F[X]) (q : F[X]) (a b : Fin 4) (s1 s0 t1 t0 : F)
    (hfp : ∀ x, (f b).eval x - (f a).eval x = q.eval x * (s1 * x + s0))
    (hgp : ∀ x, (g b).eval x - (g a).eval x = q.eval x * (t1 * x + t0))
    (hd : s1 * t0 - s0 * t1 ≠ 0) (x : F) :
    ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ q.eval x = 0 :=
  ⟨fun ⟨hf, hg⟩ => by
      by_contra hq0
      exact lin_ncz s1 s0 t1 t0 x hd
        ((mul_eq_zero.mp (by rw [← hfp x, hf, sub_self])).resolve_left hq0)
        ((mul_eq_zero.mp (by rw [← hgp x, hg, sub_self])).resolve_left hq0),
   fun hq0 => ⟨(sub_eq_zero.mp (by rw [hfp x, hq0, zero_mul])).symm,
     (sub_eq_zero.mp (by rw [hgp x, hq0, zero_mul])).symm⟩⟩

lemma iff_of_quad (f g : Fin 4 → F[X]) (q : F[X]) (a b : Fin 4)
    (a2 a1 a0 b2 b1 b0 : F)
    (hfp : ∀ x, (f b).eval x - (f a).eval x = q.eval x * (a2 * x ^ 2 + a1 * x + a0))
    (hgp : ∀ x, (g b).eval x - (g a).eval x = q.eval x * (b2 * x ^ 2 + b1 * x + b0))
    (hr : (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1) - (a2 * b0 - a0 * b2) ^ 2 ≠ 0) (x : F) :
    ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ q.eval x = 0 :=
  ⟨fun ⟨hf, hg⟩ => by
      by_contra hq0
      exact quad_ncz a2 a1 a0 b2 b1 b0 x
        ((mul_eq_zero.mp (by rw [← hfp x, hf, sub_self])).resolve_left hq0)
        ((mul_eq_zero.mp (by rw [← hgp x, hg, sub_self])).resolve_left hq0) hr,
   fun hq0 => ⟨(sub_eq_zero.mp (by rw [hfp x, hq0, zero_mul])).symm,
     (sub_eq_zero.mp (by rw [hgp x, hq0, zero_mul])).symm⟩⟩

lemma t4_ne {i t : F} (hi : i ^ 2 = -1) (ht : t * (t ^ 4 - 1) ≠ 0) :
    t ≠ 0 ∧ t - 1 ≠ 0 ∧ t + 1 ≠ 0 ∧ t - i ≠ 0 ∧ t + i ≠ 0 ∧ t ^ 2 - 1 ≠ 0 ∧ t ^ 2 + 1 ≠ 0 := by
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht4 : t ^ 4 - 1 ≠ 0 := fun h => ht (by simp [h])
  have h5 : t ^ 2 - 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 + 1) * h)
  have h6 : t ^ 2 + 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 - 1) * h)
  exact ⟨ht0, fun h => h5 (by linear_combination (t + 1) * h),
    fun h => h5 (by linear_combination (t - 1) * h),
    fun h => h6 (by linear_combination (t + i) * h + hi),
    fun h => h6 (by linear_combination (t - i) * h + hi), h5, h6⟩

lemma v8_ne {i v : F} (hi : i ^ 2 = -1) (hv : v * (v ^ 8 - 1) ≠ 0) :
    v ≠ 0 ∧ v ^ 2 ≠ 0 ∧ v ^ 2 - 1 ≠ 0 ∧ v ^ 2 + 1 ≠ 0 ∧ v ^ 2 - i ≠ 0 ∧ v ^ 2 + i ≠ 0 ∧
    v ^ 4 + 1 ≠ 0 ∧ v - 1 ≠ 0 ∧ v + 1 ≠ 0 ∧ v - i ≠ 0 ∧ v + i ≠ 0 := by
  have hv0 : v ≠ 0 := fun h => hv (by simp [h])
  have hv8 : v ^ 8 - 1 ≠ 0 := fun h => hv (by simp [h])
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
  have hv4m : v ^ 4 - 1 ≠ 0 := fun h => hv8 (by linear_combination (v ^ 4 + 1) * h)
  have hv4p : v ^ 4 + 1 ≠ 0 := fun h => hv8 (by linear_combination (v ^ 4 - 1) * h)
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := t4_ne hi (show v ^ 2 * ((v ^ 2) ^ 4 - 1) ≠ 0 by
    rw [show (v ^ 2) ^ 4 = v ^ 8 by ring]; exact mul_ne_zero hv2 hv8)
  exact ⟨hv0, hv2, h1, h2, h3, h4, hv4p,
    fun h => h1 (by linear_combination (v + 1) * h),
    fun h => h1 (by linear_combination (v - 1) * h),
    fun h => h2 (by linear_combination (v + i) * h + hi),
    fun h => h2 (by linear_combination (v - i) * h + hi)⟩

lemma cz_pows {w : F} (hw : w ^ 16 = -1) :
    (C (z w) : F[X]) ^ 8 = -1 ∧ (C (z w) : F[X]) ^ 9 = -(C (z w) : F[X]) ∧
    (C (z w) : F[X]) ^ 10 = -(C (z w) : F[X]) ^ 2 ∧
    (C (z w) : F[X]) ^ 11 = -(C (z w) : F[X]) ^ 3 ∧
    (C (z w) : F[X]) ^ 12 = -(C (z w) : F[X]) ^ 4 ∧
    (C (z w) : F[X]) ^ 13 = -(C (z w) : F[X]) ^ 5 ∧
    (C (z w) : F[X]) ^ 14 = -(C (z w) : F[X]) ^ 6 := by
  have h8 : (C (z w) : F[X]) ^ 8 = -1 := by
    have : z w ^ 8 = w ^ 16 := by simp only [z]; ring
    rw [← map_pow, this, hw, map_neg, map_one]
  have st : ∀ k : ℕ, (C (z w) : F[X]) ^ (8 + k) = -(C (z w) : F[X]) ^ k :=
    fun k => by rw [pow_add, h8, neg_one_mul]
  exact ⟨h8, by simpa using st 1, st 2, st 3, st 4, st 5, st 6⟩

lemma cz_ext {w : F} (hw : w ^ 16 = -1) :
    (C (z w) : F[X]) ^ 15 = -(C (z w) : F[X]) ^ 7 ∧ (C (z w) : F[X]) ^ 16 = 1 ∧
    (C (z w) : F[X]) ^ 17 = C (z w) ∧ (C (z w) : F[X]) ^ 18 = (C (z w) : F[X]) ^ 2 ∧
    (C (z w) : F[X]) ^ 19 = (C (z w) : F[X]) ^ 3 ∧ (C (z w) : F[X]) ^ 20 = (C (z w) : F[X]) ^ 4 ∧
    (C (z w) : F[X]) ^ 21 = (C (z w) : F[X]) ^ 5 ∧ (C (z w) : F[X]) ^ 22 = (C (z w) : F[X]) ^ 6 ∧
    (C (z w) : F[X]) ^ 23 = (C (z w) : F[X]) ^ 7 ∧ (C (z w) : F[X]) ^ 24 = -1 ∧
    (C (z w) : F[X]) ^ 25 = -C (z w) ∧ (C (z w) : F[X]) ^ 26 = -(C (z w) : F[X]) ^ 2 ∧
    (C (z w) : F[X]) ^ 27 = -(C (z w) : F[X]) ^ 3 ∧ (C (z w) : F[X]) ^ 28 = -(C (z w) : F[X]) ^ 4 ∧
    (C (z w) : F[X]) ^ 29 = -(C (z w) : F[X]) ^ 5 ∧ (C (z w) : F[X]) ^ 30 = -(C (z w) : F[X]) ^ 6 ∧
    (C (z w) : F[X]) ^ 31 = -(C (z w) : F[X]) ^ 7 := by
  have h8 : (C (z w) : F[X]) ^ 8 = -1 := (cz_pows hw).1
  have h16 : (C (z w) : F[X]) ^ 16 = 1 := by rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]; ring
  have s16 : ∀ k : ℕ, (C (z w) : F[X]) ^ (16 + k) = (C (z w) : F[X]) ^ k :=
    fun k => by rw [pow_add, h16, one_mul]
  have s24 : ∀ k : ℕ, (C (z w) : F[X]) ^ (24 + k) = -(C (z w) : F[X]) ^ k :=
    fun k => by rw [show 24 + k = 16 + (8 + k) by omega, s16, pow_add, h8, neg_one_mul]
  exact ⟨by rw [show (15 : ℕ) = 8 + 7 by rfl, pow_add, h8, neg_one_mul], h16,
    by simpa using s16 1, s16 2, s16 3, s16 4, s16 5, s16 6, s16 7,
    by simpa using s24 0, by simpa using s24 1, s24 2, s24 3, s24 4, s24 5, s24 6, s24 7⟩

lemma j_of_u (r1 r2 s2 p2 N D : F) (hD : D ≠ 0)
    (hu : ((r1 + r2) * s2 - 2 * (r1 * r2 + p2)) ^ 2 * D =
      N * ((r1 - r2) ^ 2 * (s2 ^ 2 - 4 * p2))) :
    jNumSP (r1 + r2) (r1 * r2) s2 p2 * (4 * D * (N - D) ^ 2) =
    (N + 3 * D) ^ 3 * jDenSP (r1 + r2) (r1 * r2) s2 p2 ∧
    (jDenSP (r1 + r2) (r1 * r2) s2 p2 ≠ 0 ↔
      (4 : F) ≠ 0 ∧ r1 ≠ r2 ∧ s2 ^ 2 - 4 * p2 ≠ 0 ∧ N ≠ D) := by
  generalize hH_def : (r1 + r2) * s2 - 2 * (r1 * r2 + p2) = H
  generalize hDD_def : ((r1 + r2) ^ 2 - 4 * (r1 * r2)) * (s2 ^ 2 - 4 * p2) = DD
  have hDD : DD = (r1 - r2) ^ 2 * (s2 ^ 2 - 4 * p2) := by rw [← hDD_def]; ring
  have hH2 : H ^ 2 * D = N * DD := by rw [← hH_def, hDD]; exact hu
  have hm : (H ^ 2 - DD) * D = (N - D) * DD := by linear_combination hH2
  refine ⟨?_, ?_⟩
  · unfold jNumSP jDenSP; dsimp only; rw [hH_def, hDD_def]
    have hl : (H ^ 2 + 3 * DD) * D = (N + 3 * D) * DD := by linear_combination hH2
    apply mul_right_cancel₀ (pow_ne_zero 4 hD)
    calc (H ^ 2 + 3 * DD) ^ 3 * (4 * D * (N - D) ^ 2) * D ^ 4
        = 4 * ((H ^ 2 + 3 * DD) * D) ^ 3 * (N - D) ^ 2 * D ^ 2 := by ring
      _ = 4 * ((N + 3 * D) * DD) ^ 3 * (N - D) ^ 2 * D ^ 2 := by rw [hl]
      _ = 4 * DD * (N + 3 * D) ^ 3 * ((N - D) * DD) ^ 2 * D ^ 2 := by ring
      _ = 4 * DD * (N + 3 * D) ^ 3 * ((H ^ 2 - DD) * D) ^ 2 * D ^ 2 := by rw [hm]
      _ = (N + 3 * D) ^ 3 * (4 * DD * (H ^ 2 - DD) ^ 2) * D ^ 4 := by ring
  · unfold jDenSP; dsimp only; rw [hH_def, hDD_def]
    refine ⟨fun hne => ?_, fun ⟨h4, h12, hdisc, hND⟩ => ?_⟩
    · have hDD0 : DD ≠ 0 := fun h => hne (by rw [h]; ring)
      rw [hDD] at hDD0
      refine ⟨fun h => hne (by rw [h]; ring),
        sub_ne_zero.mp (fun h => hDD0 (by rw [h]; ring)),
        fun h => hDD0 (by rw [h]; ring), fun h => hne ?_⟩
      have h0 : H ^ 2 - DD = 0 := mul_right_cancel₀ hD (by
        rw [hm, h, sub_self, zero_mul]; exact (zero_mul D).symm)
      rw [h0]; ring
    · have hDD0 : DD ≠ 0 := by
        rw [hDD]; exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr h12)) hdisc
      have hHD0 : H ^ 2 - DD ≠ 0 := fun h =>
        mul_ne_zero (sub_ne_zero.mpr hND) hDD0 (by rw [← hm, h, zero_mul])
      exact mul_ne_zero (mul_ne_zero h4 hDD0) (pow_ne_zero 2 hHD0)

lemma j_27_4_iff (N D : F) (h2 : (2 : F) ≠ 0) :
    4 * (N + 3 * D) ^ 3 = 27 * (4 * D * (N - D) ^ 2) ↔ N = 0 ∨ N = 9 * D := by
  have h4 : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hfac : 4 * (N + 3 * D) ^ 3 - 27 * (4 * D * (N - D) ^ 2) =
      4 * N * (N - 9 * D) ^ 2 := by ring
  exact ⟨fun heq => by
      rcases mul_eq_zero.mp
          (show 4 * N * (N - 9 * D) ^ 2 = 0 by rw [← hfac, heq, sub_self]) with h | h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left h4)
      · exact Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)),
    by rintro (rfl | rfl) <;> ring⟩

lemma j_27_4_of_eq {j N D : F} (h2 : (2 : F) ≠ 0) (hden : 4 * D * (N - D) ^ 2 ≠ 0)
    (hj : j = (N + 3 * D) ^ 3 / (4 * D * (N - D) ^ 2)) (h : 4 * j = 27) :
    N = 0 ∨ N = 9 * D := by
  refine (j_27_4_iff N D h2).mp ?_
  rw [hj] at h
  have := congrArg (· * (4 * D * (N - D) ^ 2)) h
  rw [mul_assoc, div_mul_cancel₀ _ hden] at this
  exact this

lemma j_of_u_div {j N D : F} (h4 : (4 : F) ≠ 0) (hD : D ≠ 0) (hND : N ≠ D)
    (hj : j = (N + 3 * D) ^ 3 / (4 * D * (N - D) ^ 2)) :
    j * (4 * (N / D - 1) ^ 2) = (N / D + 3) ^ 3 := by
  rw [hj]; field_simp [h4, hD, sub_ne_zero.mpr hND]

lemma sp_of_finset [DecidableEq F] (u v x y : F) (h : ({u, v} : Finset F) = {x, y})
    (hxy : x ≠ y) :
    u + v = x + y ∧ u * v = x * y := by
  have hu : u = x ∨ u = y := by
    simpa using (h ▸ Finset.mem_insert_self u {v} : u ∈ ({x, y} : Finset F))
  have hv : v = x ∨ v = y := by
    simpa using (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) :
      v ∈ ({x, y} : Finset F))
  have hne : u ≠ v := fun heq => by
    have hx : x ∈ ({u, v} : Finset F) := h.symm ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ ({u, v} : Finset F) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    rw [heq] at hx hy; simp at hx hy; exact hxy (hx.trans hy.symm)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨rfl, rfl⟩
  · exact ⟨add_comm _ _, mul_comm _ _⟩
  · exact absurd rfl hne

end Helpers

section U222Section

variable {F : Type*} [Field F]

lemma u222_natDegree_le (i A B C₀ : F) (k : Fin 4) :
    (u222F i A B C₀ k).natDegree ≤ 3 ∧ (u222G i A B C₀ k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [u222F, u222G, u222Q] <;> constructor <;> compute_degree!

/-- **Universal Saturated Planar Quartet Theorem for `U_{2,2,2}(i, A, B, C₀)`.** -/
theorem u222_universal {i A B C₀ : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (hv : U222Valid A B C₀)
  :
    let q := u222Q i A B C₀; let f := u222F i A B C₀; let g := u222G i A B C₀
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ a b : Fin 4, a < b → ∀ x : F,
      ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ (q a b).eval x = 0) ∧
    (∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      ∀ x : F, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0)) ∧
    ((A - i * A) ≠ 0 ∧ -4 * i * A * B ≠ 0 ∧ (B - i * B) ≠ 0 ∧
     -4 * i * A * C₀ ≠ 0 ∧ (C₀ - i * C₀) ≠ 0 ∧ -4 * i * B * C₀ ≠ 0) := by
  intro q f g
  obtain ⟨hA, hB, hC, hAB, hAC, hBC, hA2B2, hA2C2, hB2C2, hA4, hB4, hC4⟩ := hv
  obtain ⟨hi3, hi4, _, _, _⟩ := ci_pows hi
  obtain ⟨hi0, _, h1mi⟩ := one_pm_i_ne hi h2
  have h4ne : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hAmB := sub_ne_zero.mpr hAB; have hAmC := sub_ne_zero.mpr hAC; have hBmC := sub_ne_zero.mpr
    hBC
  have h1c : ∀ (s u v a b : F),
      (C s * ((X - C u) * (X - C v)) * (C a * X +
        C b) : F[X]).coeff 3 = s * a := fun s u v a b => by
    have hp : C s * ((X - C u) * (X - C v)) * (C a * X + C b) =
        C (s * a) * X ^ 3 + C (s * (b - a * (u + v))) * X ^ 2 +
        C (s * (a * u * v - b * (u + v))) * X + C (s * b * u * v) := by
      simp only [map_add, map_sub, map_mul]; ring
    rw [hp]; exact coeff3_of_cubic _ _ _ _
  have h2c : ∀ (s p a b : F),
      (C s * (X ^ 2 + C p) * (C a * X + C b) : F[X]).coeff 3 = s * a := fun s p a b => by
    have hp : C s * (X ^ 2 + C p) * (C a * X + C b) =
        C (s * a) * X ^ 3 + C (s * b) * X ^ 2 + C (s * p * a) * X + C (s * p * b) := by
      simp only [map_mul]; ring
    rw [hp]; exact coeff3_of_cubic _ _ _ _
  have hf1 : (f 1).coeff 3 = (B - C₀) * (A * B - A * C₀ + B * C₀ + C₀ ^ 2) := by
    simpa only [f, u222F, q, u222Q] using h1c _ _ _ _ _
  have hg1 : (g 1).coeff 3 = (B - C₀) * ((-1 + i) * (A - B)) := by
    simpa only [g, u222G, q, u222Q] using h1c _ _ _ _ _
  have hf2 : (f 2).coeff 3 = (A ^ 2 + C₀ ^ 2) * (B - C₀) := by
    simpa only [f, u222F, q, u222Q] using h2c _ _ _ _
  have hg2 : (g 2).coeff 3 = (A ^ 2 + C₀ ^ 2) * (-1 + i) := by
    simpa only [g, u222G, q, u222Q] using h2c _ _ _ _
  have hf3 : (f 3).coeff 3 = (A - C₀) * (A ^ 2 + C₀ ^ 2) := by
    have : f 3 = C ((A - C₀) * (A ^ 2 + C₀ ^ 2)) * ((X - C B) * (X - C (i * B))) *
        (C 1 * X + C 0) := by simp only [f, u222F, u222Q, map_one, one_mul, map_zero, add_zero]
    rw [this, h1c]; ring
  have hg3 : (g 3).coeff 3 = 0 := by
    have : (g 3).natDegree ≤ 2 := by simp only [g, u222G, u222Q]; compute_degree!
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hc012 : (triDet f g 0 1 2).coeff 6 = (-1 + i) * (A ^ 2 + C₀ ^ 2) * (B - C₀) * (B ^ 2 +
    C₀ ^ 2) := by
    have hd : triDet f g 0 1 2 = f 1 * g 2 - g 1 * f 2 := by simp [triDet, f, g, u222F, u222G]
    rw [hd, coeff_sub,
      coeff_mul_33 (u222_natDegree_le i A B C₀ 1).1 (u222_natDegree_le i A B C₀ 2).2,
      coeff_mul_33 (u222_natDegree_le i A B C₀ 1).2 (u222_natDegree_le i A B C₀ 2).1,
      hf1, hf2, hg1, hg2]; ring
  have hc013 : (triDet f g 0 1 3).coeff 6 = (1 - i) * (A - B) * (A - C₀) * (A ^ 2 +
    C₀ ^ 2) * (B - C₀) := by
    have hd : triDet f g 0 1 3 = f 1 * g 3 - g 1 * f 3 := by simp [triDet, f, g, u222F, u222G]
    rw [hd, coeff_sub,
      coeff_mul_33 (u222_natDegree_le i A B C₀ 1).1 (u222_natDegree_le i A B C₀ 3).2,
      coeff_mul_33 (u222_natDegree_le i A B C₀ 1).2 (u222_natDegree_le i A B C₀ 3).1,
      hf1, hf3, hg1, hg3]; ring
  have hc023 : (triDet f g 0 2 3).coeff 6 = (1 - i) * (A - C₀) * (A ^ 2 + C₀ ^ 2) ^ 2 := by
    have hd : triDet f g 0 2 3 = f 2 * g 3 - g 2 * f 3 := by simp [triDet, f, g, u222F, u222G]
    rw [hd, coeff_sub,
      coeff_mul_33 (u222_natDegree_le i A B C₀ 2).1 (u222_natDegree_le i A B C₀ 3).2,
      coeff_mul_33 (u222_natDegree_le i A B C₀ 2).2 (u222_natDegree_le i A B C₀ 3).1,
      hf2, hf3, hg2, hg3]; ring
  have hc123 : (triDet f g 1 2 3).coeff 6 = (1 - i) * (A - B) * (A ^ 2 + B ^ 2) * (A ^ 2 +
    C₀ ^ 2) := by
    have hfour : triDet f g 1 2 3 = triDet f g 0 2 3 - triDet f g 0 1 3 + triDet f g 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]; ring
  have h1mi_neg : -1 + i ≠ 0 := by rw [show -1 + i = -(1 - i) by ring]; exact neg_ne_zero.mpr h1mi
  have hdisj_ll : ∀ u v : F, u ≠ v → u ^ 2 + v ^ 2 ≠ 0 →
      ∀ x, ¬ ((x - u) * (x - i * u) = 0 ∧ (x - v) * (x - i * v) = 0) := by
    intro u v huv huv2 x ⟨h1, h2'⟩
    rcases mul_eq_zero.mp h1 with h1 | h1 <;> rcases mul_eq_zero.mp h2' with h2' | h2'
    · exact huv (by linear_combination -h1 + h2')
    · exact huv2 (by rw [show u = i * v by linear_combination -h1 + h2']; ring_nf; rw [hi]; ring)
    · exact huv2 (by rw [show v = i * u by linear_combination h1 - h2']; ring_nf; rw [hi]; ring)
    · exact huv (mul_left_cancel₀ hi0 (by linear_combination -h1 + h2'))
  have hdisj_lq_s : ∀ u v : F, u ≠ 0 → u ^ 2 + v ^ 2 ≠ 0 →
      ∀ x, ¬ ((x - u) * (x - i * u) = 0 ∧ x ^ 2 + i * u * v = 0) := by
    intro u v hu huv2 x ⟨h1, h2'⟩
    rcases mul_eq_zero.mp h1 with h1 | h1
    · rw [sub_eq_zero.mp h1] at h2'
      have h2'' : u + i * v = 0 := mul_left_cancel₀ hu (by linear_combination h2')
      exact huv2 (by linear_combination (u - i * v) * h2'' + v ^ 2 * hi)
    · rw [sub_eq_zero.mp h1] at h2'
      have h2'' : -u + i * v = 0 := mul_left_cancel₀ hu (by linear_combination h2' - u ^ 2 * hi)
      exact huv2 (by linear_combination (-u - i * v) * h2'' + v ^ 2 * hi)
  have hdisj_lq_o : ∀ r u v : F, r ^ 4 + u ^ 2 * v ^ 2 ≠ 0 →
      ∀ x, ¬ ((x - r) * (x - i * r) = 0 ∧ x ^ 2 + i * u * v = 0) := by
    intro r u v h4 x ⟨h1, h2'⟩
    rcases mul_eq_zero.mp h1 with h1 | h1
    · rw [sub_eq_zero.mp h1] at h2'
      exact h4 (by linear_combination (r ^ 2 - i * u * v) * h2' + u ^ 2 * v ^ 2 * hi)
    · rw [sub_eq_zero.mp h1] at h2'
      exact h4 (by linear_combination (r ^ 2 + i * u * v) * (-h2' + r ^ 2 * hi) +
        u ^ 2 * v ^ 2 * hi)
  have hdisj_qq : ∀ r u v : F, r ≠ 0 → u ≠ v →
      ∀ x, ¬ (x ^ 2 + i * r * u = 0 ∧ x ^ 2 + i * r * v = 0) := fun r u v hr huv x ⟨h1, h2'⟩ =>
    mul_ne_zero (mul_ne_zero hi0 hr) (sub_ne_zero.mpr huv) (by linear_combination h1 - h2')
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hc012]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1mi_neg hA2C2) hBmC) hB2C2
  · rw [hc013]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1mi hAmB) hAmC) hA2C2)
      hBmC
  · rw [hc023]; exact mul_ne_zero (mul_ne_zero h1mi hAmC) (pow_ne_zero 2 hA2C2)
  · rw [hc123]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1mi hAmB) hA2B2) hA2C2
  · intro a b hab x
    rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine iff_of_lin f g (q 0 1) 0 1 ((B - C₀) * (A * B - A * C₀ + B * C₀ + C₀ ^ 2))
        ((B - C₀) * ((1 + i) * (A - B) * C₀ ^ 2)) ((B - C₀) * ((-1 + i) * (A - B)))
        ((B - C₀) * (A * B + A * C₀ - B * C₀ + C₀ ^ 2))
        (fun y => by simp [f, u222F, q]; ring) (fun y => by simp [g, u222G, q]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi]; ring : _ = (B - C₀) ^ 2 * (A ^ 2 +
    C₀ ^ 2) * (B ^ 2 +
        C₀ ^ 2)) ?_
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hBmC) hA2C2) hB2C2
    · refine iff_of_lin f g (q 0 2) 0 2 ((A ^ 2 + C₀ ^ 2) * (B - C₀))
        ((A ^ 2 + C₀ ^ 2) * ((1 + i) * B * C₀)) ((A ^ 2 + C₀ ^ 2) * (-1 + i))
        ((A ^ 2 + C₀ ^ 2) * (B - C₀))
        (fun y => by simp [f, u222F, q]; ring) (fun y => by simp [g, u222G, q]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi]; ring : _ = (A ^ 2 + C₀ ^ 2) ^ 2 *
    (B ^ 2 +
        C₀ ^ 2)) ?_
      exact mul_ne_zero (pow_ne_zero 2 hA2C2) hB2C2
    · exact ⟨fun ⟨_, hg⟩ => (mul_eq_zero.mp (by simpa [g, u222G, q] using hg.symm)).resolve_left
          (mul_ne_zero hAmC hA2C2),
        fun hq0 => by constructor <;> simp [f, g, u222F, u222G,
          show (u222Q i A B C₀ 0 3).eval x = 0 from hq0]⟩
    · refine iff_of_lin f g (q 1 2) 1 2
        (B * C₀ ^ 2 - B ^ 2 * C₀ - A * C₀ ^ 2 + 2 * A * B * C₀ - A * B ^ 2 - A ^ 2 * C₀ +
          A ^ 2 * B)
        ((1 + i) * (B ^ 2 * C₀ ^ 2 - A * B * C₀ ^ 2 + A * B ^ 2 * C₀ +
          A ^ 2 * C₀ ^ 2 - A ^ 2 * B * C₀ + A ^ 2 * B ^ 2))
        ((-1 + i) * (C₀ ^ 2 - B * C₀ + B ^ 2 + A * C₀ - A * B + A ^ 2))
        (-B * C₀ ^ 2 + B ^ 2 * C₀ + A * C₀ ^ 2 - 2 * A * B * C₀ + A * B ^ 2 + A ^ 2 * C₀ - A ^
    2 * B)
        (fun y => by simp only [f, u222F, q, u222Q, eval_sub, eval_mul, eval_add, eval_pow,
          eval_C, eval_X]; ring_nf; simp only [hi]; ring)
        (fun y => by simp only [g, u222G, q, u222Q, eval_sub, eval_mul, eval_add, eval_pow,
          eval_C, eval_X]; ring_nf; simp only [hi]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi]; ring : _ = (A ^ 2 + B ^ 2) * (A ^
    2 + C₀ ^ 2) * (B ^ 2 +
        C₀ ^ 2)) ?_
      exact mul_ne_zero (mul_ne_zero hA2B2 hA2C2) hB2C2
    · refine iff_of_lin f g (q 1 3) 1 3
        (-B ^ 2 * C₀ + 2 * A * B * C₀ - A * B ^ 2 - A ^ 2 * C₀ + A ^ 3)
        ((1 + i) * (-A ^ 2 * B * C₀ + A ^ 2 * B ^ 2 + A ^ 3 * C₀ - A ^ 3 * B))
        ((-1 + i) * (-B * C₀ + B ^ 2 + A * C₀ - A * B))
        (-B ^ 2 * C₀ + A * B ^ 2 + A ^ 2 * C₀ - 2 * A ^ 2 * B + A ^ 3)
        (fun y => by simp only [f, u222F, q, u222Q, eval_sub, eval_mul, eval_add,
          eval_C, eval_X]; ring_nf; simp only [hi]; ring)
        (fun y => by simp only [g, u222G, q, u222Q, eval_sub, eval_mul, eval_add,
          eval_C, eval_X]; ring_nf; simp only [hi]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi]; ring : _ = (A - B) ^ 2 * (A ^ 2 +
    B ^ 2) * (A ^ 2 +
        C₀ ^ 2)) ?_
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hAmB) hA2B2) hA2C2
    · refine iff_of_lin f g (q 2 3) 2 3
        (-B * C₀ ^ 2 + A * C₀ ^ 2 - A ^ 2 * B + A ^ 3) ((1 + i) * (-A * B * C₀ ^ 2 - A ^ 3 * B))
        ((-1 + i) * (-C₀ ^ 2 - A ^ 2)) (-B * C₀ ^ 2 + A * C₀ ^ 2 - A ^ 2 * B + A ^ 3)
        (fun y => by simp only [f, u222F, q, u222Q, eval_sub, eval_mul, eval_add, eval_pow,
          eval_C, eval_X]; ring)
        (fun y => by simp only [g, u222G, q, u222Q, eval_sub, eval_mul, eval_add, eval_pow,
          eval_C, eval_X]; ring_nf; simp only [hi]; ring) ?_ x
      refine nz_of_eq (by ring_nf; simp only [hi]; ring : _ = (A ^ 2 + B ^ 2) * (A ^ 2 +
        C₀ ^ 2) ^ 2) ?_
      exact mul_ne_zero hA2B2 (pow_ne_zero 2 hA2C2)
  · refine disj_of_lt (fun a b c d hab hcd hlt x ⟨h1, h2'⟩ => ?_)
    rcases pair_lt_cases a b c d hab hcd hlt with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals simp only [q, u222Q, eval_mul, eval_add, eval_sub, eval_pow, eval_C,
      eval_X] at h1 h2'
    · exact hdisj_lq_s A B hA hA2B2 x ⟨h1, h2'⟩
    · exact hdisj_ll A B hAB hA2B2 x ⟨h1, h2'⟩
    · exact hdisj_lq_s A C₀ hA hA2C2 x ⟨h1, h2'⟩
    · exact hdisj_ll A C₀ hAC hA2C2 x ⟨h1, h2'⟩
    · exact hdisj_lq_o A B C₀ hA4 x ⟨h1, h2'⟩
    · exact hdisj_lq_s B A hB (by rwa [add_comm]) x ⟨h2', by linear_combination h1⟩
    · exact hdisj_qq A B C₀ hA hBC x ⟨h1, h2'⟩
    · exact hdisj_lq_o C₀ A B hC4 x ⟨h2', h1⟩
    · exact hdisj_qq B A C₀ hB hAC x ⟨by linear_combination h1, by linear_combination h2'⟩
    · exact hdisj_lq_o B A C₀ hB4 x ⟨h1, h2'⟩
    · exact hdisj_ll B C₀ hBC hB2C2 x ⟨h1, h2'⟩
    · exact hdisj_lq_s B C₀ hB hB2C2 x ⟨h1, h2'⟩
    · exact hdisj_lq_s C₀ A hC (by rwa [add_comm]) x ⟨h2', by linear_combination h1⟩
    · exact hdisj_qq C₀ A B hC hAB x ⟨by linear_combination h1, by linear_combination h2'⟩
    · exact hdisj_lq_s C₀ B hC (by rwa [add_comm]) x ⟨h1, by linear_combination h2'⟩
  · exact ⟨by rw [show A - i * A = A * (1 - i) by ring]; exact mul_ne_zero hA h1mi,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4ne) hi0) hA) hB,
      by rw [show B - i * B = B * (1 - i) by ring]; exact mul_ne_zero hB h1mi,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4ne) hi0) hA) hC,
      by rw [show C₀ - i * C₀ = C₀ * (1 - i) by ring]; exact mul_ne_zero hC h1mi,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4ne) hi0) hB) hC⟩

/-- **Exact `GL_2(F)` specialization `U_{2,2,2}(i, i*t, 1, -1) ≅ Fam1(i, t)`** (`det = -1`). -/
theorem u222_specializes_to_fam1 {i t : F} (hi : i ^ 2 = -1) :
    ∀ k : Fin 4,
      fam1F i t k = C i * (u222F i (i * t) 1 (-1) k + C (1 + i) * u222G i (i * t) 1 (-1) k) ∧
      fam1G i t k = C i * u222G i (i * t) 1 (-1) k := by
  obtain ⟨_, _, hc2, hc3, hc4⟩ := ci_pows hi
  obtain ⟨hc5, hc6, hc7⟩ := ci_hi_pows hi
  intro k; fin_cases k
  · exact ⟨by simp [fam1F, u222F, u222G], by simp [fam1G, u222G]⟩
  all_goals constructor <;>
    (simp only [fam1F, fam1G, u222F, u222G, u222Q, map_add, map_sub, map_mul, map_neg,
       map_pow, map_one, map_ofNat]
     ring_nf; simp only [hc2, hc3, hc4, hc5, hc6, hc7]
     ring)

/-- **Exact `σ_5` + anti-diagonal swap `U_{2,2,2}(w'^8, w'^2, 1, w'^14) ≅ Class 4`.** -/
theorem u222_specializes_to_class4 {w : F} (hw : w ^ 16 = -1) :
    let w' := w ^ 5; let s := -(z w ^ 3 + z w ^ 7)
    let p : Fin 4 → Fin 4 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
    s * (z w + z w ^ 5) = (2 : F) ∧
    ∀ k : Fin 4,
      C (2 : F) * class4F w k = C s * u222G (w' ^ 8) (w' ^ 2) 1 (w' ^ 14) (p k) ∧
      C (2 : F) * class4G w k = C s * u222F (w' ^ 8) (w' ^ 2) 1 (w' ^ 14) (p k) := by
  intro w' s p; obtain ⟨hz8, hz9, hz10, hz11, hz12, hz13, hz14⟩ := cz_pows hw
  obtain ⟨z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31⟩ :=
    cz_ext hw
  have hw'8 : w' ^ 8 = z w ^ 4 := by
    calc w' ^ 8 = (w ^ 16) ^ 2 * w ^ 8 := by simp only [w']; ring
      _ = z w ^ 4 := by rw [hw]; simp only [z]; ring
  have hw'2 : w' ^ 2 = z w ^ 5 := by simp only [w', z]; ring
  have hw'14 : w' ^ 14 = z w ^ 3 := by
    calc w' ^ 14 = (w ^ 16) ^ 4 * w ^ 6 := by simp only [w']; ring
      _ = z w ^ 3 := by rw [hw]; simp only [z]; ring
  have hbez : s * (z w + z w ^ 5) = (2 : F) := by
    have h8 : z w ^ 8 = -1 := by rw [show z w ^ 8 = w ^ 16 by simp only [z]; ring, hw]
    have h12 : z w ^ 12 = -z w ^ 4 := by rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add, h8]; ring
    simp only [s]; ring_nf; simp only [h8, h12]; ring
  have s32 : ∀ k : ℕ, (C (z w) : F[X]) ^ (32 + k) = (C (z w) : F[X]) ^ k :=
    fun k => by rw [show 32 + k = 16 + (16 + k) by omega, pow_add, z16, one_mul, pow_add, z16,
    one_mul]
  have hz32 : (C (z w) : F[X]) ^ 32 = 1 := by simpa using s32 0
  have hz33 : (C (z w) : F[X]) ^ 33 = C (z w) := by simpa using s32 1
  have hz34 : (C (z w) : F[X]) ^ 34 = (C (z w) : F[X]) ^ 2 := s32 2
  have hz35 : (C (z w) : F[X]) ^ 35 = (C (z w) : F[X]) ^ 3 := s32 3
  have hz36 : (C (z w) : F[X]) ^ 36 = (C (z w) : F[X]) ^ 4 := s32 4
  have hz37 : (C (z w) : F[X]) ^ 37 = (C (z w) : F[X]) ^ 5 := s32 5
  have hz38 : (C (z w) : F[X]) ^ 38 = (C (z w) : F[X]) ^ 6 := s32 6
  have hz39 : (C (z w) : F[X]) ^ 39 = (C (z w) : F[X]) ^ 7 := s32 7
  refine ⟨hbez, fun k => ?_⟩; fin_cases k
  · exact ⟨by simp [class4F, u222G, p], by simp [class4G, u222F, p]⟩
  all_goals constructor <;>
    (simp only [class4F, class4G, u222F, u222G, u222Q, p, s, hw'8, hw'2, hw'14,
       map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
     ring_nf
     simp only [hz8, hz9, hz10, hz11, hz12, hz13, hz14, z15, z16, z17, z18, z19, z20, z21, z22,
       z23, z24, z25, z26, z27, z28, z29, z30, z31, hz32, hz33, hz34, hz35, hz36, hz39]
     ring)

/-- **Exact `GL_2(F)` specialization `U_{2,2,2}(w^8, w^2, 1, w^4)(-w^14 * X) ≅ Class 5`.** -/
theorem u222_specializes_to_class5 {w : F} (hw : w ^ 16 = -1) :
    let sc := -w ^ 14; let p : Fin 4 → Fin 4 | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
    let fS : Fin 4 → F[X] := fun k =>
      (u222F (w ^ 8) (w ^ 2) 1 (w ^ 4) (p k)).comp (C sc * X) -
      (u222F (w ^ 8) (w ^ 2) 1 (w ^ 4) 2).comp (C sc * X)
    let gS : Fin 4 → F[X] := fun k =>
      (u222G (w ^ 8) (w ^ 2) 1 (w ^ 4) (p k)).comp (C sc * X) -
      (u222G (w ^ 8) (w ^ 2) 1 (w ^ 4) 2).comp (C sc * X)
    let a := (2 + 2 * z w ^ 6 : F)
    let b := (1 - z w - z w ^ 2 + z w ^ 3 + z w ^ 4 - z w ^ 5 + z w ^ 6 - z w ^ 7 : F)
    let c := (1 + z w - z w ^ 2 - z w ^ 3 + z w ^ 4 + z w ^ 5 - z w ^ 6 + z w ^ 7 : F)
    let d := (2 * z w ^ 4 - 2 * z w ^ 6 : F)
    (a * d - b * c) * (-z w ^ 3 - z w ^ 5) = (4 : F) ∧
    ∀ k : Fin 4, C (2 : F) * class5F w k = C a * fS k + C b * gS k ∧
      C (2 : F) * class5G w k = C c * fS k + C d * gS k := by
  intro sc p fS gS a b c d; obtain ⟨hz8, hz9, hz10, hz11, hz12, hz13, hz14⟩ := cz_pows hw
  have h8 : z w ^ 8 = -1 := by rw [show z w ^ 8 = w ^ 16 by simp only [z]; ring, hw]
  have stz : ∀ k : ℕ, z w ^ (8 + k) = -z w ^ k := fun k => by rw [pow_add, h8, neg_one_mul]
  have hdet : (a * d - b * c) * (-z w ^ 3 - z w ^ 5) = (4 : F) := by
    have h9 : z w ^ 9 = -z w := by simpa using stz 1
    have h10 : z w ^ 10 = -z w ^ 2 := stz 2
    have h11 : z w ^ 11 = -z w ^ 3 := stz 3
    have h12 : z w ^ 12 = -z w ^ 4 := stz 4
    have h13 : z w ^ 13 = -z w ^ 5 := stz 5
    have h14 : z w ^ 14 = -z w ^ 6 := stz 6
    have h15 : z w ^ 15 = -z w ^ 7 := stz 7
    have hdet0 : a * d - b * c = -2 * z w + 2 * z w ^ 3 + 2 * z w ^ 5 - 2 * z w ^ 7 := by
      dsimp only [a, b, c, d]; ring_nf; simp only [h8, h9, h10, h11, h12, h13, h14]; ring
    rw [hdet0]; ring_nf; simp only [h8, h12]; ring
  have hw8 : w ^ 8 = z w ^ 4 := by simp only [z]; ring
  have hw4 : w ^ 4 = z w ^ 2 := by simp only [z]; ring
  have hsc : sc = -z w ^ 7 := by simp only [sc, z]; ring
  obtain ⟨hz15, h16z, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31⟩ :=
    cz_ext hw
  have s32 : ∀ m : ℕ, (C (z w) : F[X]) ^ (32 + m) = (C (z w) : F[X]) ^ m := fun m => by
    rw [show 32 + m = 16 + (16 + m) by omega, pow_add, h16z, one_mul, pow_add, h16z, one_mul]
  have z32 : (C (z w) : F[X]) ^ 32 = 1 := by simpa using s32 0
  have z33 : (C (z w) : F[X]) ^ 33 = C (z w) := by simpa using s32 1
  have z34 : (C (z w) : F[X]) ^ 34 = (C (z w) : F[X]) ^ 2 := s32 2
  have z35 : (C (z w) : F[X]) ^ 35 = (C (z w) : F[X]) ^ 3 := s32 3
  have z36 : (C (z w) : F[X]) ^ 36 = (C (z w) : F[X]) ^ 4 := s32 4
  have z37 : (C (z w) : F[X]) ^ 37 = (C (z w) : F[X]) ^ 5 := s32 5
  have z38 : (C (z w) : F[X]) ^ 38 = (C (z w) : F[X]) ^ 6 := s32 6
  have z39 : (C (z w) : F[X]) ^ 39 = (C (z w) : F[X]) ^ 7 := s32 7
  have hw2z : w ^ 2 = z w := rfl
  refine ⟨hdet, fun k => ?_⟩
  fin_cases k
  · exact ⟨by simp [class5F, fS, gS, p], by simp [class5G, fS, gS, p]⟩
  all_goals
    constructor <;>
    · dsimp only [fS, gS, p, a, b, c, d]
      simp only [class5F, class5G, u222F, u222G, u222Q]
      simp only [hw8, hw4, hw2z, hsc]
      simp only [zero_comp, add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
      ring_nf
      simp only [hz8, hz9, hz10, hz11, hz12, hz13, hz14, hz15, h16z, z17, z18, z19,
        z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31,
        z32, z33, z34, z35, z36]
      ring

end U222Section

section U321Section

variable {F : Type*} [Field F]

lemma u321_natDegree_le (u s : F) (k : Fin 4) :
    (u321F u s k).natDegree ≤ 3 ∧ (u321G u s k).natDegree ≤ 3 := by
  fin_cases k <;> simp only [u321F, u321G, u321Q] <;> constructor <;> compute_degree!

/-- **Universal Saturated `(3,2,1)` Quartet Theorem for `U_{3,2,1}(u, s)`** (`ℤ[u, s][X]`,
no `i = √-1` required). -/
theorem u321_universal {u s : F} (h2 : (2 : F) ≠ 0) (hv : U321Valid u s) :
    let q := u321Q u s; let f := u321F u s; let g := u321G u s
    ((triDet f g 0 1 2).coeff 6 ≠ 0 ∧ (triDet f g 0 1 3).coeff 6 ≠ 0 ∧
     (triDet f g 0 2 3).coeff 6 ≠ 0 ∧ (triDet f g 1 2 3).coeff 6 ≠ 0) ∧
    (∀ a b : Fin 4, a < b → ∀ x : F,
      ((f a).eval x = (f b).eval x ∧ (g a).eval x = (g b).eval x) ↔ (q a b).eval x = 0) ∧
    (∀ a b c d : Fin 4, a < b → c < d → (a, b) ≠ (c, d) →
      ∀ x : F, ¬ ((q a b).eval x = 0 ∧ (q c d).eval x = 0)) := by
  intro q f g
  obtain ⟨hu, hs, hu2m, hu2p, hsm, hsp, hu2sm, hu2sp, hu2s2m, hu2s2p,
    hu4sm, hu4s3m, hu6s4m, hu6s2m, hu6s2p⟩ := hv
  have hf1 : (f 1).coeff 3 = -s * (s - 1) * (u ^ 2 * s + 1) := by
    have : f 1 = C (-s * (s - 1) * (u ^ 2 * s + 1)) * X ^ 3 +
        C (s * (s - 1) * (u ^ 2 * s + 1) * u ^ 4 * s) * X ^ 2 +
        C (s * (s - 1) * (u ^ 2 * s + 1) * u ^ 2) * X +
        C (-s * (s - 1) * (u ^ 2 * s + 1) * u ^ 6 * s) := by
      simp only [f, u321F, u321Q, map_add, map_sub, map_mul, map_neg, map_pow]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hg1 : (g 1).coeff 3 = 0 := by simp [g, u321G]
  have hf2 : (f 2).coeff 3 = 0 := by
    simp only [f, u321F]; exact coeff_eq_zero_of_natDegree_lt (by compute_degree!)
  have hg2 : (g 2).coeff 3 = s * (u ^ 2 * s - 1) * (u ^ 2 * s + 1) := by
    have : g 2 = C (s * (u ^ 2 * s - 1) * (u ^ 2 * s + 1)) * X ^ 3 +
        C (-(u ^ 2 * s - 1) * (u ^ 2 * s + 1) * (1 + u ^ 2 * s * (s - 1))) * X ^ 2 +
        C ((u ^ 2 * s - 1) * (u ^ 2 * s + 1) * (u ^ 2 * (s - 1) - u ^ 4 * s ^ 2)) * X +
        C ((u ^ 2 * s - 1) * (u ^ 2 * s + 1) * u ^ 4 * s) := by
      simp only [g, u321G, map_add, map_sub, map_mul, map_neg, map_pow, map_one]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hf3 : (f 3).coeff 3 = -(s - 1) * (u ^ 2 * s - 1) := by
    have : f 3 = C (-(s - 1) * (u ^ 2 * s - 1)) * X ^ 3 +
        C ((s - 1) * (u ^ 2 * s - 1) * (1 + u ^ 2 * s * (u ^ 2 * s + 1))) * X ^ 2 +
        C ((s - 1) * (u ^ 2 * s - 1) * (u ^ 4 * s - u ^ 2 * s * (u ^ 2 * s + 1))) * X +
        C (-(s - 1) * (u ^ 2 * s - 1) * u ^ 4 * s) := by
      simp only [f, u321F, map_add, map_sub, map_mul, map_neg, map_pow, map_one]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hg3 : (g 3).coeff 3 = (u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1) := by
    have : g 3 = C ((u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1)) * X ^ 3 +
        C (-(u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1)) * X ^ 2 +
        C (-(u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1) * u ^ 4 * s) * X +
        C ((u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1) * u ^ 4 * s) := by
      simp only [g, u321G, map_add, map_sub, map_mul, map_neg, map_pow, map_one]; ring
    rw [this]; exact coeff3_of_cubic _ _ _ _
  have hc012 : (triDet f g 0 1 2).coeff 6 = -s ^ 2 * (s - 1) * (u ^ 2 * s - 1) * (u ^ 2 *
    s + 1) ^ 2 := by
    have hd : triDet f g 0 1 2 = f 1 * g 2 - g 1 * f 2 := by simp [triDet, f, g, u321F, u321G]
    rw [hd, coeff_sub, coeff_mul_33 (u321_natDegree_le u s 1).1 (u321_natDegree_le u s 2).2,
      coeff_mul_33 (u321_natDegree_le u s 1).2 (u321_natDegree_le u s 2).1, hf1, hf2, hg1,
        hg2]; ring
  have hc013 : (triDet f g 0 1 3).coeff 6 =
      -s * (s - 1) * (u ^ 2 * s - 1) * (u ^ 2 * s + 1) * (u ^ 2 * s ^ 2 + 1) := by
    have hd : triDet f g 0 1 3 = f 1 * g 3 - g 1 * f 3 := by simp [triDet, f, g, u321F, u321G]
    rw [hd, coeff_sub, coeff_mul_33 (u321_natDegree_le u s 1).1 (u321_natDegree_le u s 3).2,
      coeff_mul_33 (u321_natDegree_le u s 1).2 (u321_natDegree_le u s 3).1, hf1, hf3, hg1,
        hg3]; ring
  have hc023 : (triDet f g 0 2 3).coeff 6 = s * (s - 1) * (u ^ 2 * s - 1) ^ 2 * (u ^ 2 *
    s + 1) := by
    have hd : triDet f g 0 2 3 = f 2 * g 3 - g 2 * f 3 := by simp [triDet, f, g, u321F, u321G]
    rw [hd, coeff_sub, coeff_mul_33 (u321_natDegree_le u s 2).1 (u321_natDegree_le u s 3).2,
      coeff_mul_33 (u321_natDegree_le u s 2).2 (u321_natDegree_le u s 3).1, hf2, hf3, hg2,
        hg3]; ring
  have hc123 : (triDet f g 1 2 3).coeff 6 =
      s ^ 2 * (u ^ 2 - 1) * (s - 1) * (u ^ 2 * s - 1) * (u ^ 2 * s + 1) := by
    have hfour : triDet f g 1 2 3 = triDet f g 0 2 3 - triDet f g 0 1 3 + triDet f g 0 1 2 := by
      unfold triDet; ring
    rw [hfour, coeff_add, coeff_sub, hc023, hc013, hc012]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hc012]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hs))
    hsm)
      hu2sm) (pow_ne_zero 2 hu2sp)
  · rw [hc013]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hsm)
      hu2sm) hu2sp) hu2s2p
  · rw [hc023]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hsm) (pow_ne_zero 2 hu2sm)) hu2sp
  · rw [hc123]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) hu2m)
      hsm) hu2sm) hu2sp
  · intro a b hab x
    rcases edge_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by simpa [f, u321F, q] using hf.symm)).resolve_left
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs) hsm) hu2sp),
        fun hq0 => by constructor <;> simp [f, g, u321F, u321G,
          show (u321Q u s 0 1).eval x = 0 from hq0]⟩
    · refine ⟨fun ⟨hf, _⟩ => ?_, fun hq0 => ?_⟩
      · have hmul : (q 0 2).eval x * ((s - 1) * (u ^ 2 * s - 1) * (u ^ 2 * s + 1)) = 0 := by
          have h0 : (f 2).eval x = 0 := hf.symm
          simp only [f, u321F, q, u321Q, eval_mul, eval_add, eval_sub, eval_neg, eval_C,
            eval_X] at h0 ⊢
          linear_combination h0
        exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (mul_ne_zero hsm hu2sm) hu2sp)
      · simp only [q, u321Q, eval_mul, eval_add, eval_sub, eval_C, eval_X] at hq0
        rcases mul_eq_zero.mp hq0 with h | h
        · have hx : x = -u ^ 2 := by linear_combination h
          subst hx; constructor <;> simp [f, g, u321F, u321G]
        · have hx : x = u ^ 2 * s := by linear_combination h
          subst hx; constructor <;> simp [f, g, u321F, u321G]
    · refine iff_of_quad f g (q 0 3) 0 3
        (-(s - 1) * (u ^ 2 * s - 1)) ((s - 1) * (u ^ 2 * s - 1) * u ^ 2 * s * (u ^ 2 * s + 1))
        ((s - 1) * (u ^ 2 * s - 1) * u ^ 4 * s) ((u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1)) 0
        (-(u ^ 2 * s ^ 2 + 1) * (u ^ 2 * s - 1) * u ^ 4 * s)
        (fun y => by simp [f, u321F, q, u321Q]; ring)
        (fun y => by simp [g, u321G, q, u321Q]; ring) ?_ x
      exact nz_of_eq (y := u ^ 8 * s ^ 3 * (s - 1) ^ 2 * (u ^ 2 * s - 1) ^ 4 *
        (u ^ 2 * s + 1) ^ 2 * (u ^ 2 * s ^ 2 + 1) ^ 2) (by ring)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (pow_ne_zero 8 hu) (pow_ne_zero 3 hs)) (pow_ne_zero 2 hsm))
          (pow_ne_zero 4 hu2sm)) (pow_ne_zero 2 hu2sp)) (pow_ne_zero 2 hu2s2p))
    · refine ⟨fun ⟨hf, hg⟩ => ?_, fun hq0 => ?_⟩
      · by_contra hq0
        have h1 : (q 1 2).eval x * ((-s ^ 3 + s ^ 4 - u ^ 2 * s ^ 4 + u ^ 2 * s ^ 5) * x ^ 2 +
            (-u ^ 2 * s ^ 3 + u ^ 2 * s ^ 4 + u ^ 6 * s ^ 5 - u ^ 6 * s ^ 6) * x +
              (u ^ 4 * s ^ 4 - u ^ 4 * s ^ 5 + u ^ 6 * s ^ 5 - u ^ 6 * s ^ 6)) = 0 := by
          have hs0 : s ^ 3 * ((f 2).eval x - (f 1).eval x) = 0 := by
            rw [hf.symm, sub_self, mul_zero]
          have heq : (q 1 2).eval x * ((-s ^ 3 + s ^ 4 - u ^ 2 * s ^ 4 + u ^ 2 * s ^ 5) * x ^ 2 +
              (-u ^ 2 * s ^ 3 + u ^ 2 * s ^ 4 + u ^ 6 * s ^ 5 - u ^ 6 * s ^ 6) * x +
              (u ^ 4 * s ^ 4 - u ^ 4 * s ^ 5 + u ^ 6 * s ^ 5 - u ^ 6 * s ^ 6)) =
              s ^ 3 * ((f 2).eval x - (f 1).eval x) := by
            simp only [f, u321F, q, u321Q, eval_sub, eval_mul, eval_add, eval_neg,
              eval_pow, eval_C, eval_X, eval_one]; ring
          rw [heq, hs0]
        have h2' : (q 1 2).eval x * ((-s ^ 3 + u ^ 4 * s ^ 5) * x ^ 2 +
            (-u ^ 2 * s ^ 3 + u ^ 2 * s ^ 4 + u ^ 6 * s ^ 5 - u ^ 6 * s ^ 6) * x +
              (u ^ 4 * s ^ 4 - u ^ 8 * s ^ 6)) = 0 := by
          have hs0 : s ^ 3 * ((g 2).eval x -
            (g 1).eval x) = 0 := by rw [hg.symm, sub_self, mul_zero]
          have heq : (q 1 2).eval x * ((-s ^ 3 + u ^ 4 * s ^ 5) * x ^ 2 +
              (-u ^ 2 * s ^ 3 + u ^ 2 * s ^ 4 + u ^ 6 * s ^ 5 - u ^ 6 * s ^ 6) * x +
              (u ^ 4 * s ^ 4 - u ^ 8 * s ^ 6)) =
              s ^ 3 * ((g 2).eval x - (g 1).eval x) := by
            simp only [g, u321G, q, u321Q, eval_sub, eval_mul, eval_add, eval_neg,
              eval_C, eval_X, eval_one, eval_zero]; ring
          rw [heq, hs0]
        exact quad_ncz _ _ _ _ _ _ x
          ((mul_eq_zero.mp h1).resolve_left hq0) ((mul_eq_zero.mp h2').resolve_left hq0)
          (by exact nz_of_eq (by ring) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero
                (pow_ne_zero 8 hu) (pow_ne_zero 15 hs)) (pow_ne_zero 2 hu2m))
                (pow_ne_zero 2 hsm)) (pow_ne_zero 2 hu2sm)) (pow_ne_zero 4 hu2sp)))
      · have hsx : s * x = 1 := sub_eq_zero.mp (by simpa [q, u321Q] using hq0)
        have hx : x = s⁻¹ := eq_inv_of_mul_eq_one_right hsx
        subst hx
        exact ⟨by simp only [f, u321F, u321Q, eval_mul, eval_add, eval_sub, eval_neg,
            eval_pow, eval_C, eval_X]; field_simp [hs]; ring,
          by simp only [g, u321G, eval_mul, eval_add, eval_sub, eval_neg,
            eval_C, eval_X, eval_one, eval_zero, mul_inv_cancel₀ hs, sub_self, mul_zero]⟩
    · refine iff_of_lin f g (q 1 3) 1 3
        (-1 + s ^ 2 + u ^ 2 * s - 2 * u ^ 2 * s ^ 2 + u ^ 2 * s ^ 3) (1 - s +
          u ^ 4 * s ^ 2 - u ^ 4 * s ^ 3)
        (-1 + u ^ 2 * s - u ^ 2 * s ^ 2 + u ^ 4 * s ^ 3) (1 - u ^ 2 * s +
          u ^ 2 * s ^ 2 - u ^ 4 * s ^ 3)
        (fun y => by simp only [f, u321F, q, u321Q, eval_sub, eval_mul, eval_add, eval_neg,
          eval_pow, eval_C, eval_X, eval_one]; ring)
        (fun y => by simp only [g, u321G, q, u321Q, eval_sub, eval_mul, eval_add, eval_neg,
          eval_pow, eval_C, eval_X, eval_one, eval_zero]; ring) ?_ x
      exact nz_of_eq (by ring) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        hs hu2m) hsm)
        hu2sm) hu2sp) hu2s2p)
    · have h1f : ∀ y, (f 3).eval y -
      (f 2).eval y = (q 2 3).eval y * (-(s - 1) * (u ^ 2 * s - 1)) :=
        fun y => by simp only [f, u321F, q, u321Q, eval_sub, eval_mul, eval_add, eval_neg,
          eval_pow, eval_C, eval_X, eval_one]; ring
      have h2g : ∀ y, (g 3).eval y -
        (g 2).eval y = (q 2 3).eval y * (-(s - 1) * (u ^ 2 * s - 1)) :=
        fun y => by simp only [g, u321G, q, u321Q, eval_sub, eval_mul, eval_add, eval_neg,
          eval_pow, eval_C, eval_X, eval_one]; ring
      exact ⟨fun ⟨hf, _⟩ => (mul_eq_zero.mp (by rw [← h1f x, hf.symm, sub_self])).resolve_right
          (mul_ne_zero (neg_ne_zero.mpr hsm) hu2sm),
        fun hq0 => ⟨(sub_eq_zero.mp (by rw [h1f x, hq0, zero_mul])).symm,
          (sub_eq_zero.mp (by rw [h2g x, hq0,
            zero_mul])).symm⟩⟩
  · refine disj_of_lt (fun a b c d hab hcd hlt x ⟨h1, h2'⟩ => ?_)
    rcases pair_lt_cases a b c d hab hcd hlt with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals simp only [q, u321Q, eval_mul, eval_add, eval_sub, eval_pow,
      eval_C, eval_X, eval_one] at h1 h2'
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · rw [eq_neg_of_add_eq_zero_left h'] at h
        exact mul_ne_zero (pow_ne_zero 2 hu) hu2m (by linear_combination h)
      · rw [sub_eq_zero.mp h'] at h
        exact mul_ne_zero (pow_ne_zero 2 hu) hu2s2m (by linear_combination h)
      · rw [sub_eq_zero.mp h] at h'
        exact mul_ne_zero (pow_ne_zero 2 hu) hu2sp (by linear_combination h')
      · rw [sub_eq_zero.mp h] at h'
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hs) hu2m (by linear_combination h')
    · rw [sub_eq_zero.mp h2'] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact hu2m (by linear_combination -h)
      · exact hu4sm (by linear_combination -h)
    · have hsx : s * x = 1 := sub_eq_zero.mp h2'
      rcases mul_eq_zero.mp h1 with h | h
      · exact hu2s2m (by linear_combination -s ^ 2 * h + (s * x + 1) * hsx)
      · rw [sub_eq_zero.mp h] at hsx
        exact mul_ne_zero hu2sm hu2sp (by linear_combination hsx)
    · have hx2 : x ^ 2 = u ^ 4 * s := sub_eq_zero.mp h2'
      rcases mul_eq_zero.mp h1 with h | h
      · rw [hx2] at h; exact mul_ne_zero (pow_ne_zero 2 hu) hu2sm (by linear_combination h)
      · rw [sub_eq_zero.mp h] at hx2
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu) hs) hu4sm (by linear_combination hx2)
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · exact mul_ne_zero h2 (pow_ne_zero 2 hu) (by linear_combination h' - h)
      · rw [sub_eq_zero.mp h'] at h
        exact mul_ne_zero (pow_ne_zero 2 hu) hu6s4m (by linear_combination h)
      · rw [sub_eq_zero.mp h] at h'
        exact mul_ne_zero (pow_ne_zero 2 hu) hu6s2p (by linear_combination h')
      · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu) hs) hsm (by linear_combination h - h')
    · rw [sub_eq_zero.mp h2'] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact hu2p (by linear_combination h)
      · exact hu2sm (by linear_combination -h)
    · have hsx : s * x = 1 := sub_eq_zero.mp h2'
      rcases mul_eq_zero.mp h1 with h | h
      · exact hu2sp (by linear_combination s * h - hsx)
      · exact hu2s2m (by linear_combination -s * h + hsx)
    · have hx2 : x ^ 2 = u ^ 4 * s := sub_eq_zero.mp h2'
      rcases mul_eq_zero.mp h1 with h | h
      · rw [eq_neg_of_add_eq_zero_left h] at hx2
        exact mul_ne_zero (pow_ne_zero 4 hu) hsm (by linear_combination -hx2)
      · rw [sub_eq_zero.mp h] at hx2
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu) hs) hsm (by linear_combination hx2)
    · rcases mul_eq_zero.mp h1 with h | h <;> rcases mul_eq_zero.mp h2' with h' | h'
      · rw [eq_neg_of_add_eq_zero_left h] at h'
        exact mul_ne_zero (pow_ne_zero 2 hu) hu2p (by linear_combination h')
      · rw [eq_neg_of_add_eq_zero_left h] at h'
        exact mul_ne_zero (pow_ne_zero 2 hu) hu2s2p (by linear_combination -h')
      · rw [sub_eq_zero.mp h] at h'
        exact mul_ne_zero (pow_ne_zero 2 hu) hu2s2p (by linear_combination h')
      · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hs) hu2sm (by linear_combination h -
        h')
    · rw [sub_eq_zero.mp h1] at h2'; exact hsm (by linear_combination h2')
    · rw [sub_eq_zero.mp h1] at h2'; exact hu4sm (by linear_combination -h2')
    · rw [sub_eq_zero.mp h1] at h2'
      rcases mul_eq_zero.mp h2' with h | h
      · exact hu2p (by linear_combination h)
      · exact mul_ne_zero hu2sm hu2sp (by linear_combination -h)
    · have hsx : s * x = 1 := sub_eq_zero.mp h1
      exact hu4s3m (by linear_combination -s ^ 2 * h2' + (s * x + 1) * hsx)
    · have hsx : s * x = 1 := sub_eq_zero.mp h1
      rcases mul_eq_zero.mp h2' with h | h
      · exact hu2s2p (by linear_combination s ^ 2 * h - (s * x + 1) * hsx)
      · exact hu4s3m (by linear_combination -s * h + hsx)
    · have hx2 : x ^ 2 = u ^ 4 * s := sub_eq_zero.mp h1
      rcases mul_eq_zero.mp h2' with h | h
      · rw [hx2] at h; exact mul_ne_zero (pow_ne_zero 2 hu) hu2sp (by linear_combination h)
      · rw [sub_eq_zero.mp h] at hx2
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu) hs) hu4s3m (by linear_combination hx2)

/-- **Unconditional non-vanishing of `u_2` on `U_{3,2,1}(u, s)`** (whereas `Fam321_C` attains
`u_2 = 0` at `v ^ 4 - v ^ 2 + 1 = 0` with `u_1 = 3 / 2`). -/
theorem u321_u2_ne_zero {u s : F} (h2 : (2 : F) ≠ 0) (hv : U321Valid u s) :
    let H := ((1 + 1 / s) * 0 - 2 * (1 * (1 / s) + -u ^ 4 * s))
    H ^ 2 = 4 * (u ^ 2 * s - 1) ^ 2 * (u ^ 2 * s + 1) ^ 2 / s ^ 2 ∧ H ^ 2 ≠ 0 := by
  obtain ⟨_, hs, _, _, _, _, hu2sm, hu2sp, _, _, _, _, _, _, _⟩ := hv
  have h4 : (4 : F) ≠ 0 := by have := pow_ne_zero 2 h2; norm_num at this; exact this
  have hsq : ((1 + 1 / s) * 0 - 2 * (1 * (1 / s) + -u ^ 4 * s)) ^ 2 =
      4 * (u ^ 2 * s - 1) ^ 2 * (u ^ 2 * s + 1) ^ 2 / s ^ 2 := by field_simp [hs]; ring
  refine ⟨hsq, ?_⟩
  rw [hsq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hu2sm)) (pow_ne_zero 2 hu2sp))
    (pow_ne_zero 2 hs)

end U321Section

end ProximityGap.UnifiedCubicQuartets
