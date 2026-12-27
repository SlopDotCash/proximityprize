import ArkLib.Research.ProximityGap.Frontier.ParametricCubicQuartets
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Complete Algebraic Properties of `ParametricCubicQuartets`

Companion theorem module strengthening `ParametricCubicQuartets.lean` (without modifying the
bytes of PR #5225) to prove every structural property needed for publication:

1. **Universal quadratic-pair coprimality (`isCoprime_quad_quad`)** via explicit Bézout
   certificate for the Sylvester `4×4` resultant `Res = (p₁ - p₂)² - (s₁ - s₂)(p₁s₂ - s₁p₂)`.
2. **Pairwise coprimality (`15 + 15` pairs) & squarefreeness (`6 + 6` discriminants)** of all
   six quadratic edge locators:
   - Family I: sharp condition `char F ≠ 2`, `i² = -1`, `t * (t ^ 8 - 1) ≠ 0` (i.e. `t⁴ + 1 ≠ 0`
     added to `t(t⁴ - 1) ≠ 0`).
   - Family II: sharp condition `char F ≠ 2`, `i² = -1`, `t * (t ^ 4 - 1) ≠ 0`.
3. **No triple points (`fam1_no_triple_point`, `fam2_no_triple_point`)** over every field `F`
   (including algebraic closures, giving exact `12` distinct double sites and `Q = 12 = 4D`).
4. **Exact `↔` characterization (`fam1_edge_iff`, `fam2_edge_iff`)** of all `6 + 6` pairwise
   coincidences via explicit linear-quotient factorizations `f_b - f_a = L · q`,
   `g_b - g_a = L · r` with nonzero `2×2` determinant.
5. **Exact `PGL₂` non-equivalence (`fam1_not_pgl2_equiv_fam2`):** via the Möbius-invariant
   harmonic/apolar pairing `harmonic s₁ p₁ s₂ p₂ := s₁ * s₂ - 2 * (p₁ + p₂) = 0` (`λ = -1`,
   `j = 27/4`), Family II has `harmonic (02) (13)` identically for all `t`, whereas Family I has
   zero harmonic opposite-edge pairs for all `t(t⁴ - 1) ≠ 0` (`2i(t²+1), 2(t-i), -2(t+i) ≠ 0`).
   Hence **no** fiber of Family I is `PGL₂ × S₄`-equivalent to **any** fiber of Family II.
-/

namespace ProximityGap.ParametricCubicQuartetsComplete

open Polynomial ProximityGap.ParametricCubicQuartets

section Helpers

variable {F : Type*} [Field F]

/-- Monic quadratic polynomial `X² - s X + p`. -/
noncomputable def quad (s p : F) : F[X] :=
  X ^ 2 - C s * X + C p

/-- Sylvester `4×4` resultant of `X² - s₁ X + p₁` and `X² - s₂ X + p₂`. -/
def quadRes (s₁ p₁ s₂ p₂ : F) : F :=
  (p₁ - p₂) ^ 2 - (s₁ - s₂) * (p₁ * s₂ - s₁ * p₂)

/-- Apolar / harmonic invariant of two monic quadratics (`0` iff cross-ratio `-1`, `j = 27/4`). -/
def harmonic (s₁ p₁ s₂ p₂ : F) : Prop :=
  s₁ * s₂ - 2 * (p₁ + p₂) = 0

/-- Universal Bézout certificate for two monic quadratics with nonzero resultant. -/
lemma isCoprime_quad_quad {s₁ p₁ s₂ p₂ : F} (hres : quadRes s₁ p₁ s₂ p₂ ≠ 0) :
    IsCoprime (quad s₁ p₁) (quad s₂ p₂) := by
  let u := s₂ - s₁
  let v := p₂ - p₁
  let R := quadRes s₁ p₁ s₂ p₂
  let l : F[X] := C u * X + C (v - s₁ * u)
  refine ⟨C R⁻¹ * (C (u ^ 2) - l), C R⁻¹ * l, ?_⟩
  have hid : (C (u ^ 2) - l) * quad s₁ p₁ + l * quad s₂ p₂ = C R := by
    simp only [l, quad, u, v, R, quadRes, map_sub, map_mul, map_pow]
    ring
  calc C R⁻¹ * (C (u ^ 2) - l) * quad s₁ p₁ + C R⁻¹ * l * quad s₂ p₂
      = C R⁻¹ * ((C (u ^ 2) - l) * quad s₁ p₁ + l * quad s₂ p₂) := by ring
    _ = C R⁻¹ * C R := by rw [hid]
    _ = C (R⁻¹ * R) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hres, map_one]

/-- Universal squarefreeness certificate: `disc = s² - 4p ≠ 0` implies `IsCoprime q q'`. -/
lemma isCoprime_quad_deriv {s p : F} (hd : s ^ 2 - 4 * p ≠ 0) :
    IsCoprime (quad s p) (quad s p).derivative := by
  let D := s ^ 2 - 4 * p
  have hderiv : (quad s p).derivative = 2 * X - C s := by
    simp [quad, derivative_pow]
    ring_nf
    exact map_ofNat (C : F →+* F[X]) 2
  refine ⟨C (D⁻¹ * (-4)), C D⁻¹ * (2 * X - C s), ?_⟩
  rw [hderiv]
  have hid : C (-4 : F) * quad s p + (2 * X - C s) * (2 * X - C s) = C D := by
    simp only [quad, D, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  calc C (D⁻¹ * (-4)) * quad s p + C D⁻¹ * (2 * X - C s) * (2 * X - C s)
      = C D⁻¹ * (C (-4 : F) * quad s p + (2 * X - C s) * (2 * X - C s)) := by
        simp only [map_mul]; ring
    _ = C D⁻¹ * C D := by rw [hid]
    _ = C (D⁻¹ * D) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hd, map_one]

/-- Two coprime polynomials have no common root in `F`. -/
lemma no_common_root_of_isCoprime {p q : F[X]} (h : IsCoprime p q) (x : F) :
    ¬ (p.eval x = 0 ∧ q.eval x = 0) := by
  rintro ⟨hp, hq⟩
  obtain ⟨a, b, hab⟩ := h
  have h1 := congrArg (Polynomial.eval x) hab
  simp [eval_add, eval_mul, hp, hq] at h1

/-- Exact `↔` coincidence lemma from linear-quotient factorization with nonzero `2×2` det. -/
lemma edge_iff_of_factor {f₁ f₂ g₁ g₂ L : F[X]} {c₁ d₁ c₂ d₂ : F}
    (hf : f₂ - f₁ = L * (C c₁ * X + C d₁))
    (hg : g₂ - g₁ = L * (C c₂ * X + C d₂))
    (hdet : c₁ * d₂ - c₂ * d₁ ≠ 0) (x : F) :
    (f₁.eval x = f₂.eval x ∧ g₁.eval x = g₂.eval x) ↔ L.eval x = 0 := by
  constructor
  · rintro ⟨hfx, hgx⟩
    by_contra hL
    have h1 : L.eval x * (c₁ * x + d₁) = 0 := by
      have := congrArg (Polynomial.eval x) hf
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hfx, sub_self] at this
      exact this.symm
    have h2 : L.eval x * (c₂ * x + d₂) = 0 := by
      have := congrArg (Polynomial.eval x) hg
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hgx, sub_self] at this
      exact this.symm
    have hq1 : c₁ * x + d₁ = 0 := (mul_eq_zero.mp h1).resolve_left hL
    have hq2 : c₂ * x + d₂ = 0 := (mul_eq_zero.mp h2).resolve_left hL
    exact hdet (by linear_combination c₁ * hq2 - c₂ * hq1)
  · intro hL
    have h1 : f₂.eval x - f₁.eval x = 0 := by
      have := congrArg (Polynomial.eval x) hf
      simp only [eval_sub, eval_mul, hL, zero_mul] at this
      exact this
    have h2 : g₂.eval x - g₁.eval x = 0 := by
      have := congrArg (Polynomial.eval x) hg
      simp only [eval_sub, eval_mul, hL, zero_mul] at this
      exact this
    exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm⟩

/-- Möbius invariance of the harmonic pairing `harmonic (r₁+r₂) (r₁r₂) (r₃+r₄) (r₃r₄)`. -/
theorem harmonic_mobius_iff {a b c d r₁ r₂ r₃ r₄ : F}
    (hdet : a * d - b * c ≠ 0)
    (h1 : c * r₁ + d ≠ 0) (h2 : c * r₂ + d ≠ 0)
    (h3 : c * r₃ + d ≠ 0) (h4 : c * r₄ + d ≠ 0) :
    let m := fun r => (a * r + b) / (c * r + d)
    harmonic (m r₁ + m r₂) (m r₁ * m r₂) (m r₃ + m r₄) (m r₃ * m r₄) ↔
      harmonic (r₁ + r₂) (r₁ * r₂) (r₃ + r₄) (r₃ * r₄) := by
  intro m
  have hprod : (c * r₁ + d) * (c * r₂ + d) * (c * r₃ + d) * (c * r₄ + d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  have hid :
      (m r₁ + m r₂) * (m r₃ + m r₄) - 2 * (m r₁ * m r₂ + m r₃ * m r₄) =
      (a * d - b * c) ^ 2 * ((r₁ + r₂) * (r₃ + r₄) - 2 * (r₁ * r₂ + r₃ * r₄)) /
        ((c * r₁ + d) * (c * r₂ + d) * (c * r₃ + d) * (c * r₄ + d)) := by
    have h1' : r₁ * c + d ≠ 0 := by rwa [mul_comm]
    have h2' : r₂ * c + d ≠ 0 := by rwa [mul_comm]
    have h3' : r₃ * c + d ≠ 0 := by rwa [mul_comm]
    have h4' : r₄ * c + d ≠ 0 := by rwa [mul_comm]
    simp only [m]
    field_simp [h1, h2, h3, h4, h1', h2', h3', h4']
    ring
  unfold harmonic
  rw [hid, div_eq_zero_iff]
  simp only [hprod, or_false, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, hdet, false_or]

private lemma ired {i : F} (hi : i ^ 2 = -1) :
    i ^ 2 = -1 ∧ i ^ 3 = -i ∧ i ^ 4 = 1 := by
  refine ⟨hi, ?_, ?_⟩
  · calc i ^ 3 = i * i ^ 2 := by ring
      _ = i * (-1) := by rw [hi]
      _ = -i := by ring
  · calc i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hi]
      _ = 1 := by ring

private lemma cired {i : F} (hi : i ^ 2 = -1) :
    (C i : F[X]) ^ 2 = -1 ∧ (C i : F[X]) ^ 3 = -C i := by
  obtain ⟨hi2, hi3, _⟩ := ired hi
  exact ⟨by rw [← map_pow, hi2, map_neg, map_one], by rw [← map_pow, hi3, map_neg]⟩

private lemma nz_of_eq {x y : F} (h : x = y) (hy : y ≠ 0) : x ≠ 0 := h ▸ hy

private lemma factor_t8 {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 8 - 1) ≠ 0) :
    t ≠ 0 ∧ (1 - t ^ 2) ≠ 0 ∧ (t ^ 2 - 1) ≠ 0 ∧ (t + 1) ≠ 0 ∧ (t ^ 2 + 1) ≠ 0 ∧
    (t ^ 4 + 1) ≠ 0 ∧ (i - t) ≠ 0 ∧ (t - i) ≠ 0 ∧ (i + t) ≠ 0 ∧
    (1 + i) ≠ 0 ∧ (1 - i) ≠ 0 ∧ i ≠ 0 ∧ (2 : F) ≠ 0 ∧ (4 : F) ≠ 0 ∧ (8 : F) ≠ 0 := by
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht8 : t ^ 8 - 1 ≠ 0 := fun h => ht (by simp [h])
  have ht4m1 : t ^ 4 - 1 ≠ 0 := fun h => ht8 (by linear_combination (t ^ 4 + 1) * h)
  have ht4p1 : t ^ 4 + 1 ≠ 0 := fun h => ht8 (by linear_combination (t ^ 4 - 1) * h)
  have h1t2 : 1 - t ^ 2 ≠ 0 := fun h => ht4m1 (by linear_combination -(1 + t ^ 2) * h)
  have ht2m1 : t ^ 2 - 1 ≠ 0 := fun h => h1t2 (by linear_combination -h)
  have htp1 : t + 1 ≠ 0 := fun h => ht2m1 (by linear_combination (t - 1) * h)
  have ht2p1 : t ^ 2 + 1 ≠ 0 := fun h => ht4m1 (by linear_combination (t ^ 2 - 1) * h)
  have himt : i - t ≠ 0 := fun h => ht2p1 (by linear_combination -(i + t) * h + hi)
  have htmi : t - i ≠ 0 := fun h => himt (by linear_combination -h)
  have hipt : i + t ≠ 0 := fun h => ht2p1 (by linear_combination -(i - t) * h + hi)
  have h1pi : 1 + i ≠ 0 := fun h => h2 (by linear_combination (1 - i) * h + hi)
  have h1mi : 1 - i ≠ 0 := fun h => h2 (by linear_combination (1 + i) * h + hi)
  have hi0 : i ≠ 0 := fun h => one_ne_zero (by linear_combination hi - i * h)
  have h4 : (4 : F) ≠ 0 := by
    have := pow_ne_zero 2 h2; norm_num at this; exact this
  have h8 : (8 : F) ≠ 0 := by
    have := pow_ne_zero 3 h2; norm_num at this; exact this
  exact ⟨ht0, h1t2, ht2m1, htp1, ht2p1, ht4p1, himt, htmi, hipt, h1pi, h1mi, hi0, h2, h4, h8⟩

private lemma factor_t4 {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) :
    t ≠ 0 ∧ (1 - t ^ 2) ≠ 0 ∧ (t - 1) ≠ 0 ∧ (t + 1) ≠ 0 ∧ (t ^ 2 + 1) ≠ 0 ∧
    (i - t) ≠ 0 ∧ (t - i) ≠ 0 ∧ (i + t) ≠ 0 ∧
    (1 + i) ≠ 0 ∧ (1 - i) ≠ 0 ∧ i ≠ 0 ∧ (2 : F) ≠ 0 ∧ (4 : F) ≠ 0 := by
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht4 : t ^ 4 - 1 ≠ 0 := fun h => ht (by simp [h])
  have h1t2 : 1 - t ^ 2 ≠ 0 := fun h => ht4 (by linear_combination -(1 + t ^ 2) * h)
  have htm1 : t - 1 ≠ 0 := fun h => h1t2 (by linear_combination -(t + 1) * h)
  have htp1 : t + 1 ≠ 0 := fun h => h1t2 (by linear_combination -(t - 1) * h)
  have ht2p1 : t ^ 2 + 1 ≠ 0 := fun h => ht4 (by linear_combination (t ^ 2 - 1) * h)
  have himt : i - t ≠ 0 := fun h => ht2p1 (by linear_combination -(i + t) * h + hi)
  have htmi : t - i ≠ 0 := fun h => himt (by linear_combination -h)
  have hipt : i + t ≠ 0 := fun h => ht2p1 (by linear_combination -(i - t) * h + hi)
  have h1pi : 1 + i ≠ 0 := fun h => h2 (by linear_combination (1 - i) * h + hi)
  have h1mi : 1 - i ≠ 0 := fun h => h2 (by linear_combination (1 + i) * h + hi)
  have hi0 : i ≠ 0 := fun h => one_ne_zero (by linear_combination hi - i * h)
  have h4 : (4 : F) ≠ 0 := by
    have := pow_ne_zero 2 h2; norm_num at this; exact this
  exact ⟨ht0, h1t2, htm1, htp1, ht2p1, himt, htmi, hipt, h1pi, h1mi, hi0, h2, h4⟩

end Helpers

section Locators

variable {F : Type*} [Field F]

/-- `(s, p)` coefficients of the 6 monic quadratic edge locators of Family I
    in the order `01, 02, 03, 12, 13, 23`. -/
def fam1SP (i t : F) : Fin 6 → F × F
  | 0 => ((i - 1) * t, -i * t ^ 2)
  | 1 => (0, -t)
  | 2 => (1 + i, i)
  | 3 => (0, t)
  | 4 => (-1 - i, i)
  | 5 => (0, -i)

/-- `(s, p)` coefficients of the 6 monic quadratic edge locators of Family II
    in the order `01, 02, 03, 12, 13, 23`. -/
def fam2SP (i t : F) : Fin 6 → F × F
  | 0 => (0, i * t)
  | 1 => (1 + t, t)
  | 2 => (i * (1 + t), -t)
  | 3 => (0, -i * t)
  | 4 => (0, -t)
  | 5 => (-i * (1 + t), -t)

/-- Monic quadratic locator for Family I edge `e ∈ {01, 02, 03, 12, 13, 23}`. -/
noncomputable def fam1Loc (i t : F) (e : Fin 6) : F[X] :=
  quad (fam1SP i t e).1 (fam1SP i t e).2

/-- Monic quadratic locator for Family II edge `e ∈ {01, 02, 03, 12, 13, 23}`. -/
noncomputable def fam2Loc (i t : F) (e : Fin 6) : F[X] :=
  quad (fam2SP i t e).1 (fam2SP i t e).2

/-- **Family I pairwise coprimality** under the sharp condition `t * (t ^ 8 - 1) ≠ 0`. -/
theorem fam1_locators_pairwise_coprime {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 8 - 1) ≠ 0) :
    ∀ a b : Fin 6, a ≠ b → IsCoprime (fam1Loc i t a) (fam1Loc i t b) := by
  obtain ⟨ht0, h1t2, ht2m1, _, _, ht4p1, _, htmi, hipt, _, _, _, _, h4, h8⟩ :=
    factor_t8 hi h2 ht
  obtain ⟨hi2, hi3, _⟩ := ired hi
  have hsymm : ∀ a b : Fin 6, a.val < b.val → IsCoprime (fam1Loc i t a) (fam1Loc i t b) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hlt
    dsimp only at hlt
    apply isCoprime_quad_quad
    interval_cases a <;> interval_cases b <;> try omega
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (pow_ne_zero 2 ht0) h1t2)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (mul_ne_zero (neg_ne_zero.mpr ht2m1) (pow_ne_zero 2 hipt))
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (pow_ne_zero 2 ht0) h1t2)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (mul_ne_zero (neg_ne_zero.mpr ht2m1) (pow_ne_zero 2 htmi))
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (neg_ne_zero.mpr ht4p1)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2]; ring) ht2m1
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring)
        (mul_ne_zero h4 (pow_ne_zero 2 ht0))
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2]; ring) ht2m1
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf)
        (pow_ne_zero 2 htmi)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2]; ring) ht2m1
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (neg_ne_zero.mpr h8)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (neg_ne_zero.mpr h2)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2]; ring) ht2m1
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf)
        (pow_ne_zero 2 hipt)
    · exact nz_of_eq (by simp only [fam1SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (neg_ne_zero.mpr h2)
  intro a b hab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hsymm a b h
  · exact (hsymm b a h).symm

/-- **Family II pairwise coprimality** under the sharp condition `t * (t ^ 4 - 1) ≠ 0`. -/
theorem fam2_locators_pairwise_coprime {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) :
    ∀ a b : Fin 6, a ≠ b → IsCoprime (fam2Loc i t a) (fam2Loc i t b) := by
  obtain ⟨ht0, _, htm1, htp1, ht2p1, _, _, _, _, _, hi0, _, h4⟩ := factor_t4 hi h2 ht
  obtain ⟨hi2, hi3, _⟩ := ired hi
  have hsymm : ∀ a b : Fin 6, a.val < b.val → IsCoprime (fam2Loc i t a) (fam2Loc i t b) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hlt
    dsimp only at hlt
    apply isCoprime_quad_quad
    interval_cases a <;> interval_cases b <;> try omega
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero hi0 ht0) ht2p1)
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hi0 ht0) ht2p1))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero 2 ht0))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero h2 hi0) (pow_ne_zero 2 ht0))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hi0 ht0) ht2p1))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) ht0) ht2p1)
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hi0 ht0) ht2p1))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring)
        (mul_ne_zero (neg_ne_zero.mpr ht0) (pow_ne_zero 2 htm1))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) ht0) ht2p1)
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (mul_ne_zero (mul_ne_zero hi0 ht0) ht2p1)
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero ht0 (pow_ne_zero 2 htp1))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero h4 ht0) (pow_ne_zero 2 htp1))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 hi0) (pow_ne_zero 2 ht0)))
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2, hi3]; ring)
        (mul_ne_zero (mul_ne_zero hi0 ht0) ht2p1)
    · exact nz_of_eq (by simp only [fam2SP, quadRes]; ring_nf; simp only [hi2]; ring)
        (mul_ne_zero ht0 (pow_ne_zero 2 htp1))
  intro a b hab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hsymm a b h
  · exact (hsymm b a h).symm

/-- **Family I squarefreeness** (every quadratic locator has nonzero discriminant). -/
theorem fam1_locators_squarefree {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) :
    ∀ e : Fin 6, IsCoprime (fam1Loc i t e) (fam1Loc i t e).derivative := by
  obtain ⟨ht0, _, _, _, _, _, _, _, _, _, hi0, _, h4⟩ := factor_t4 hi h2 ht
  intro e
  apply isCoprime_quad_deriv
  fin_cases e <;> simp only [fam1SP]
  · rw [show ((i - 1) * t) ^ 2 - 4 * (-i * t ^ 2) = 2 * i * t ^ 2 by
      linear_combination t ^ 2 * hi]
    exact mul_ne_zero (mul_ne_zero h2 hi0) (pow_ne_zero 2 ht0)
  · rw [show (0 : F) ^ 2 - 4 * -t = 4 * t by ring]; exact mul_ne_zero h4 ht0
  · rw [show (1 + i) ^ 2 - 4 * i = -2 * i by linear_combination hi]
    exact mul_ne_zero (neg_ne_zero.mpr h2) hi0
  · rw [show (0 : F) ^ 2 - 4 * t = -4 * t by ring]
    exact mul_ne_zero (neg_ne_zero.mpr h4) ht0
  · rw [show (-1 - i) ^ 2 - 4 * i = -2 * i by linear_combination hi]
    exact mul_ne_zero (neg_ne_zero.mpr h2) hi0
  · rw [show (0 : F) ^ 2 - 4 * -i = 4 * i by ring]; exact mul_ne_zero h4 hi0

/-- **Family II squarefreeness** (every quadratic locator has nonzero discriminant). -/
theorem fam2_locators_squarefree {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) :
    ∀ e : Fin 6, IsCoprime (fam2Loc i t e) (fam2Loc i t e).derivative := by
  obtain ⟨ht0, _, htm1, _, _, _, _, _, _, _, hi0, _, h4⟩ := factor_t4 hi h2 ht
  intro e
  apply isCoprime_quad_deriv
  fin_cases e <;> simp only [fam2SP]
  · rw [show (0 : F) ^ 2 - 4 * (i * t) = -4 * i * t by ring]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) hi0) ht0
  · rw [show (1 + t) ^ 2 - 4 * t = (t - 1) ^ 2 by ring]; exact pow_ne_zero 2 htm1
  · rw [show (i * (1 + t)) ^ 2 - 4 * -t = -(t - 1) ^ 2 by linear_combination (1 + t) ^ 2 * hi]
    exact neg_ne_zero.mpr (pow_ne_zero 2 htm1)
  · rw [show (0 : F) ^ 2 - 4 * (-i * t) = 4 * i * t by ring]
    exact mul_ne_zero (mul_ne_zero h4 hi0) ht0
  · rw [show (0 : F) ^ 2 - 4 * -t = 4 * t by ring]; exact mul_ne_zero h4 ht0
  · rw [show (-i * (1 + t)) ^ 2 - 4 * -t = -(t - 1) ^ 2 by linear_combination (1 + t) ^ 2 * hi]
    exact neg_ne_zero.mpr (pow_ne_zero 2 htm1)

/-- **No triple points in Family I** over any field `F` with `t(t⁸ - 1) ≠ 0`. -/
theorem fam1_no_triple_point {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 8 - 1) ≠ 0) (a b : Fin 6) (hab : a ≠ b) (x : F) :
    ¬ ((fam1Loc i t a).eval x = 0 ∧ (fam1Loc i t b).eval x = 0) :=
  no_common_root_of_isCoprime (fam1_locators_pairwise_coprime hi h2 ht a b hab) x

/-- **No triple points in Family II** over any field `F` with `t(t⁴ - 1) ≠ 0`. -/
theorem fam2_no_triple_point {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) (a b : Fin 6) (hab : a ≠ b) (x : F) :
    ¬ ((fam2Loc i t a).eval x = 0 ∧ (fam2Loc i t b).eval x = 0) :=
  no_common_root_of_isCoprime (fam2_locators_pairwise_coprime hi h2 ht a b hab) x

/-- **Exact `↔` characterization of all 6 Family I edges** (no extraneous coincidences). -/
theorem fam1_edge_iff {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) (x : F) :
    let f := fam1F i t
    let g := fam1G i t
    (((f 0).eval x = (f 1).eval x ∧ (g 0).eval x = (g 1).eval x) ↔ (fam1Loc i t 0).eval x = 0) ∧
    (((f 0).eval x = (f 2).eval x ∧ (g 0).eval x = (g 2).eval x) ↔ (fam1Loc i t 1).eval x = 0) ∧
    (((f 0).eval x = (f 3).eval x ∧ (g 0).eval x = (g 3).eval x) ↔ (fam1Loc i t 2).eval x = 0) ∧
    (((f 1).eval x = (f 2).eval x ∧ (g 1).eval x = (g 2).eval x) ↔ (fam1Loc i t 3).eval x = 0) ∧
    (((f 1).eval x = (f 3).eval x ∧ (g 1).eval x = (g 3).eval x) ↔ (fam1Loc i t 4).eval x = 0) ∧
    (((f 2).eval x = (f 3).eval x ∧ (g 2).eval x = (g 3).eval x) ↔ (fam1Loc i t 5).eval x = 0) := by
  intro f g
  obtain ⟨_, h1t2, _, _, _, himt, _, hipt, _, _, _, _, h4⟩ := factor_t4 hi h2 ht
  obtain ⟨hi2, _, _⟩ := ired hi
  obtain ⟨hCi2, hCi3⟩ := cired hi
  have h8 : (8 : F) ≠ 0 := mul_ne_zero h2 h4 |> fun h => by norm_num at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine edge_iff_of_factor
      (c₁ := 4 * i) (d₁ := -2 + 2 * i - 2 * (1 + i) * t)
      (c₂ := 2 * (1 + i + (1 - i) * t)) (d₂ := 4 * i) ?_ ?_ ?_ x
    · simp only [f, fam1F, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring_nf
    · simp only [g, fam1G, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring_nf
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring) (mul_ne_zero (neg_ne_zero.mpr h8) h1t2)
  · refine edge_iff_of_factor
      (c₁ := 0) (d₁ := (1 - t ^ 2) * (i - 1))
      (c₂ := -(1 - t ^ 2) * (1 + i)) (d₂ := (1 - t ^ 2) * (2 * i)) ?_ ?_ ?_ x
    · simp only [f, fam1F, fam1Loc, fam1SP, quad, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero]
      ring
    · simp only [g, fam1G, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h1t2))
  · refine edge_iff_of_factor
      (c₁ := (1 - t ^ 2) * (i - t)) (d₁ := (1 - t ^ 2) * (i - t) * (1 + i))
      (c₂ := 0) (d₂ := (1 - t ^ 2) * (i - t)) ?_ ?_ ?_ x
    · simp only [f, fam1F, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_pow, map_one]
      ring
    · simp only [g, fam1G, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_pow, map_one,
        map_zero]
      ring
    · exact nz_of_eq (by ring) (mul_ne_zero (pow_ne_zero 2 h1t2) (pow_ne_zero 2 himt))
  · refine edge_iff_of_factor
      (c₁ := -4 * i) (d₁ := (1 - i) - 2 * (1 + i) * t + (1 - i) * t ^ 2)
      (c₂ := (-3 - 3 * i) + (-2 + 2 * i) * t + (1 + i) * t ^ 2)
      (d₂ := -2 * i - 4 * t + 2 * i * t ^ 2) ?_ ?_ ?_ x
    · simp only [f, fam1F, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · simp only [g, fam1G, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (neg_ne_zero.mpr h2) (pow_ne_zero 2 h1t2))
  · refine edge_iff_of_factor
      (c₁ := -3 * i - t - i * t ^ 2 + t ^ 3)
      (d₁ := (-1 + i) + (-1 - i) * t + (-1 + i) * t ^ 2 + (-1 - i) * t ^ 3)
      (c₂ := (-2 - 2 * i) + (-2 + 2 * i) * t)
      (d₂ := i - t + 3 * i * t ^ 2 + t ^ 3) ?_ ?_ ?_ x
    · simp only [f, fam1F, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring_nf; simp only [hCi2, hCi3]; ring
    · simp only [g, fam1G, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (pow_ne_zero 2 h1t2) (pow_ne_zero 2 hipt))
  · refine edge_iff_of_factor
      (c₁ := (1 - t ^ 2) * (i - t)) (d₁ := (1 - t ^ 2) * (1 - i))
      (c₂ := (1 - t ^ 2) * (1 + i)) (d₂ := -(1 - t ^ 2) * (i + t)) ?_ ?_ ?_ x
    · simp only [f, fam1F, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero]
      ring_nf; simp only [hCi2, hCi3]; ring
    · simp only [g, fam1G, fam1Loc, fam1SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf
    · exact nz_of_eq (by ring_nf) (neg_ne_zero.mpr (pow_ne_zero 3 h1t2))

/-- **Exact `↔` characterization of all 6 Family II edges** (no extraneous coincidences). -/
theorem fam2_edge_iff {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) (x : F) :
    let f := fam2F i t
    let g := fam2G i t
    (((f 0).eval x = (f 1).eval x ∧ (g 0).eval x = (g 1).eval x) ↔ (fam2Loc i t 0).eval x = 0) ∧
    (((f 0).eval x = (f 2).eval x ∧ (g 0).eval x = (g 2).eval x) ↔ (fam2Loc i t 1).eval x = 0) ∧
    (((f 0).eval x = (f 3).eval x ∧ (g 0).eval x = (g 3).eval x) ↔ (fam2Loc i t 2).eval x = 0) ∧
    (((f 1).eval x = (f 2).eval x ∧ (g 1).eval x = (g 2).eval x) ↔ (fam2Loc i t 3).eval x = 0) ∧
    (((f 1).eval x = (f 3).eval x ∧ (g 1).eval x = (g 3).eval x) ↔ (fam2Loc i t 4).eval x = 0) ∧
    (((f 2).eval x = (f 3).eval x ∧ (g 2).eval x = (g 3).eval x) ↔ (fam2Loc i t 5).eval x = 0) := by
  intro f g
  obtain ⟨ht0, _, _, htp1, ht2p1, _, _, _, h1pi, h1mi, _, _, h4⟩ := factor_t4 hi h2 ht
  obtain ⟨hi2, _, _⟩ := ired hi
  obtain ⟨hCi2, hCi3⟩ := cired hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine edge_iff_of_factor
      (c₁ := 0) (d₁ := (t + 1) * (t ^ 2 + 1))
      (c₂ := -(1 + i) * (t + 1) * (t ^ 2 + 1)) (d₂ := 0) ?_ ?_ ?_ x
    · simp only [f, fam2F, fam2Loc, fam2SP, quad, map_add, map_mul, map_pow, map_one, map_zero]
      ring
    · simp only [g, fam2G, fam2Loc, fam2SP, quad, map_add, map_mul, map_neg, map_pow, map_one,
        map_zero]
      ring
    · exact nz_of_eq (by ring)
        (mul_ne_zero (mul_ne_zero h1pi (pow_ne_zero 2 htp1)) (pow_ne_zero 2 ht2p1))
  · refine edge_iff_of_factor
      (c₁ := -2 * (t + 1) ^ 2) (d₁ := -2 * (1 + i) * t * (t + 1))
      (c₂ := 4 * i * t * (t + 1)) (d₂ := -2 * (1 - i) * t * (t + 1) ^ 2) ?_ ?_ ?_ x
    · simp only [f, fam2F, fam2Loc, fam2SP, quad, map_add, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring
    · simp only [g, fam2G, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h1mi) ht0)
          (pow_ne_zero 2 htp1)) ht2p1)
  · refine edge_iff_of_factor
      (c₁ := (i - 1) * (t ^ 2 + 1)) (d₁ := 0)
      (c₂ := 0) (d₂ := 2 * t * (t ^ 2 + 1)) ?_ ?_ ?_ x
    · simp only [f, fam2F, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero]
      ring_nf; simp only [hCi2, hCi3]; ring
    · simp only [g, fam2G, fam2Loc, fam2SP, quad, map_add, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · exact nz_of_eq (by ring)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) h1mi) ht0)
          (pow_ne_zero 2 ht2p1))
  · refine edge_iff_of_factor
      (c₁ := -2 * (t + 1) ^ 2) (d₁ := 1 + (3 - 2 * i) * t + (3 - 2 * i) * t ^ 2 + t ^ 3)
      (c₂ := (1 + i) + (1 + 5 * i) * t + (1 + 5 * i) * t ^ 2 + (1 + i) * t ^ 3)
      (d₂ := -2 * (1 + i) * t * (t + 1) ^ 2) ?_ ?_ ?_ x
    · simp only [f, fam2F, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · simp only [g, fam2G, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1pi) (pow_ne_zero 2 htp1))
          (pow_ne_zero 2 ht2p1))
  · refine edge_iff_of_factor
      (c₁ := (i - 1) * (t ^ 2 + 1)) (d₁ := i * (t + 1) * (t ^ 2 + 1))
      (c₂ := (1 + i) * (t + 1) * (t ^ 2 + 1)) (d₂ := 2 * t * (t ^ 2 + 1)) ?_ ?_ ?_ x
    · simp only [f, fam2F, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_zero]
      ring_nf; simp only [hCi2, hCi3]; ring
    · simp only [g, fam2G, fam2Loc, fam2SP, quad, map_add, map_mul, map_neg,
        map_pow, map_one, map_zero, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero h1mi (pow_ne_zero 3 ht2p1))
  · refine edge_iff_of_factor
      (c₁ := (1 + i) + 4 * t + (1 + i) * t ^ 2) (d₁ := -2 * (1 + i) * t * (t + 1))
      (c₂ := -4 * i * t * (t + 1)) (d₂ := 2 * i * t + (-4 + 4 * i) * t ^ 2 + 2 * i * t ^ 3)
      ?_ ?_ ?_ x
    · simp only [f, fam2F, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring_nf; simp only [hCi2, hCi3]; ring
    · simp only [g, fam2G, fam2Loc, fam2SP, quad, map_add, map_sub, map_mul, map_neg,
        map_pow, map_one, map_ofNat]
      ring_nf; simp only [hCi2]; ring
    · exact nz_of_eq (by ring_nf; simp only [hi2]; ring)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) h1mi) ht0)
          (pow_ne_zero 2 ht2p1))

/-- **Family II has a harmonic opposite-edge pair `(02 | 13)` identically for all `t`.** -/
theorem fam2_has_harmonic_opp_pair (i t : F) :
    harmonic (fam2SP i t 1).1 (fam2SP i t 1).2 (fam2SP i t 4).1 (fam2SP i t 4).2 := by
  simp only [fam2SP, harmonic]
  ring

/-- **Family I has zero harmonic opposite-edge pairs** for all `t * (t ^ 4 - 1) ≠ 0`. -/
theorem fam1_no_harmonic_opp_pair {i t : F} (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    (ht : t * (t ^ 4 - 1) ≠ 0) :
    ¬ harmonic (fam1SP i t 0).1 (fam1SP i t 0).2 (fam1SP i t 5).1 (fam1SP i t 5).2 ∧
    ¬ harmonic (fam1SP i t 1).1 (fam1SP i t 1).2 (fam1SP i t 4).1 (fam1SP i t 4).2 ∧
    ¬ harmonic (fam1SP i t 2).1 (fam1SP i t 2).2 (fam1SP i t 3).1 (fam1SP i t 3).2 := by
  obtain ⟨_, _, _, _, ht2p1, _, htmi, hipt, _, _, hi0, _, _⟩ := factor_t4 hi h2 ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [fam1SP, harmonic]
    rw [show (i - 1) * t * 0 - 2 * (-i * t ^ 2 + -i) = 2 * i * (t ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero h2 hi0) ht2p1
  · simp only [fam1SP, harmonic]
    rw [show (0 : F) * (-1 - i) - 2 * (-t + i) = 2 * (t - i) by ring]
    exact mul_ne_zero h2 htmi
  · simp only [fam1SP, harmonic]
    rw [show (1 + i) * 0 - 2 * (i + t) = -2 * (i + t) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr h2) hipt

/-- **`Fam1(t₁) ≇ Fam2(t₂)` under `PGL₂(F) × S₄` for ALL admissible fibers `(t₁, t₂)`!**
No Möbius map `φ(r) = (a r + b) / (c r + d)` (`a d - b c ≠ 0`) carries any opposite-edge pair
of `Fam1(t₁)` to `Fam2(t₂)`'s harmonic opposite-edge pair `(02 | 13)`. -/
theorem fam1_not_pgl2_equiv_fam2 {i t₁ t₂ a b c d r₁ r₂ r₃ r₄ : F}
    (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) (ht₁ : t₁ * (t₁ ^ 4 - 1) ≠ 0)
    (hdet : a * d - b * c ≠ 0)
    (h1 : c * r₁ + d ≠ 0) (h2r : c * r₂ + d ≠ 0)
    (h3 : c * r₃ + d ≠ 0) (h4 : c * r₄ + d ≠ 0)
    (hopp : ((r₁ + r₂ = (fam1SP i t₁ 0).1 ∧ r₁ * r₂ = (fam1SP i t₁ 0).2 ∧
              r₃ + r₄ = (fam1SP i t₁ 5).1 ∧ r₃ * r₄ = (fam1SP i t₁ 5).2) ∨
             (r₁ + r₂ = (fam1SP i t₁ 1).1 ∧ r₁ * r₂ = (fam1SP i t₁ 1).2 ∧
              r₃ + r₄ = (fam1SP i t₁ 4).1 ∧ r₃ * r₄ = (fam1SP i t₁ 4).2) ∨
             (r₁ + r₂ = (fam1SP i t₁ 2).1 ∧ r₁ * r₂ = (fam1SP i t₁ 2).2 ∧
              r₃ + r₄ = (fam1SP i t₁ 3).1 ∧ r₃ * r₄ = (fam1SP i t₁ 3).2))) :
    let m := fun r => (a * r + b) / (c * r + d)
    ¬ (m r₁ + m r₂ = (fam2SP i t₂ 1).1 ∧ m r₁ * m r₂ = (fam2SP i t₂ 1).2 ∧
       m r₃ + m r₄ = (fam2SP i t₂ 4).1 ∧ m r₃ * m r₄ = (fam2SP i t₂ 4).2) := by
  intro m ⟨hs1, hp1, hs2, hp2⟩
  have hharm2 : harmonic (m r₁ + m r₂) (m r₁ * m r₂) (m r₃ + m r₄) (m r₃ * m r₄) := by
    rw [hs1, hp1, hs2, hp2]
    exact fam2_has_harmonic_opp_pair i t₂
  have hharm1 := (harmonic_mobius_iff hdet h1 h2r h3 h4).mp hharm2
  obtain ⟨hn0, hn1, hn2⟩ := fam1_no_harmonic_opp_pair hi h2 ht₁
  rcases hopp with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · exact hn0 (by rwa [a1, a2, a3, a4] at hharm1)
  · exact hn1 (by rwa [a1, a2, a3, a4] at hharm1)
  · exact hn2 (by rwa [a1, a2, a3, a4] at hharm1)

end Locators

#print axioms ProximityGap.ParametricCubicQuartetsComplete.isCoprime_quad_quad
#print axioms ProximityGap.ParametricCubicQuartetsComplete.isCoprime_quad_deriv
#print axioms ProximityGap.ParametricCubicQuartetsComplete.harmonic_mobius_iff
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam1_locators_pairwise_coprime
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam2_locators_pairwise_coprime
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam1_locators_squarefree
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam2_locators_squarefree
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam1_no_triple_point
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam2_no_triple_point
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam1_edge_iff
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam2_edge_iff
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam2_has_harmonic_opp_pair
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam1_no_harmonic_opp_pair
#print axioms ProximityGap.ParametricCubicQuartetsComplete.fam1_not_pgl2_equiv_fam2

end ProximityGap.ParametricCubicQuartetsComplete
