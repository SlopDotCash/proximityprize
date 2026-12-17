/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Three explaining codewords of an even line are collinear up to conjugation

Setting of the one-fold tower step (no-go map item K6). A word on `μ_n` that is pulled back from
`μ_{n/2}` along squaring is explained, at a scalar `z`, by a polynomial
`P = e(X²) + X·o(X²)` of degree `< 2κ`. On a base point `y` the agreement reads
`g_z(y) = e(y) + x·o(y)` for one square root `x` of `y`; the square root may differ from scalar to
scalar and from point to point. This is the odd-part datum that squaring destroys.

This file proves the algebraic core of the following statement. Take three scalars
`z₁, z₂, z₃` of one line with explaining polynomials `(eᵢ, oᵢ)`, and Lagrange weights `aᵢ`
(`∑ aᵢ = 0`, `∑ aᵢ zᵢ = 0`), so that `∑ aᵢ g_{zᵢ} = 0`. On every base point `y` at which all three
scalars agree (with whatever square roots) one has

  `∑ aᵢ eᵢ(y) + x₁·(a₁ o₁(y) ± a₂ o₂(y) ± a₃ o₃(y)) = 0`,  `x₁² = y`.

If this happens on more than `8κ - 4` base points, then `∑ aᵢ eᵢ = 0` and
`a₁ o₁ ± a₂ o₂ ± a₃ o₃ = 0` identically for one global choice of signs: after replacing some
`Pᵢ` by their conjugates `Pᵢ(-X)`, the three explaining polynomials are collinear.

Proof. For each of the four sign patterns the polynomial `R² - X·M_ε²` has degree at most
`2κ - 1`; the product of the four vanishes on more than `8κ - 4` points, so one factor is zero,
and `R² = X·M²` forces `R = M = 0` by parity of degrees.

The statements are pure polynomial algebra over an arbitrary field; the note
`docs/research/proximity-gap/tower-one-fold-conjugate-collinearity.md` derives the consequence for
bad scalars.
-/

open Polynomial

namespace ProximityGap.TowerInduction

variable {F : Type*} [Field F]

/-- If `R² = X·M²` then `R = 0` and `M = 0`: the two sides have degrees of different parity. -/
theorem eq_zero_of_sq_eq_X_mul_sq {R M : F[X]} (h : R ^ 2 = X * M ^ 2) : R = 0 ∧ M = 0 := by
  by_cases hM : M = 0
  · subst hM
    have h0 : R ^ 2 = 0 := by simpa using h
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h0, rfl⟩
  · exfalso
    have hR : R ≠ 0 := by
      rintro rfl
      have h0 : (X : F[X]) * M ^ 2 = 0 := by simpa using h.symm
      rcases mul_eq_zero.mp h0 with hX | hM2
      · exact X_ne_zero hX
      · exact hM (pow_eq_zero_iff (two_ne_zero) |>.mp hM2)
    have h1 := congrArg natDegree h
    rw [natDegree_pow, natDegree_X_mul (pow_ne_zero 2 hM), natDegree_pow] at h1
    omega

/-- The factor attached to one sign pattern. -/
noncomputable def signFactor (R B₁ B₂ B₃ : F[X]) (s₂ s₃ : F) : F[X] :=
  R ^ 2 - X * (B₁ + C s₂ * B₂ + C s₃ * B₃) ^ 2

theorem signFactor_eval (R B₁ B₂ B₃ : F[X]) (s₂ s₃ y : F) :
    (signFactor R B₁ B₂ B₃ s₂ s₃).eval y
      = R.eval y ^ 2 - y * (B₁.eval y + s₂ * B₂.eval y + s₃ * B₃.eval y) ^ 2 := by
  simp [signFactor]

theorem signFactor_natDegree_le {κ : ℕ} {R B₁ B₂ B₃ : F[X]}
    (hR : R.natDegree < κ) (h1 : B₁.natDegree < κ) (h2 : B₂.natDegree < κ)
    (h3 : B₃.natDegree < κ) (s₂ s₃ : F) :
    (signFactor R B₁ B₂ B₃ s₂ s₃).natDegree ≤ 2 * κ - 1 := by
  have hM : (B₁ + C s₂ * B₂ + C s₃ * B₃).natDegree ≤ κ - 1 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · omega
    · exact (natDegree_C_mul_le _ _).trans (by omega)
    · exact (natDegree_C_mul_le _ _).trans (by omega)
  unfold signFactor
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_pow_le.trans (by omega)
  · refine natDegree_mul_le.trans ?_
    have hp : ((B₁ + C s₂ * B₂ + C s₃ * B₃) ^ 2).natDegree
        ≤ 2 * (B₁ + C s₂ * B₂ + C s₃ * B₃).natDegree := natDegree_pow_le
    rw [natDegree_X]
    omega

/-- **Core.** If on more than `8κ - 4` points `y` the value `R(y)²` equals
`y·(B₁(y) ± B₂(y) ± B₃(y))²` for some signs depending on `y`, then `R = 0` and
`B₁ ± B₂ ± B₃ = 0` for one global choice of signs. -/
theorem conj_collinear_core (κ : ℕ) (R B₁ B₂ B₃ : F[X])
    (hR : R.natDegree < κ) (h1 : B₁.natDegree < κ) (h2 : B₂.natDegree < κ)
    (h3 : B₃.natDegree < κ)
    (T : Finset F) (hT : 8 * κ - 4 < T.card)
    (hval : ∀ y ∈ T, ∃ s₂ s₃ : F, (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧
        R.eval y ^ 2 = y * (B₁.eval y + s₂ * B₂.eval y + s₃ * B₃.eval y) ^ 2) :
    R = 0 ∧ ∃ s₂ s₃ : F, (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧
        B₁ + C s₂ * B₂ + C s₃ * B₃ = 0 := by
  set f := signFactor R B₁ B₂ B₃ with hf
  have hdeg : ∀ s₂ s₃ : F, (f s₂ s₃).natDegree ≤ 2 * κ - 1 :=
    fun s₂ s₃ => signFactor_natDegree_le hR h1 h2 h3 s₂ s₃
  have hprod : f 1 1 * f 1 (-1) * (f (-1) 1 * f (-1) (-1)) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    · intro y hy
      obtain ⟨s₂, s₃, hs₂, hs₃, h⟩ := hval y hy
      have hz : (f s₂ s₃).eval y = 0 := by
        rw [hf, signFactor_eval]; linear_combination h
      rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> simp [eval_mul, hz]
    · have d1 := hdeg 1 1
      have d2 := hdeg 1 (-1)
      have d3 := hdeg (-1) 1
      have d4 := hdeg (-1) (-1)
      have e1 : (f 1 1 * f 1 (-1)).natDegree ≤ (f 1 1).natDegree + (f 1 (-1)).natDegree :=
        natDegree_mul_le
      have e2 : (f (-1) 1 * f (-1) (-1)).natDegree
          ≤ (f (-1) 1).natDegree + (f (-1) (-1)).natDegree := natDegree_mul_le
      have e3 : (f 1 1 * f 1 (-1) * (f (-1) 1 * f (-1) (-1))).natDegree
          ≤ (f 1 1 * f 1 (-1)).natDegree + (f (-1) 1 * f (-1) (-1)).natDegree :=
        natDegree_mul_le
      omega
  have key : ∀ s₂ s₃ : F, f s₂ s₃ = 0 → R = 0 ∧ B₁ + C s₂ * B₂ + C s₃ * B₃ = 0 := by
    intro s₂ s₃ h0
    apply eq_zero_of_sq_eq_X_mul_sq
    have : R ^ 2 - X * (B₁ + C s₂ * B₂ + C s₃ * B₃) ^ 2 = 0 := h0
    exact sub_eq_zero.mp this
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨(key _ _ h).1, 1, 1, Or.inl rfl, Or.inl rfl, (key _ _ h).2⟩
    · exact ⟨(key _ _ h).1, 1, -1, Or.inl rfl, Or.inr rfl, (key _ _ h).2⟩
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨(key _ _ h).1, -1, 1, Or.inr rfl, Or.inl rfl, (key _ _ h).2⟩
    · exact ⟨(key _ _ h).1, -1, -1, Or.inr rfl, Or.inr rfl, (key _ _ h).2⟩

/-- **Conjugate collinearity of three explaining polynomials.** Let `(eᵢ, oᵢ)`, `i = 1, 2, 3`, be
even and odd parts of degree `< κ` and `a₁, a₂, a₃` scalars. Suppose that on more than `8κ - 4`
points `y` there are square roots `x₁, x₂, x₃` of `y` with
`∑ aᵢ (eᵢ(y) + xᵢ oᵢ(y)) = 0`. Then `∑ aᵢ eᵢ = 0` and `a₁ o₁ ± a₂ o₂ ± a₃ o₃ = 0` for one global
choice of signs. -/
theorem conj_collinear_of_sections (κ : ℕ) (e₁ e₂ e₃ o₁ o₂ o₃ : F[X]) (a₁ a₂ a₃ : F)
    (he₁ : e₁.natDegree < κ) (he₂ : e₂.natDegree < κ) (he₃ : e₃.natDegree < κ)
    (ho₁ : o₁.natDegree < κ) (ho₂ : o₂.natDegree < κ) (ho₃ : o₃.natDegree < κ)
    (T : Finset F) (hT : 8 * κ - 4 < T.card)
    (hval : ∀ y ∈ T, ∃ x₁ x₂ x₃ : F, x₁ ^ 2 = y ∧ x₂ ^ 2 = y ∧ x₃ ^ 2 = y ∧
        a₁ * (e₁.eval y + x₁ * o₁.eval y) + a₂ * (e₂.eval y + x₂ * o₂.eval y)
          + a₃ * (e₃.eval y + x₃ * o₃.eval y) = 0) :
    C a₁ * e₁ + C a₂ * e₂ + C a₃ * e₃ = 0 ∧
      ∃ s₂ s₃ : F, (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧
        C a₁ * o₁ + C s₂ * (C a₂ * o₂) + C s₃ * (C a₃ * o₃) = 0 := by
  have hC : ∀ (a : F) (p : F[X]), p.natDegree < κ → (C a * p).natDegree < κ :=
    fun a p hp => lt_of_le_of_lt (natDegree_C_mul_le _ _) hp
  have hRdeg : (C a₁ * e₁ + C a₂ * e₂ + C a₃ * e₃).natDegree < κ := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (hC _ _ he₁) (hC _ _ he₂))) (hC _ _ he₃))
  refine conj_collinear_core κ _ _ _ _ hRdeg (hC _ _ ho₁) (hC _ _ ho₂) (hC _ _ ho₃) T hT ?_
  intro y hy
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hsum⟩ := hval y hy
  have hs₂ : ∃ s : F, (s = 1 ∨ s = -1) ∧ x₂ = s * x₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx₂.trans hx₁.symm) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hs₃ : ∃ s : F, (s = 1 ∨ s = -1) ∧ x₃ = s * x₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx₃.trans hx₁.symm) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨s₂, hs₂, rfl⟩ := hs₂
  obtain ⟨s₃, hs₃, rfl⟩ := hs₃
  refine ⟨s₂, s₃, hs₂, hs₃, ?_⟩
  simp only [eval_add, eval_mul, eval_C]
  linear_combination
    (a₁ * e₁.eval y + a₂ * e₂.eval y + a₃ * e₃.eval y
      - x₁ * (a₁ * o₁.eval y + s₂ * (a₂ * o₂.eval y) + s₃ * (a₃ * o₃.eval y))) * hsum
    + (a₁ * o₁.eval y + s₂ * (a₂ * o₂.eval y) + s₃ * (a₃ * o₃.eval y)) ^ 2 * hx₁

/-- **Two-term core.** If on more than `4κ - 2` points `y` the value `R(y)²` equals
`y·(B₁(y) + B₂(y))²` or `y·(B₁(y) - B₂(y))²`, then `R = 0` and `B₁ = ∓B₂`. -/
theorem conj_pair_core (κ : ℕ) (R B₁ B₂ : F[X])
    (hR : R.natDegree < κ) (h1 : B₁.natDegree < κ) (h2 : B₂.natDegree < κ)
    (T : Finset F) (hT : 4 * κ - 2 < T.card)
    (hval : ∀ y ∈ T, R.eval y ^ 2 = y * (B₁.eval y + B₂.eval y) ^ 2 ∨
        R.eval y ^ 2 = y * (B₁.eval y - B₂.eval y) ^ 2) :
    R = 0 ∧ (B₁ + B₂ = 0 ∨ B₁ - B₂ = 0) := by
  have h0 : (0 : F[X]).natDegree < κ := by
    rw [natDegree_zero]; omega
  set f : F → F[X] := fun s => signFactor R B₁ B₂ 0 s 0 with hf
  have hdeg : ∀ s : F, (f s).natDegree ≤ 2 * κ - 1 :=
    fun s => signFactor_natDegree_le hR h1 h2 h0 s 0
  have hprod : f 1 * f (-1) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    · intro y hy
      rcases hval y hy with h | h
      · have hz : (f 1).eval y = 0 := by
          simp only [hf, signFactor_eval, eval_zero]; linear_combination h
        simp [eval_mul, hz]
      · have hz : (f (-1)).eval y = 0 := by
          simp only [hf, signFactor_eval, eval_zero]; linear_combination h
        simp [eval_mul, hz]
    · have d1 := hdeg 1
      have d2 := hdeg (-1)
      have e1 : (f 1 * f (-1)).natDegree ≤ (f 1).natDegree + (f (-1)).natDegree :=
        natDegree_mul_le
      omega
  have key : ∀ s : F, f s = 0 → R = 0 ∧ B₁ + C s * B₂ + C 0 * 0 = 0 := by
    intro s hs
    apply eq_zero_of_sq_eq_X_mul_sq
    have : R ^ 2 - X * (B₁ + C s * B₂ + C 0 * 0) ^ 2 = 0 := hs
    exact sub_eq_zero.mp this
  rcases mul_eq_zero.mp hprod with h | h
  · obtain ⟨hR0, hB⟩ := key _ h
    simp only [C_1, C_0] at hB
    exact ⟨hR0, Or.inl (by linear_combination hB)⟩
  · obtain ⟨hR0, hB⟩ := key _ h
    simp only [C_neg, C_1, C_0] at hB
    exact ⟨hR0, Or.inr (by linear_combination hB)⟩

/-- **The excess list of an even word is one conjugate pair.** Let `(e₁, o₁)`, `(e₂, o₂)` be even
and odd parts of degree `< κ`. If on more than `4κ - 2` points `y` there are square roots
`x₁, x₂` of `y` with `e₁(y) + x₁ o₁(y) = e₂(y) + x₂ o₂(y)`, then `e₁ = e₂` and `o₁ = ±o₂`: the two
polynomials `eᵢ(X²) + X oᵢ(X²)` are equal or conjugate. -/
theorem conj_unique_of_sections (κ : ℕ) (e₁ e₂ o₁ o₂ : F[X])
    (he₁ : e₁.natDegree < κ) (he₂ : e₂.natDegree < κ)
    (ho₁ : o₁.natDegree < κ) (ho₂ : o₂.natDegree < κ)
    (T : Finset F) (hT : 4 * κ - 2 < T.card)
    (hval : ∀ y ∈ T, ∃ x₁ x₂ : F, x₁ ^ 2 = y ∧ x₂ ^ 2 = y ∧
        e₁.eval y + x₁ * o₁.eval y = e₂.eval y + x₂ * o₂.eval y) :
    e₁ = e₂ ∧ (o₁ = o₂ ∨ o₁ = -o₂) := by
  have hRdeg : (e₁ - e₂).natDegree < κ :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt he₁ he₂)
  have h := conj_pair_core κ (e₁ - e₂) o₁ o₂ hRdeg ho₁ ho₂ T hT ?_
  · obtain ⟨hR, hB⟩ := h
    refine ⟨sub_eq_zero.mp hR, ?_⟩
    rcases hB with hB | hB
    · exact Or.inr (eq_neg_of_add_eq_zero_left hB)
    · exact Or.inl (sub_eq_zero.mp hB)
  · intro y hy
    obtain ⟨x₁, x₂, hx₁, hx₂, hsum⟩ := hval y hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx₂.trans hx₁.symm) with h | h
    · right
      subst h
      simp only [eval_sub]
      linear_combination
        (e₁.eval y - e₂.eval y - x₂ * (o₁.eval y - o₂.eval y)) * hsum
        + (o₁.eval y - o₂.eval y) ^ 2 * hx₂
    · left
      subst h
      simp only [eval_sub]
      linear_combination
        (e₁.eval y - e₂.eval y - x₁ * (o₁.eval y + o₂.eval y)) * hsum
        + (o₁.eval y + o₂.eval y) ^ 2 * hx₁

/-- A set `S` of points on which `e(X²) + X·o(X²)` (with `o ≠ 0` of degree `< κ`) agrees with a
word pulled back along squaring has at most `κ - 1` antipodal pairs: its image under squaring
has at least `|S| - (κ - 1)` points. -/
theorem card_add_one_le_card_image_sq_add [DecidableEq F] (h2 : (2 : F) ≠ 0) (κ : ℕ) (g : F → F)
    (e o : F[X]) (ho : o ≠ 0) (hod : o.natDegree < κ) (S : Finset F) (h0 : (0 : F) ∉ S)
    (hS : ∀ x ∈ S, e.eval (x ^ 2) + x * o.eval (x ^ 2) = g (x ^ 2)) :
    S.card + 1 ≤ (S.image (fun x => x ^ 2)).card + κ := by
  have hfib : ∀ y ∈ S.image (fun x => x ^ 2),
      (S.filter (fun x => x ^ 2 = y)).card ≤ 1 + (if o.eval y = 0 then 1 else 0) := by
    intro y hy
    by_cases hoy : o.eval y = 0
    · have hite : (if o.eval y = 0 then 1 else 0 : ℕ) = 1 := by simp [hoy]
      rw [hite]
      obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp hy
      have hxy' : x ^ 2 = y := hxy
      have hsub : S.filter (fun x' => x' ^ 2 = y) ⊆ {x, -x} := by
        intro x' hx'
        have h' : x' ^ 2 = x ^ 2 := ((Finset.mem_filter.mp hx').2).trans hxy'.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
        · simp [h]
        · simp [h]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by norm_num))
    · have hite : (if o.eval y = 0 then 1 else 0 : ℕ) = 0 := by simp [hoy]
      rw [hite, add_zero, Finset.card_le_one]
      intro a ha b hb
      obtain ⟨haS, hay⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hby⟩ := Finset.mem_filter.mp hb
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hay.trans hby.symm) with h | h
      · exact h
      · exfalso
        have h1 := hS a haS
        have h3 := hS b hbS
        rw [hay] at h1
        rw [hby] at h3
        have h4 : (2 : F) * (b * o.eval y) = 0 := by
          rw [h] at h1; linear_combination h3 - h1
        have hb0 : b ≠ 0 := fun hb0 => h0 (hb0 ▸ hbS)
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact h2 h5
        · rcases mul_eq_zero.mp h5 with h6 | h6
          · exact hb0 h6
          · exact hoy h6
  have hsum : S.card = ∑ y ∈ S.image (fun x => x ^ 2), (S.filter (fun x => x ^ 2 = y)).card :=
    Finset.card_eq_sum_card_image (fun x => x ^ 2) S
  have hroots : ((S.image (fun x => x ^ 2)).filter (fun y => o.eval y = 0)).card
      ≤ o.natDegree := by
    calc ((S.image (fun x => x ^ 2)).filter (fun y => o.eval y = 0)).card
        ≤ o.roots.toFinset.card := Finset.card_le_card (by
            intro y hy
            rw [Multiset.mem_toFinset, mem_roots ho]
            exact (Finset.mem_filter.mp hy).2)
      _ ≤ Multiset.card o.roots := Multiset.toFinset_card_le _
      _ ≤ o.natDegree := card_roots' o
  have hle : ∑ y ∈ S.image (fun x => x ^ 2), (S.filter (fun x => x ^ 2 = y)).card
      ≤ (S.image (fun x => x ^ 2)).card
        + ((S.image (fun x => x ^ 2)).filter (fun y => o.eval y = 0)).card := by
    calc ∑ y ∈ S.image (fun x => x ^ 2), (S.filter (fun x => x ^ 2 = y)).card
        ≤ ∑ y ∈ S.image (fun x => x ^ 2), (1 + (if o.eval y = 0 then 1 else 0)) :=
          Finset.sum_le_sum hfib
      _ = (S.image (fun x => x ^ 2)).card
            + ((S.image (fun x => x ^ 2)).filter (fun y => o.eval y = 0)).card := by
          rw [Finset.sum_add_distrib, Finset.card_filter]; simp
  omega

/-- **The excess list of a pulled-back word is one conjugate pair (point-set form).** Let `B` be
a base set of `h` points and `g` a word on it, read on square roots as `g(x²)`. Let
`P₁ = e₁(X²) + X·o₁(X²)` and `P₂ = e₂(X²) + X·o₂(X²)` with all parts of degree `< κ` and
`o₁, o₂ ≠ 0` agree with `g(x²)` on sets `S₁, S₂` of nonzero points over `B`, each of size at least
`t`, where `2t + 4 > h + 6κ`. Then `P₂ = P₁` or `P₂ = P₁(-X)`. -/
theorem excess_list_conj_unique [DecidableEq F] (h2 : (2 : F) ≠ 0) (κ h t : ℕ) (g : F → F)
    (e₁ e₂ o₁ o₂ : F[X])
    (he₁ : e₁.natDegree < κ) (he₂ : e₂.natDegree < κ)
    (ho₁ : o₁.natDegree < κ) (ho₂ : o₂.natDegree < κ) (hn₁ : o₁ ≠ 0) (hn₂ : o₂ ≠ 0)
    (B : Finset F) (hB : B.card = h)
    (S₁ S₂ : Finset F) (h0₁ : (0 : F) ∉ S₁) (h0₂ : (0 : F) ∉ S₂)
    (hB₁ : ∀ x ∈ S₁, x ^ 2 ∈ B) (hB₂ : ∀ x ∈ S₂, x ^ 2 ∈ B)
    (hS₁ : ∀ x ∈ S₁, e₁.eval (x ^ 2) + x * o₁.eval (x ^ 2) = g (x ^ 2))
    (hS₂ : ∀ x ∈ S₂, e₂.eval (x ^ 2) + x * o₂.eval (x ^ 2) = g (x ^ 2))
    (hc₁ : t ≤ S₁.card) (hc₂ : t ≤ S₂.card) (hband : h + 6 * κ < 2 * t + 4) :
    e₁ = e₂ ∧ (o₁ = o₂ ∨ o₁ = -o₂) := by
  have c₁ := card_add_one_le_card_image_sq_add h2 κ g e₁ o₁ hn₁ ho₁ S₁ h0₁ hS₁
  have c₂ := card_add_one_le_card_image_sq_add h2 κ g e₂ o₂ hn₂ ho₂ S₂ h0₂ hS₂
  have hsub : S₁.image (fun x => x ^ 2) ∪ S₂.image (fun x => x ^ 2) ⊆ B := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      have hxy' : x ^ 2 = y := hxy
      exact hxy' ▸ hB₁ x hx
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      have hxy' : x ^ 2 = y := hxy
      exact hxy' ▸ hB₂ x hx
  have hun := Finset.card_le_card hsub
  have hui := Finset.card_union_add_card_inter (S₁.image (fun x => x ^ 2))
    (S₂.image (fun x => x ^ 2))
  apply conj_unique_of_sections κ e₁ e₂ o₁ o₂ he₁ he₂ ho₁ ho₂
    (S₁.image (fun x => x ^ 2) ∩ S₂.image (fun x => x ^ 2)) (by omega)
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x₁, hx₁, hx₁y⟩ := Finset.mem_image.mp hy₁
  obtain ⟨x₂, hx₂, hx₂y⟩ := Finset.mem_image.mp hy₂
  have hx₁y' : x₁ ^ 2 = y := hx₁y
  have hx₂y' : x₂ ^ 2 = y := hx₂y
  refine ⟨x₁, x₂, hx₁y', hx₂y', ?_⟩
  have a := hS₁ x₁ hx₁
  have b := hS₂ x₂ hx₂
  rw [hx₁y'] at a
  rw [hx₂y'] at b
  rw [a, b]

end ProximityGap.TowerInduction

#print axioms ProximityGap.TowerInduction.excess_list_conj_unique
#print axioms ProximityGap.TowerInduction.conj_pair_core
#print axioms ProximityGap.TowerInduction.conj_unique_of_sections
-- Axiom audit: must report only `[propext, Classical.choice, Quot.sound]` (no `sorryAx`).
#print axioms ProximityGap.TowerInduction.eq_zero_of_sq_eq_X_mul_sq
#print axioms ProximityGap.TowerInduction.conj_collinear_core
#print axioms ProximityGap.TowerInduction.conj_collinear_of_sections
