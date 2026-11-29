/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.DrdosDiscriminantBarrier
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-!
# Stage-3 Riccati ODE Cross-Ratio Rigidity (`d_A = 0, d_B = 2`)

This module formalizes the nonlinear Stage-3 companion to
`DrdosDiscriminantBarrier.wronskian_linear_ode_list_cap`, proving cross-ratio rigidity for
polynomial lists all of whose members solve one common Riccati differential equation
$$A(X)\, P'(X) + B_2(X)\, P(X)^2 + B_1(X)\, P(X) + B_0(X) = 0 \qquad (A \ne 0)$$
over ANY field `K` of characteristic `0` or `> 2 d` (including `𝔽_{P₁}`, `𝔽_{P₂}`,
`AlgebraicClosure 𝔽_{P₁}`, and `AlgebraicClosure 𝔽_{P₂}`) and ANY injective domain `dom : I ↪ K`.

**Scope.** Every list bound in this file has the hypothesis `hODE`: all members of the list solve
one common Riccati equation. Nothing here shows that the codewords in a Hamming ball satisfy such
an equation, so these theorems do not bound the list size of a Reed–Solomon code and do not change
any benchmark value. The condition `3 * d < t` is beyond the Johnson agreement `√(n d)` only when
`9 d < n`, which among the four prize rates happens only at rate `1/16`.

Any three distinct polynomials solve some common Riccati equation with `A ≠ 0` (solve the
`3 × 3` Vandermonde system in `P², P, 1` over `K(X)` and clear denominators), so `hODE` is a
real restriction only from the fourth list member on, where it forces a constant cross-ratio.

## Main results (all statements below are kernel-checked)

1. **Characteristic-Free Cross-Ratio Wronskian Identity (`riccati_cross_ratio_wronskian_zero`)**:
   Over ANY commutative ring `R`, for any four Riccati solutions `P₁, P₂, P₃, P₄ : R[X]`, putting
   `N = (P₄ - P₁) * (P₃ - P₂)` and `D = (P₄ - P₂) * (P₃ - P₁)` yields
   `A * (N' * D - N * D') = 0` identically.
2. **Constant Cross-Ratio (`riccati_cross_ratio_const`)**:
   Under `char K = 0 ∨ 2 * d < char K` and `A ≠ 0`, any three pairwise distinct degree-`≤ d`
   Riccati solutions `P₁, P₂, P₃` rigidly pin every other solution `P ≠ P₂` to a constant
   cross-ratio `c : K` via `(P - P₁) * (P₃ - P₂) = C c * ((P - P₂) * (P₃ - P₁))`
   (invoking `DrdosDiscriminantBarrier.wronskian_eq_zero_implies_scalar_mul`).
3. **Off-Collision Fiber Uniqueness & Global Cap (`riccati_fiber_le_one_off_collisions`,
   `riccati_ode_list_cap`)**:
   All pairwise collisions of any Riccati solution list `S` are confined to the fixed set
   `C₁₂₃ = {P₁ = P₂} ∪ {P₁ = P₃} ∪ {P₂ = P₃}` of cardinality `≤ 3 d`. Double-counting off `C₁₂₃`
   proves, for every agreement threshold `3 d < t` and every list satisfying `hODE`:
   $$|S| \cdot (t - 3 d) \;\le\; |I| - 3 d \quad \Longrightarrow \quad
   |S| \;\le\; \left\lfloor \frac{|I| - 3 d}{t - 3 d} \right\rfloor.$$
4. **Rate-`1/16` Riccati caps (`production_sixteenth_riccati_cap`,
   `production_sixteenth_riccati_table`, `first_prime_sixteenth_riccati_J1`,
   `second_prime_sixteenth_riccati_J1`)**:
   At `n = 2³⁰`, `d = 2²⁶ - 1 = 67,108,863` (`3 d = 201,326,589`), any list whose members all
   solve one Riccati ODE has size:
   - **`≤ 13`** at `J + 1` (`e = 805,306,371`),
   - **`≤ 15`** at `+10M` (`e = 815,306,371`),
   - **`≤ 18`** at `+20M` (`e = 825,306,371`),
   - **`≤ 39`** at `+45M` (`e = 850,306,371`),
   - **`≤ 218,103,808`** (below `B₁ = 2³⁰`) at `e = 872,415,231` (`t = 3 d + 4`).
   These caps apply only to lists satisfying `hODE`; they are not list-size bounds for
   `ReedSolomon.code`.
-/

set_option autoImplicit false

open Finset Polynomial
open ArkLib.ProximityGap.Frontier.DrdosDiscriminantBarrier

namespace ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap

/-! ### Part 1: Characteristic-Free Cross-Ratio Wronskian Identity -/

/-- Difference of any two Riccati solutions satisfies a homogeneous linear first-order ODE. -/
theorem riccati_diff_deriv {R : Type*} [CommRing R] (A B₂ B₁ B₀ P Q : R[X])
    (hP : A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0)
    (hQ : A * Q.derivative + B₂ * Q ^ 2 + B₁ * Q + B₀ = 0) :
    A * (P - Q).derivative = -(B₂ * (P + Q) + B₁) * (P - Q) := by
  rw [Polynomial.derivative_sub]
  linear_combination hP - hQ

/-- **Characteristic-Free Cross-Ratio Wronskian Identity.**
Over ANY commutative ring `R`, if `P₁, P₂, P₃, P₄ : R[X]` all solve the same Riccati equation
`A * P' + B₂ * P^2 + B₁ * P + B₀ = 0`, then `N = (P₄ - P₁) * (P₃ - P₂)` and
`D = (P₄ - P₂) * (P₃ - P₁)` satisfy `A * (N' * D - N * D') = 0`. -/
theorem riccati_cross_ratio_wronskian_zero {R : Type*} [CommRing R]
    (A B₂ B₁ B₀ P₁ P₂ P₃ P₄ : R[X])
    (h₁ : A * P₁.derivative + B₂ * P₁ ^ 2 + B₁ * P₁ + B₀ = 0)
    (h₂ : A * P₂.derivative + B₂ * P₂ ^ 2 + B₁ * P₂ + B₀ = 0)
    (h₃ : A * P₃.derivative + B₂ * P₃ ^ 2 + B₁ * P₃ + B₀ = 0)
    (h₄ : A * P₄.derivative + B₂ * P₄ ^ 2 + B₁ * P₄ + B₀ = 0) :
    let N := (P₄ - P₁) * (P₃ - P₂)
    let D := (P₄ - P₂) * (P₃ - P₁)
    A * (N.derivative * D - N * D.derivative) = 0 := by
  dsimp only
  have h41 := riccati_diff_deriv A B₂ B₁ B₀ P₄ P₁ h₄ h₁
  have h32 := riccati_diff_deriv A B₂ B₁ B₀ P₃ P₂ h₃ h₂
  have h42 := riccati_diff_deriv A B₂ B₁ B₀ P₄ P₂ h₄ h₂
  have h31 := riccati_diff_deriv A B₂ B₁ B₀ P₃ P₁ h₃ h₁
  have hN : A * ((P₄ - P₁) * (P₃ - P₂)).derivative =
      -(B₂ * (P₁ + P₂ + P₃ + P₄) + 2 * B₁) * ((P₄ - P₁) * (P₃ - P₂)) := by
    rw [Polynomial.derivative_mul]
    linear_combination (P₃ - P₂) * h41 + (P₄ - P₁) * h32
  have hD : A * ((P₄ - P₂) * (P₃ - P₁)).derivative =
      -(B₂ * (P₁ + P₂ + P₃ + P₄) + 2 * B₁) * ((P₄ - P₂) * (P₃ - P₁)) := by
    rw [Polynomial.derivative_mul]
    linear_combination (P₃ - P₁) * h42 + (P₄ - P₂) * h31
  linear_combination ((P₄ - P₂) * (P₃ - P₁)) * hN - ((P₄ - P₁) * (P₃ - P₂)) * hD

/-! ### Part 2: Constant Cross-Ratio & Off-Collision Fiber Uniqueness -/

/-- Under `char K = 0 ∨ 2 * d < char K` and `A ≠ 0`, any Riccati solution `P ≠ P₂` of degree `≤ d`
has constant cross-ratio with three pairwise distinct degree-`≤ d` solutions `P₁, P₂, P₃`. -/
theorem riccati_cross_ratio_const {K : Type*} [Field K] {d : ℕ}
    (hchar : ringChar K = 0 ∨ 2 * d < ringChar K)
    (A B₂ B₁ B₀ P₁ P₂ P₃ P : K[X]) (hA : A ≠ 0)
    (h₁ : A * P₁.derivative + B₂ * P₁ ^ 2 + B₁ * P₁ + B₀ = 0)
    (h₂ : A * P₂.derivative + B₂ * P₂ ^ 2 + B₁ * P₂ + B₀ = 0)
    (h₃ : A * P₃.derivative + B₂ * P₃ ^ 2 + B₁ * P₃ + B₀ = 0)
    (hP : A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0)
    (hd₁ : P₁.natDegree ≤ d) (hd₂ : P₂.natDegree ≤ d)
    (hd₃ : P₃.natDegree ≤ d) (hdP : P.natDegree ≤ d)
    (h31 : P₃ ≠ P₁) (hP2 : P ≠ P₂) :
    ∃ c : K, (P - P₁) * (P₃ - P₂) = Polynomial.C c * ((P - P₂) * (P₃ - P₁)) := by
  set N := (P - P₁) * (P₃ - P₂)
  set D := (P - P₂) * (P₃ - P₁)
  have hW0 : A * (N.derivative * D - N * D.derivative) = 0 :=
    riccati_cross_ratio_wronskian_zero A B₂ B₁ B₀ P₁ P₂ P₃ P h₁ h₂ h₃ hP
  have hW : D.derivative * N = D * N.derivative := by
    have hsub := (mul_eq_zero.mp hW0).resolve_left hA
    linear_combination -hsub
  have hD_ne : D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hP2) (sub_ne_zero.mpr h31)
  have hD_deg : D.natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (Polynomial.natDegree_sub_le P P₂).trans (max_le hdP hd₂)
    have h2 := (Polynomial.natDegree_sub_le P₃ P₁).trans (max_le hd₃ hd₁)
    omega
  have hN_deg : N.natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (Polynomial.natDegree_sub_le P P₁).trans (max_le hdP hd₁)
    have h2 := (Polynomial.natDegree_sub_le P₃ P₂).trans (max_le hd₃ hd₂)
    omega
  exact wronskian_eq_zero_implies_scalar_mul hchar hD_ne hD_deg hN_deg hW

/-- Helper: number of domain sites where two distinct degree-`≤ d` polynomials agree is `≤ d`. -/
lemma card_agree_pair_le {K I : Type*} [Field K] [Fintype I] [DecidableEq K]
    (dom : I ↪ K) {d : ℕ} {P Q : K[X]} (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (Finset.univ.filter fun i => P.eval (dom i) = Q.eval (dom i)).card ≤ d := by
  have hsub : (Finset.univ.filter fun i => P.eval (dom i) = Q.eval (dom i)).image dom ⊆
      (P - Q).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot,
      Polynomial.eval_sub, hi.2, sub_self]
  calc
    (Finset.univ.filter fun i => P.eval (dom i) = Q.eval (dom i)).card
        = ((Finset.univ.filter fun i => P.eval (dom i) = Q.eval (dom i)).image dom).card :=
          (Finset.card_image_of_injective _ dom.injective).symm
    _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
    _ ≤ d := (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)

/-- The pairwise collision set `C₁₂₃ = {P₁ = P₂} ∪ {P₁ = P₃} ∪ {P₂ = P₃}` of three pairwise
distinct degree-`≤ d` polynomials has cardinality at most `3 * d`. -/
theorem riccati_collision_set_card_le {K I : Type*} [Field K] [Fintype I] [DecidableEq K]
    (dom : I ↪ K) {d : ℕ} {P₁ P₂ P₃ : K[X]}
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃)
    (hd₁ : P₁.natDegree ≤ d) (hd₂ : P₂.natDegree ≤ d) (hd₃ : P₃.natDegree ≤ d) :
    (Finset.univ.filter fun i =>
      P₁.eval (dom i) = P₂.eval (dom i) ∨
      P₁.eval (dom i) = P₃.eval (dom i) ∨
      P₂.eval (dom i) = P₃.eval (dom i)).card ≤ 3 * d := by
  classical
  have hsub : (Finset.univ.filter fun i =>
      P₁.eval (dom i) = P₂.eval (dom i) ∨
      P₁.eval (dom i) = P₃.eval (dom i) ∨
      P₂.eval (dom i) = P₃.eval (dom i)) ⊆
      (Finset.univ.filter fun i => P₁.eval (dom i) = P₂.eval (dom i)) ∪
      ((Finset.univ.filter fun i => P₁.eval (dom i) = P₃.eval (dom i)) ∪
       (Finset.univ.filter fun i => P₂.eval (dom i) = P₃.eval (dom i))) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hc1 := card_agree_pair_le dom h12 hd₁ hd₂
  have hc2 := card_agree_pair_le dom h13 hd₁ hd₃
  have hc3 := card_agree_pair_le dom h23 hd₂ hd₃
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

/-- **Off-Collision Fiber Uniqueness for Riccati Lists.**
At any site `i` where `P₁(x), P₂(x), P₃(x)` are pairwise distinct (`i ∉ C₁₂₃`), at most ONE
polynomial `P ∈ S` in a degree-`≤ d` Riccati solution list can satisfy `P(x) = y i`. -/
theorem riccati_fiber_le_one_off_collisions {K I : Type*} [Field K] [DecidableEq K]
    {d : ℕ} (hchar : ringChar K = 0 ∨ 2 * d < ringChar K)
    (dom : I ↪ K) (y : I → K)
    (A B₂ B₁ B₀ P₁ P₂ P₃ : K[X]) (hA : A ≠ 0)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃)
    (hd₁ : P₁.natDegree ≤ d) (hd₂ : P₂.natDegree ≤ d) (hd₃ : P₃.natDegree ≤ d)
    (h₁ : A * P₁.derivative + B₂ * P₁ ^ 2 + B₁ * P₁ + B₀ = 0)
    (h₂ : A * P₂.derivative + B₂ * P₂ ^ 2 + B₁ * P₂ + B₀ = 0)
    (h₃ : A * P₃.derivative + B₂ * P₃ ^ 2 + B₁ * P₃ + B₀ = 0)
    (S : Finset K[X])
    (hdeg : ∀ P ∈ S, P.natDegree ≤ d)
    (hODE : ∀ P ∈ S, A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0)
    (i : I)
    (hne12 : P₁.eval (dom i) ≠ P₂.eval (dom i))
    (hne13 : P₁.eval (dom i) ≠ P₃.eval (dom i))
    (hne23 : P₂.eval (dom i) ≠ P₃.eval (dom i)) :
    (S.filter fun P => P.eval (dom i) = y i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun P hP Q hQ => ?_
  rw [Finset.mem_filter] at hP hQ
  set x := dom i
  -- Auxiliary: no `R ∈ S` with `R ≠ P₂` can evaluate to `P₂(x)` at `x`.
  have hno_hit_P2 : ∀ R ∈ S, R ≠ P₂ → R.eval x ≠ P₂.eval x := by
    intro R hR hR2 hRx
    obtain ⟨c, hc⟩ := riccati_cross_ratio_const hchar A B₂ B₁ B₀ P₁ P₂ P₃ R hA
      h₁ h₂ h₃ (hODE R hR) hd₁ hd₂ hd₃ (hdeg R hR) h13.symm hR2
    have hev := congrArg (Polynomial.eval x) hc
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, hRx, sub_self,
      zero_mul, mul_zero] at hev
    rcases mul_eq_zero.mp hev with h | h
    · exact hne12 (sub_eq_zero.mp h).symm
    · exact hne23 (sub_eq_zero.mp h).symm
  by_cases hP2 : P = P₂
  · by_cases hQ2 : Q = P₂
    · rw [hP2, hQ2]
    · exfalso
      exact hno_hit_P2 Q hQ.1 hQ2 (hQ.2.trans (hP.2.symm.trans (by rw [hP2])))
  · by_cases hQ2 : Q = P₂
    · exfalso
      exact hno_hit_P2 P hP.1 hP2 (hP.2.trans (hQ.2.symm.trans (by rw [hQ2])))
    · -- Both `P ≠ P₂` and `Q ≠ P₂`: extract their constant cross-ratios `cP, cQ`.
      obtain ⟨cP, hcP⟩ := riccati_cross_ratio_const hchar A B₂ B₁ B₀ P₁ P₂ P₃ P hA
        h₁ h₂ h₃ (hODE P hP.1) hd₁ hd₂ hd₃ (hdeg P hP.1) h13.symm hP2
      obtain ⟨cQ, hcQ⟩ := riccati_cross_ratio_const hchar A B₂ B₁ B₀ P₁ P₂ P₃ Q hA
        h₁ h₂ h₃ (hODE Q hQ.1) hd₁ hd₂ hd₃ (hdeg Q hQ.1) h13.symm hQ2
      -- Evaluating both at `x` shows `cP = cQ`.
      have hy_ne2 : y i ≠ P₂.eval x := by
        rw [← hP.2]; exact hno_hit_P2 P hP.1 hP2
      have hden_ne : (y i - P₂.eval x) * (P₃.eval x - P₁.eval x) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hy_ne2) (sub_ne_zero.mpr hne13.symm)
      have hevP := congrArg (Polynomial.eval x) hcP
      have hevQ := congrArg (Polynomial.eval x) hcQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, hP.2, hQ.2] at hevP hevQ
      have hc_eq : cP = cQ := by
        have hdiff : (cP - cQ) * ((y i - P₂.eval x) * (P₃.eval x - P₁.eval x)) = 0 := by
          linear_combination hevQ - hevP
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden_ne)
      subst hc_eq
      -- Subtracting `hcP` and `hcQ`: `(P - Q) * ((P₃ - P₂) - C cP * (P₃ - P₁)) = 0`.
      have hprod0 : (P - Q) * ((P₃ - P₂) - Polynomial.C cP * (P₃ - P₁)) = 0 := by
        linear_combination hcP - hcQ
      have hfac_ne : (P₃ - P₂) - Polynomial.C cP * (P₃ - P₁) ≠ 0 := by
        intro h0
        have h32_eq : P₃ - P₂ = Polynomial.C cP * (P₃ - P₁) := sub_eq_zero.mp h0
        have hcol : Polynomial.C cP * (P₃ - P₁) * (P₂ - P₁) = 0 := by
          rw [h32_eq] at hcP
          linear_combination hcP
        have hc0 : Polynomial.C cP = 0 := by
          rcases mul_eq_zero.mp hcol with hleft | h21
          · exact (mul_eq_zero.mp hleft).resolve_right (sub_ne_zero.mpr h13.symm)
          · exact absurd (sub_eq_zero.mp h21) h12.symm
        rw [hc0, zero_mul] at h32_eq
        exact h23 (sub_eq_zero.mp h32_eq).symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hfac_ne)

/-! ### Part 3: Master Riccati ODE List-Size Cap -/

/-- **Stage-3 Riccati ODE List-Size Cap (`d_A = 0, d_B = 2`).**
Over ANY field `K` of characteristic `0` or `> 2 * d`, ANY injective domain `dom : I ↪ K`,
ANY received word `y : I → K`, ANY Riccati ODE `A P' + B₂ P^2 + B₁ P + B₀ = 0` (`A ≠ 0`),
and ANY agreement threshold `3 * d < t`, any finite set `S` of degree-`≤ d` solutions agreeing
with `y` on at least `t` sites satisfies
$$S.\mathrm{card} \cdot (t - 3 d) \;\le\; \mathrm{Fintype.card}\; I - 3 d.$$ -/
theorem riccati_ode_list_cap {K I : Type*} [Field K] [Fintype I] [DecidableEq K] [DecidableEq I]
    {d t : ℕ} (dom : I ↪ K) (y : I → K)
    (A B₂ B₁ B₀ : K[X]) (hA : A ≠ 0)
    (hchar : ringChar K = 0 ∨ 2 * d < ringChar K) (ht : 3 * d < t)
    (S : Finset K[X])
    (hdeg : ∀ P ∈ S, P.natDegree ≤ d)
    (hagree : ∀ P ∈ S, t ≤ (Finset.univ.filter fun i => P.eval (dom i) = y i).card)
    (hODE : ∀ P ∈ S, A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0) :
    S.card * (t - 3 * d) ≤ Fintype.card I - 3 * d := by
  classical
  by_cases hS0 : S.card = 0
  · simp [hS0]
  by_cases hS1 : S.card = 1
  · obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp hS1
    have hP₀mem : P₀ ∈ S := by rw [hP₀]; exact Finset.mem_singleton_self P₀
    have htn : t ≤ Fintype.card I := by
      calc
        t ≤ (Finset.univ.filter fun i => P₀.eval (dom i) = y i).card := hagree P₀ hP₀mem
        _ ≤ (Finset.univ : Finset I).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card I := Finset.card_univ
    rw [hS1, one_mul]
    omega
  by_cases hS2 : S.card = 2
  · obtain ⟨P₁, P₂, hne, hEq⟩ := Finset.card_eq_two.mp hS2
    have hP₁ : P₁ ∈ S := by rw [hEq]; simp
    have hP₂ : P₂ ∈ S := by rw [hEq]; simp
    set A₁ := Finset.univ.filter fun i => P₁.eval (dom i) = y i
    set A₂ := Finset.univ.filter fun i => P₂.eval (dom i) = y i
    have h1 : t ≤ A₁.card := hagree P₁ hP₁
    have h2 : t ≤ A₂.card := hagree P₂ hP₂
    have hinter_sub : A₁ ∩ A₂ ⊆ Finset.univ.filter fun i => P₁.eval (dom i) = P₂.eval (dom i) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (Finset.mem_filter.mp hi1).2.trans (Finset.mem_filter.mp hi2).2.symm⟩
    have hinter : (A₁ ∩ A₂).card ≤ d :=
      (Finset.card_le_card hinter_sub).trans
        (card_agree_pair_le dom hne (hdeg P₁ hP₁) (hdeg P₂ hP₂))
    have hunion : (A₁ ∪ A₂).card ≤ Fintype.card I := by
      simpa using Finset.card_le_card (Finset.subset_univ (A₁ ∪ A₂))
    have hinc := Finset.card_union_add_card_inter A₁ A₂
    rw [hS2]
    omega
  · -- Main case: `3 ≤ S.card`. Extract 3 pairwise distinct solutions `P₁, P₂, P₃ ∈ S`.
    have hS3 : 3 ≤ S.card := by omega
    obtain ⟨P₁, hP₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard1 : 2 ≤ (S.erase P₁).card := by rw [Finset.card_erase_of_mem hP₁]; omega
    obtain ⟨P₂, hP₂e⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase P₁).card)
    have h12 : P₁ ≠ P₂ := (Finset.ne_of_mem_erase hP₂e).symm
    have hP₂ : P₂ ∈ S := Finset.mem_of_mem_erase hP₂e
    have hcard2 : 1 ≤ ((S.erase P₁).erase P₂).card := by
      rw [Finset.card_erase_of_mem hP₂e]; omega
    obtain ⟨P₃, hP₃e⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase P₁).erase P₂).card)
    have h23 : P₂ ≠ P₃ := (Finset.ne_of_mem_erase hP₃e).symm
    have hP₃e1 : P₃ ∈ S.erase P₁ := Finset.mem_of_mem_erase hP₃e
    have h13 : P₁ ≠ P₃ := (Finset.ne_of_mem_erase hP₃e1).symm
    have hP₃ : P₃ ∈ S := Finset.mem_of_mem_erase hP₃e1
    -- Define the collision set `C₁₂₃` (`|C₁₂₃| ≤ 3 * d`) and its complement `nonC`.
    let C₁₂₃ : Finset I := Finset.univ.filter fun i =>
      P₁.eval (dom i) = P₂.eval (dom i) ∨
      P₁.eval (dom i) = P₃.eval (dom i) ∨
      P₂.eval (dom i) = P₃.eval (dom i)
    have hCcard : C₁₂₃.card ≤ 3 * d :=
      riccati_collision_set_card_le dom h12 h13 h23
        (hdeg P₁ hP₁) (hdeg P₂ hP₂) (hdeg P₃ hP₃)
    let nonC : Finset I := Finset.univ \ C₁₂₃
    have hnonC_card : nonC.card = Fintype.card I - C₁₂₃.card := by
      simp [nonC, Finset.card_sdiff]
    have hfiber : ∀ i ∈ nonC, (S.filter fun P => P.eval (dom i) = y i).card ≤ 1 := by
      intro i hi
      have hnotC : i ∉ C₁₂₃ := (Finset.mem_sdiff.mp hi).2
      have hne : ¬ (P₁.eval (dom i) = P₂.eval (dom i) ∨
          P₁.eval (dom i) = P₃.eval (dom i) ∨
          P₂.eval (dom i) = P₃.eval (dom i)) := by
        simpa [C₁₂₃] using hnotC
      push Not at hne
      exact riccati_fiber_le_one_off_collisions hchar dom y A B₂ B₁ B₀ P₁ P₂ P₃ hA
        h12 h13 h23 (hdeg P₁ hP₁) (hdeg P₂ hP₂) (hdeg P₃ hP₃)
        (hODE P₁ hP₁) (hODE P₂ hP₂) (hODE P₃ hP₃) S hdeg hODE i hne.1 hne.2.1 hne.2.2
    -- Double-count incidences on `nonC`:
    have hlower : S.card * (t - C₁₂₃.card) ≤
        ∑ P ∈ S, (nonC.filter fun i => P.eval (dom i) = y i).card := by
      calc
        S.card * (t - C₁₂₃.card) = ∑ _P ∈ S, (t - C₁₂₃.card) := by simp
        _ ≤ ∑ P ∈ S, (nonC.filter fun i => P.eval (dom i) = y i).card := by
          refine Finset.sum_le_sum fun P hP => ?_
          have htot := hagree P hP
          have hsub : (Finset.univ.filter fun i => P.eval (dom i) = y i) ⊆
              (nonC.filter fun i => P.eval (dom i) = y i) ∪ C₁₂₃ := by
            intro i hi
            by_cases hiC : i ∈ C₁₂₃
            · exact Finset.mem_union_right _ hiC
            · refine Finset.mem_union_left _ ?_
              rw [Finset.mem_filter] at hi ⊢
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩, hi.2⟩
          have hsplit := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
    have hswap : (∑ P ∈ S, (nonC.filter fun i => P.eval (dom i) = y i).card) =
        ∑ i ∈ nonC, (S.filter fun P => P.eval (dom i) = y i).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hupper : (∑ i ∈ nonC, (S.filter fun P => P.eval (dom i) = y i).card) ≤
        Fintype.card I - C₁₂₃.card := by
      calc
        _ ≤ ∑ _i ∈ nonC, 1 := Finset.sum_le_sum hfiber
        _ = nonC.card := by simp
        _ = Fintype.card I - C₁₂₃.card := hnonC_card
    have hB := hlower.trans (hswap.le.trans hupper)
    have htn : t ≤ Fintype.card I := by
      calc
        t ≤ (Finset.univ.filter fun i => P₁.eval (dom i) = y i).card := hagree P₁ hP₁
        _ ≤ (Finset.univ : Finset I).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card I := Finset.card_univ
    have hsub1 : S.card * (t - 3 * d) + S.card * (3 * d - C₁₂₃.card) = S.card * (t - C₁₂₃.card) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hsub2 : (Fintype.card I - 3 * d) + (3 * d - C₁₂₃.card) = Fintype.card I - C₁₂₃.card := by
      omega
    have hdiff : 3 * d - C₁₂₃.card ≤ S.card * (3 * d - C₁₂₃.card) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- Explicit floor-division form of `riccati_ode_list_cap`. -/
theorem riccati_ode_list_card_le {K I : Type*} [Field K] [Fintype I] [DecidableEq K] [DecidableEq I]
    {d t : ℕ} (dom : I ↪ K) (y : I → K)
    (A B₂ B₁ B₀ : K[X]) (hA : A ≠ 0)
    (hchar : ringChar K = 0 ∨ 2 * d < ringChar K) (ht : 3 * d < t)
    (S : Finset K[X])
    (hdeg : ∀ P ∈ S, P.natDegree ≤ d)
    (hagree : ∀ P ∈ S, t ≤ (Finset.univ.filter fun i => P.eval (dom i) = y i).card)
    (hODE : ∀ P ∈ S, A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0) :
    S.card ≤ (Fintype.card I - 3 * d) / (t - 3 * d) := by
  have hmul := riccati_ode_list_cap dom y A B₂ B₁ B₀ hA hchar ht S hdeg hagree hODE
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

/-! ### Part 4: Rate-`1/16` instances (lists of solutions of one Riccati equation) -/

/-- **Rate-`1/16` cap for lists of solutions of one Riccati equation (`n = 2³⁰`, `d = 2²⁶ - 1`).**
Over ANY field `K` of characteristic `0` or `> 134,217,726` (including `𝔽_{P₁}`, `𝔽_{P₂}`,
`AlgebraicClosure 𝔽_{P₁}`, `AlgebraicClosure 𝔽_{P₂}`) and ANY injective domain of length `2³⁰`,
any list of degree-`≤ 67,108,863` polynomials that all solve one Riccati equation (`hODE`) and
each agree with `y` on `t` sites has size at most:
- `13` at `J + 1` (`e = 805,306,371`, `t = 268,435,453`),
- `15` at `+10M` (`e = 815,306,371`, `t = 258,435,453`),
- `18` at `+20M` (`e = 825,306,371`, `t = 248,435,453`),
- `39` at `+45M` (`e = 850,306,371`, `t = 223,435,453`),
- `218,103,808` (`< B₁ = 2³⁰`) at `+67.1M` (`e = 872,415,231`, `t = 201,326,593`). -/
theorem production_sixteenth_riccati_cap {K I : Type*} [Field K] [Fintype I]
    [DecidableEq K] [DecidableEq I] (dom : I ↪ K) (y : I → K)
    (hcard : Fintype.card I = 1073741824)
    (hchar : ringChar K = 0 ∨ 134217726 < ringChar K)
    (A B₂ B₁ B₀ : K[X]) (hA : A ≠ 0)
    (t cap : ℕ) (ht : 201326589 < t) (hcap : 872415235 / (t - 201326589) ≤ cap)
    (S : Finset K[X])
    (hdeg : ∀ P ∈ S, P.natDegree ≤ 67108863)
    (hagree : ∀ P ∈ S, t ≤ (Finset.univ.filter fun i => P.eval (dom i) = y i).card)
    (hODE : ∀ P ∈ S, A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0) :
    S.card ≤ cap := by
  have hle := riccati_ode_list_card_le (d := 67108863) (t := t) dom y A B₂ B₁ B₀ hA
    (by simpa only [show 2 * 67108863 = 134217726 by norm_num] using hchar)
    (by omega) S hdeg hagree hODE
  rw [hcard] at hle
  have hsub : 1073741824 - 3 * 67108863 = 872415235 := by norm_num
  have hmul3 : 3 * 67108863 = 201326589 := by norm_num
  rw [hsub, hmul3] at hle
  exact hle.trans hcap

/-- Exact table of Rate-`1/16` Riccati caps from `J + 1` (`≤ 13`) to `+67.1M` (`< B₁`). -/
theorem production_sixteenth_riccati_table :
    872415235 / (268435453 - 201326589) = 13 ∧
    872415235 / (258435453 - 201326589) = 15 ∧
    872415235 / (248435453 - 201326589) = 18 ∧
    872415235 / (223435453 - 201326589) = 39 ∧
    872415235 / (201326593 - 201326589) = 218103808 := by
  norm_num

local instance : Fact (Nat.Prime ArkLib.ProximityGap.PrizeShapePrimeP30.P) :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30.prime_P⟩
local instance : Fact (Nat.Prime ArkLib.ProximityGap.PrizeShapePrimeP30Second.P) :=
  ⟨ArkLib.ProximityGap.PrizeShapePrimeP30Second.prime_P⟩

theorem first_prime_sixteenth_riccati_J1 {I : Type*} [Fintype I] [DecidableEq I]
    (dom : I ↪ ZMod ArkLib.ProximityGap.PrizeShapePrimeP30.P)
    (y : I → ZMod ArkLib.ProximityGap.PrizeShapePrimeP30.P)
    (hcard : Fintype.card I = 1073741824)
    (A B₂ B₁ B₀ : (ZMod ArkLib.ProximityGap.PrizeShapePrimeP30.P)[X]) (hA : A ≠ 0)
    (S : Finset (ZMod ArkLib.ProximityGap.PrizeShapePrimeP30.P)[X])
    (hdeg : ∀ P ∈ S, P.natDegree ≤ 67108863)
    (hagree : ∀ P ∈ S, 268435453 ≤ (Finset.univ.filter fun i => P.eval (dom i) = y i).card)
    (hODE : ∀ P ∈ S, A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0) :
    S.card ≤ 13 :=
  production_sixteenth_riccati_cap dom y hcard
    (Or.inr (by rw [ZMod.ringChar_zmod_n]; decide))
    A B₂ B₁ B₀ hA 268435453 13 (by norm_num) (by norm_num) S hdeg hagree hODE

theorem second_prime_sixteenth_riccati_J1 {I : Type*} [Fintype I] [DecidableEq I]
    (dom : I ↪ ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)
    (y : I → ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)
    (hcard : Fintype.card I = 1073741824)
    (A B₂ B₁ B₀ : (ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)[X]) (hA : A ≠ 0)
    (S : Finset (ZMod ArkLib.ProximityGap.PrizeShapePrimeP30Second.P)[X])
    (hdeg : ∀ P ∈ S, P.natDegree ≤ 67108863)
    (hagree : ∀ P ∈ S, 268435453 ≤ (Finset.univ.filter fun i => P.eval (dom i) = y i).card)
    (hODE : ∀ P ∈ S, A * P.derivative + B₂ * P ^ 2 + B₁ * P + B₀ = 0) :
    S.card ≤ 13 :=
  production_sixteenth_riccati_cap dom y hcard
    (Or.inr (by rw [ZMod.ringChar_zmod_n]; decide))
    A B₂ B₁ B₀ hA 268435453 13 (by norm_num) (by norm_num) S hdeg hagree hODE

end ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap

#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_diff_deriv
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_cross_ratio_wronskian_zero
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_cross_ratio_const
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_collision_set_card_le
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_fiber_le_one_off_collisions
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_ode_list_cap
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.riccati_ode_list_card_le
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.production_sixteenth_riccati_cap
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.production_sixteenth_riccati_table
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.first_prime_sixteenth_riccati_J1
#print axioms ArkLib.ProximityGap.Frontier.RiccatiCrossRatioListCap.second_prime_sixteenth_riccati_J1
