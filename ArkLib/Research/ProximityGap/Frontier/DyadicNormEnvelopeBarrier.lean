/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-!
# The linear envelope of a dyadic residual norm need not compress

For a received polynomial `U(X²) + X V(X²)` and a message
`E(X²) + X O(X²)`, the folded residual is `(U-E)² - X (V-O)²`.
Every linear envelope of its differences contains all degrees below `2*d`,
where the two message parts have degree below `d`. For the explicit receiver
`U = X^(2*d)`, `V = X^(3*d-1)`, it contains all degrees below `4*d`.
These are polynomial identities over every field of characteristic other than two.

The norm together with the odd residual retains the exact agreement score.
Keeping the odd residual also bounds the ambiguity by two, and eliminates it
when the received even part is outside the message degree space.
The envelope obstruction concerns all messages, not only a high-agreement sublist.
-/

set_option autoImplicit false

open Polynomial

namespace ProximityGap.DyadicNormEnvelopeBarrier


variable {F : Type*} [Field F]

/-- The norm from the squaring extension, in the quotient variable. -/
noncomputable def pairNorm (A B : F[X]) : F[X] := A ^ 2 - X * B ^ 2

/-- Difference from the received word's norm. -/
noncomputable def normDelta (U V E O : F[X]) : F[X] :=
  pairNorm (U - E) (V - O) - pairNorm U V

/-- Linear envelope of all degree-bounded message norm differences. -/
noncomputable def envelope (U V : F[X]) (d : ℕ) : Submodule F F[X] :=
  Submodule.span F {R | ∃ E ∈ degreeLT F d, ∃ O ∈ degreeLT F d,
    R = normDelta U V E O}

private theorem delta_mem (U V : F[X]) {d : ℕ} {E O : F[X]}
    (hE : E ∈ degreeLT F d) (hO : O ∈ degreeLT F d) :
    normDelta U V E O ∈ envelope U V d :=
  Submodule.subset_span ⟨E, hE, O, hO, rfl⟩

private theorem cancel_scalar {S : Submodule F F[X]} {c : F} (hc : c ≠ 0)
    {P : F[X]} (h : c • P ∈ S) : P ∈ S := by
  have hh := S.smul_mem c⁻¹ h
  simpa [smul_smul, hc] using hh

private theorem power_mem {i d : ℕ} (hi : i < d) : (X : F[X]) ^ i ∈ degreeLT F d := by
  apply mem_degreeLT.mpr
  simpa using hi

/-- The even square term survives in every linear envelope, independently of the center. -/
theorem square_mem (U V : F[X]) {d : ℕ} {E : F[X]}
    (h2 : (2 : F) ≠ 0) (hE : E ∈ degreeLT F d) :
    E ^ 2 ∈ envelope U V d := by
  apply cancel_scalar h2
  have hh := (envelope U V d).add_mem
    (delta_mem U V hE (degreeLT F d).zero_mem)
    (delta_mem U V ((degreeLT F d).neg_mem hE) (degreeLT F d).zero_mem)
  convert hh using 1
  simp only [normDelta, pairNorm, smul_eq_C_mul, map_ofNat]
  ring

/-- The odd square term survives too. -/
theorem X_square_mem (U V : F[X]) {d : ℕ} {O : F[X]}
    (h2 : (2 : F) ≠ 0) (hO : O ∈ degreeLT F d) :
    X * O ^ 2 ∈ envelope U V d := by
  apply cancel_scalar (neg_ne_zero.mpr h2)
  have hh := (envelope U V d).add_mem
    (delta_mem U V (degreeLT F d).zero_mem hO)
    (delta_mem U V (degreeLT F d).zero_mem ((degreeLT F d).neg_mem hO))
  convert hh using 1
  simp only [normDelta, pairNorm, smul_eq_C_mul, map_neg,
    map_ofNat]
  ring

/-- Polarization also recovers the received-even-part times every message-even-part. -/
theorem even_linear_mem (U V : F[X]) {d : ℕ} {E : F[X]}
    (h2 : (2 : F) ≠ 0) (hE : E ∈ degreeLT F d) :
    U * E ∈ envelope U V d := by
  apply cancel_scalar (neg_ne_zero.mpr h2)
  have hh := (envelope U V d).sub_mem
    (delta_mem U V hE (degreeLT F d).zero_mem) (square_mem U V h2 hE)
  convert hh using 1
  simp only [normDelta, pairNorm, smul_eq_C_mul, map_neg,
    map_ofNat]
  ring

/-- Polarization recovers the received-odd-part times every message-odd-part. -/
theorem odd_linear_mem (U V : F[X]) {d : ℕ} {O : F[X]}
    (h2 : (2 : F) ≠ 0) (hO : O ∈ degreeLT F d) :
    X * V * O ∈ envelope U V d := by
  apply cancel_scalar h2
  have hh := (envelope U V d).add_mem
    (delta_mem U V (degreeLT F d).zero_mem hO) (X_square_mem U V h2 hO)
  convert hh using 1
  simp only [normDelta, pairNorm, smul_eq_C_mul, map_ofNat]
  ring

private theorem degreeLT_le_of_powers {S : Submodule F F[X]} {r : ℕ}
    (h : ∀ j < r, (X : F[X]) ^ j ∈ S) : degreeLT F r ≤ S := by
  classical
  rw [degreeLT_eq_span_X_pow, Submodule.span_le]
  intro P hP
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
  exact h j (Finset.mem_range.mp hj)

/-- At every receiver, norm linearization retains at least the original `2*d`
polynomial degrees, despite halving the evaluation domain. -/
theorem universal_degreeLT_le (U V : F[X]) (d : ℕ) (h2 : (2 : F) ≠ 0) :
    degreeLT F (2 * d) ≤ envelope U V d := by
  apply degreeLT_le_of_powers
  intro j hj
  have hhalf : j / 2 < d := by omega
  by_cases hpar : j % 2 = 0
  · have h := square_mem U V h2 (power_mem hhalf)
    convert h using 1
    rw [← pow_mul]
    congr 1
    omega
  · have h := X_square_mem U V h2 (power_mem hhalf)
    convert h using 1
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega

/-- An explicit center makes the envelope contain four times the half-message degree.
The receiver in the original variable is `X^(4*d) + X^(6*d-1)`. -/
theorem separated_receiver_degreeLT_le (d : ℕ) (hd : 0 < d) (h2 : (2 : F) ≠ 0) :
    degreeLT F (4 * d) ≤ envelope ((X : F[X]) ^ (2 * d)) (X ^ (3 * d - 1)) d := by
  apply degreeLT_le_of_powers
  intro j hj
  by_cases hlow : j < 2 * d
  · exact universal_degreeLT_le _ _ d h2 (power_mem hlow)
  by_cases hmid : j < 3 * d
  · have hi : j - 2 * d < d := by omega
    have h := even_linear_mem ((X : F[X]) ^ (2 * d)) (X ^ (3 * d - 1)) h2
      (power_mem hi)
    convert h using 1
    rw [← pow_add]
    congr 1
    omega
  · have hi : j - 3 * d < d := by omega
    have h := odd_linear_mem ((X : F[X]) ^ (2 * d)) (X ^ (3 * d - 1)) h2
      (power_mem hi)
    convert h using 1
    rw [← pow_succ', ← pow_add]
    congr 1
    omega

private theorem mul_degreeLT {a b : ℕ} {P Q : F[X]}
    (hP : P ∈ degreeLT F a) (hQ : Q ∈ degreeLT F b) :
    P * Q ∈ degreeLT F (a + b - 1) := by
  rcases eq_or_ne P 0 with rfl | hp
  · simp
  rcases eq_or_ne Q 0 with rfl | hq
  · simp
  have hpn := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp hP)
  have hqn := (natDegree_lt_iff_degree_lt hq).mpr (mem_degreeLT.mp hQ)
  apply mem_degreeLT.mpr
  apply (natDegree_lt_iff_degree_lt (mul_ne_zero hp hq)).mp
  have : (P * Q).natDegree ≤ P.natDegree + Q.natDegree := natDegree_mul_le
  omega

private theorem square_low {d : ℕ} (hd : 0 < d) {E O : F[X]}
    (hE : E ∈ degreeLT F d) (hO : O ∈ degreeLT F d) :
    E ^ 2 - X * O ^ 2 ∈ degreeLT F (2 * d) := by
  have he := mul_degreeLT hE hE
  have ho := mul_degreeLT (power_mem (F := F) (show 1 < 2 by omega))
    (mul_degreeLT hO hO)
  rw [pow_one] at ho
  apply (degreeLT F (2 * d)).sub_mem
  · simpa [pow_two] using degreeLT_mono (show d+d-1 ≤ 2*d by omega) he
  · have hn : 2 + (d + d - 1) - 1 = 2*d := by omega
    rw [hn] at ho
    simpa [pow_two] using ho

/-- The explicit separated receiver has exactly the claimed polynomial envelope. -/
theorem separated_receiver_envelope_eq (d : ℕ) (hd : 0 < d) (h2 : (2 : F) ≠ 0) :
    envelope ((X : F[X]) ^ (2 * d)) (X ^ (3 * d - 1)) d = degreeLT F (4 * d) := by
  apply le_antisymm
  · rw [envelope, Submodule.span_le]
    rintro R ⟨E, hE, O, hO, rfl⟩
    have hs : E ^ 2 - X * O ^ 2 ∈ degreeLT F (4 * d) :=
      degreeLT_mono (by omega) (square_low hd hE hO)
    have he : (X : F[X]) ^ (2*d) * E ∈ degreeLT F (4*d) :=
      degreeLT_mono (by omega) (mul_degreeLT (power_mem (by omega : 2*d < 2*d+1)) hE)
    have ho : (X : F[X]) ^ (3*d) * O ∈ degreeLT F (4*d) := by
      convert mul_degreeLT (power_mem (by omega : 3*d < 3*d+1)) hO using 1
      congr 1
      omega
    have hh := (degreeLT F (4*d)).add_mem
      ((degreeLT F (4*d)).sub_mem hs ((degreeLT F (4*d)).smul_mem (2 : F) he))
      ((degreeLT F (4*d)).smul_mem (2 : F) ho)
    have hx : (X : F[X]) * X ^ (3*d-1) = X ^ (3*d) := by
      rw [← pow_succ']
      congr 1
      omega
    have hid : normDelta (X ^ (2*d)) (X ^ (3*d-1)) E O =
        E ^ 2 - X * O ^ 2 - (2 : F) • (X ^ (2*d) * E) +
          (2 : F) • (X ^ (3*d) * O) := by
      simp only [normDelta, pairNorm, smul_eq_C_mul, map_ofNat]
      linear_combination 2 * O * hx
    rw [hid]
    exact hh
  · exact separated_receiver_degreeLT_le d hd h2

/-- Evaluation of a polynomial on an arbitrary finite quotient grid. -/
noncomputable def evaluate {ι : Type*} (x : ι → F) : F[X] →ₗ[F] (ι → F) :=
  LinearMap.pi (fun i => Polynomial.leval (x i))

/-- A polynomial envelope containing the first `card ι` monomials evaluates onto
all quotient words. This is an actual evaluation-space statement, not a degree heuristic. -/
theorem evaluation_top_of_degreeLT_le {ι : Type*} [Fintype ι]
    (x : ι → F) (hx : Function.Injective x) (S : Submodule F F[X])
    (hS : degreeLT F (Fintype.card ι) ≤ S) : S.map (evaluate x) = ⊤ := by
  classical
  apply top_unique
  intro w _
  let P := Lagrange.interpolate Finset.univ x w
  have hp : P ∈ degreeLT F (Fintype.card ι) := by
    apply mem_degreeLT.mpr
    simpa only [Finset.card_univ] using
      (Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset ι)) (v := x) w hx.injOn)
  refine Submodule.mem_map.mpr ⟨P, hS hp, ?_⟩
  funext i
  exact Lagrange.eval_interpolate_at_node w hx.injOn (Finset.mem_univ i)

/-- At half rate the norm envelope is the whole quotient word space at every center. -/
theorem half_rate_evaluation_top {ι : Type*} [Fintype ι]
    (x : ι → F) (hx : Function.Injective x) (U V : F[X]) (d : ℕ)
    (hm : Fintype.card ι ≤ 2 * d) (h2 : (2 : F) ≠ 0) :
    (envelope U V d).map (evaluate x) = ⊤ :=
  evaluation_top_of_degreeLT_le x hx _
    ((degreeLT_mono hm).trans (universal_degreeLT_le U V d h2))

/-- At quarter rate one explicit receiver also has the whole quotient word space
as its norm envelope. No finite-field specialization or transfer assumption is used. -/
theorem quarter_rate_evaluation_top {ι : Type*} [Fintype ι]
    (x : ι → F) (hx : Function.Injective x) (d : ℕ) (hd : 0 < d)
    (hm : Fintype.card ι ≤ 4 * d) (h2 : (2 : F) ≠ 0) :
    (envelope ((X : F[X]) ^ (2*d)) (X ^ (3*d-1)) d).map (evaluate x) = ⊤ :=
  evaluation_top_of_degreeLT_le x hx _
    ((degreeLT_mono hm).trans (separated_receiver_degreeLT_le d hd h2))

/-- The retained odd residual makes a norm fiber at most two-valued. -/
theorem same_odd_norm_iff (A C B : F[X]) :
    pairNorm A B = pairNorm C B ↔ A = C ∨ A = -C := by
  constructor
  · intro h
    have hf : (A - C) * (A + C) = 0 := by
      dsimp [pairNorm] at h
      linear_combination h
    rcases mul_eq_zero.mp hf with hh | hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
  · rintro (rfl | rfl) <;> simp [pairNorm]

/-- At a receiver with a genuinely high even part, retaining the odd residual makes
norm folding injective on each odd-part slice. -/
theorem same_odd_norm_injective {U V E₁ E₂ O : F[X]} {d : ℕ}
    (h2 : (2 : F) ≠ 0) (hU : U ∉ degreeLT F d)
    (hE₁ : E₁ ∈ degreeLT F d) (hE₂ : E₂ ∈ degreeLT F d)
    (h : pairNorm (U - E₁) (V - O) = pairNorm (U - E₂) (V - O)) : E₁ = E₂ := by
  rcases (same_odd_norm_iff _ _ _).mp h with hh | hh
  · exact sub_right_injective hh
  · exfalso
    apply hU
    apply cancel_scalar h2
    convert (degreeLT F d).add_mem hE₁ hE₂ using 1
    simp only [smul_eq_C_mul, map_ofNat]
    linear_combination hh

/-- Even after reducing the norm to its quotient values, a fixed odd residual
has at most two compatible even message parts when `3*d - 3 < card D`.
This applies at quarter, eighth and sixteenth rate on every injective domain. -/
theorem quotient_state_triple_eq (D : Finset F) (U B E₁ E₂ E₃ : F[X])
    {d : ℕ} (hd : 0 < d) (hcard : 3 * d ≤ D.card + 2)
    (h₁ : E₁ ∈ degreeLT F d) (h₂ : E₂ ∈ degreeLT F d)
    (h₃ : E₃ ∈ degreeLT F d)
    (hn₂ : ∀ y ∈ D, (pairNorm (U - E₁) B).eval y = (pairNorm (U - E₂) B).eval y)
    (hn₃ : ∀ y ∈ D, (pairNorm (U - E₁) B).eval y = (pairNorm (U - E₃) B).eval y) :
    E₁ = E₂ ∨ E₁ = E₃ ∨ E₂ = E₃ := by
  let P := (E₁-E₂) * (E₁-E₃) * (E₂-E₃)
  have hp : P ∈ degreeLT F D.card := by
    have hh := mul_degreeLT
      (mul_degreeLT ((degreeLT F d).sub_mem h₁ h₂) ((degreeLT F d).sub_mem h₁ h₃))
      ((degreeLT F d).sub_mem h₂ h₃)
    exact degreeLT_mono (by omega) hh
  have hz : P = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero D (mem_degreeLT.mp hp)
    intro y hy
    have hs₂ : (U.eval y - E₁.eval y)^2 = (U.eval y - E₂.eval y)^2 := by
      have hh := hn₂ y hy
      simpa only [pairNorm, eval_sub, eval_pow, eval_mul, eval_X, sub_left_inj] using hh
    have hs₃ : (U.eval y - E₁.eval y)^2 = (U.eval y - E₃.eval y)^2 := by
      have hh := hn₃ y hy
      simpa only [pairNorm, eval_sub, eval_pow, eval_mul, eval_X, sub_left_inj] using hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs₂ with ha | ha
    · have he : E₁.eval y = E₂.eval y := sub_right_injective ha
      simp [P, he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs₃ with hb | hb
    · have he : E₁.eval y = E₃.eval y := sub_right_injective hb
      simp [P, he]
    · have he : E₂.eval y = E₃.eval y := by linear_combination hb - ha
      simp [P, he]
  simpa only [P, mul_eq_zero, sub_eq_zero, or_assoc] using hz

/-- Cardinality form of the reduced-state bound, for an arbitrary finite family. -/
theorem quotient_state_card_le_two (D : Finset F) (U B : F[X]) (N : F → F)
    (L : Finset F[X]) {d : ℕ} (hd : 0 < d) (hcard : 3 * d ≤ D.card + 2)
    (hdeg : ∀ E ∈ L, E ∈ degreeLT F d)
    (hnorm : ∀ E ∈ L, ∀ y ∈ D, (pairNorm (U - E) B).eval y = N y) :
    L.card ≤ 2 := by
  by_contra h
  obtain ⟨E₁, E₂, E₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
  have hh := quotient_state_triple_eq D U B E₁ E₂ E₃ hd hcard
    (hdeg E₁ h₁) (hdeg E₂ h₂) (hdeg E₃ h₃)
    (fun y hy => (hnorm E₁ h₁ y hy).trans (hnorm E₂ h₂ y hy).symm)
    (fun y hy => (hnorm E₁ h₁ y hy).trans (hnorm E₃ h₃ y hy).symm)
  exact hh.elim h₁₂ (fun hh => hh.elim h₁₃ h₂₃)

/-- Local count in the alias construction: the received pair is `(p+q,0)` and
the two codeword pairs are `(0,0)` and `(q,q)`. A common zero doubles both scores. -/
theorem alias_pair_scores [DecidableEq F] (p q : F) (hpq : p * q = 0) :
    ((if p+q = 0 then 1 else 0) + 1 = 1 + (if p = 0 ∧ q = 0 then 1 else 0 : ℕ)) ∧
    ((if p+q = q then 1 else 0) + (if (0 : F) = q then 1 else 0) =
      1 + (if p = 0 ∧ q = 0 then 1 else 0 : ℕ)) := by
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · by_cases hq : q = 0 <;> simp_all [eq_comm]
  · by_cases hp : p = 0 <;> simp [hp]

/-- Reduction modulo the quotient vanisher can alias two distinct messages,
even with the entire odd part retained. The difference of their full norms is `P*Q`. -/
theorem norm_alias_difference (P Q B : F[X]) (h2 : (2 : F) ≠ 0) :
    pairNorm (((2 : F)⁻¹) • (P + Q)) B -
      pairNorm (((2 : F)⁻¹) • (P + Q) - Q) B = P * Q := by
  have hscalar : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hc : (2 : F[X]) * C ((2 : F)⁻¹) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (C : F →+* F[X]) hscalar
  simp only [pairNorm, smul_eq_C_mul]
  linear_combination (P * Q + Q ^ 2) * hc

/-- The alias is invisible at every root of `P*Q`, for any chosen odd residual. -/
theorem norm_alias_at_root (P Q B : F[X]) (h2 : (2 : F) ≠ 0) {y : F}
    (hy : (P * Q).eval y = 0) :
    (pairNorm (((2 : F)⁻¹) • (P + Q)) B).eval y =
      (pairNorm (((2 : F)⁻¹) • (P + Q) - Q) B).eval y := by
  have h := congrArg (fun R : F[X] => R.eval y) (norm_alias_difference P Q B h2)
  rw [eval_sub, hy] at h
  exact sub_eq_zero.mp h

/-- The full norms in that construction are distinct whenever both factors are nonzero. -/
theorem norm_alias_full_ne (P Q B : F[X]) (h2 : (2 : F) ≠ 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    pairNorm (((2 : F)⁻¹) • (P + Q)) B ≠
      pairNorm (((2 : F)⁻¹) • (P + Q) - Q) B := by
  intro h
  have hh := norm_alias_difference P Q B h2
  rw [h, sub_self] at hh
  exact mul_ne_zero hP hQ hh.symm

/-- Exact local score in the corrected state `(norm, odd residual)`.
A norm zero counts once, and counts a second time exactly when the odd residual vanishes. -/
theorem corrected_fiber_score [DecidableEq F] (a b x : F) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0) :
    (if a + x * b = 0 then 1 else 0) + (if a - x * b = 0 then 1 else 0) =
      (if a ^ 2 - x ^ 2 * b ^ 2 = 0 then 1 else 0) +
      (if a ^ 2 - x ^ 2 * b ^ 2 = 0 ∧ b = 0 then 1 else 0 : ℕ) := by
  classical
  have hn : a ^ 2 - x ^ 2 * b ^ 2 = 0 ↔ a + x * b = 0 ∨ a - x * b = 0 := by
    rw [show a ^ 2 - x ^ 2 * b ^ 2 = (a + x * b) * (a - x * b) by ring,
      mul_eq_zero]
  have hb : a + x * b = 0 → a - x * b = 0 → b = 0 := by
    intro h₁ h₂
    have hh : (2 : F) * x * b = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hx)
  by_cases hp : a + x * b = 0 <;> by_cases hm : a - x * b = 0
  · simp [hb hp hm] at hp hm ⊢
  · have hb0 : b ≠ 0 := by intro hh; apply hm; simpa [hh] using hp
    simp [hp, hm, hn.mpr (Or.inl hp), hb0]
  · have hb0 : b ≠ 0 := by intro hh; apply hp; simpa [hh] using hm
    simp [hp, hm, hn.mpr (Or.inr hm), hb0]
  · have hh : a ^ 2 - x ^ 2 * b ^ 2 ≠ 0 := by simp [hn, hp, hm]
    simp [hp, hm, hh]

end ProximityGap.DyadicNormEnvelopeBarrier

#print axioms ProximityGap.DyadicNormEnvelopeBarrier.universal_degreeLT_le
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.separated_receiver_degreeLT_le
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.same_odd_norm_iff
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.same_odd_norm_injective
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.corrected_fiber_score

#print axioms ProximityGap.DyadicNormEnvelopeBarrier.separated_receiver_envelope_eq
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.half_rate_evaluation_top
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.quarter_rate_evaluation_top

#print axioms ProximityGap.DyadicNormEnvelopeBarrier.norm_alias_difference
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.norm_alias_at_root
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.norm_alias_full_ne

#print axioms ProximityGap.DyadicNormEnvelopeBarrier.quotient_state_triple_eq

#print axioms ProximityGap.DyadicNormEnvelopeBarrier.quotient_state_card_le_two
#print axioms ProximityGap.DyadicNormEnvelopeBarrier.alias_pair_scores
