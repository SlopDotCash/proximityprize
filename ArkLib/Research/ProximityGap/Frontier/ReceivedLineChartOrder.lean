/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineNewtonLoss
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeMobiusSections

/-! # Local orders under a weighted coordinate chart -/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineChartOrder
open Polynomial Finset
open PrimeHDQuadraticDiscriminant ReceivedLineNewtonLoss SecondPrimeMobiusSections
open private X_sub_C_pow_dvd_of_X_pow_dvd_comp from
  ArkLib.Research.ProximityGap.Frontier.PrimeHDQuadraticDiscriminant
variable {K : Type*} [Field K]

def Supported (W d : ℕ) (P : K[X][X]) : Prop :=
  ∀ j, P.coeff j ≠ 0 → (P.coeff j).natDegree + j * d ≤ W

lemma chart_eval_nonzero (c x : K) (hx : x ≠ 0) (W : ℕ) (p : K[X])
    (hw : p.natDegree ≤ W) :
    (chart c W p).eval x = x ^ W * p.eval (c + x⁻¹) := by
  have h : c + x⁻¹ ≠ c := by simpa using inv_ne_zero hx
  have hh := chart_eval c (c + x⁻¹) h W p hw
  simpa using hh

lemma plane_eval_nonzero (c x y : K) (hx : x ≠ 0) (W d : ℕ) (P : K[X][X])
    (hw : Supported W d P) :
    (plane c W d P).eval₂ (evalRingHom x) y =
      x ^ W * P.eval₂ (evalRingHom (c + x⁻¹)) (y / x ^ d) := by
  classical
  rw [plane, eval₂_finsetSum, eval₂_eq_sum, sum_def, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [eval₂_monomial]
  change (chart c (W - j * d) (P.coeff j)).eval x * y ^ j = _
  have h := hw j (mem_support_iff.mp hj)
  rw [chart_eval_nonzero c x hx _ _ (by omega), div_pow, ← pow_mul]
  have he : W = (W - j * d) + d * j := by simpa [Nat.mul_comm]
      using (Nat.sub_add_cancel (show j * d ≤ W by omega)).symm
  conv_rhs => rw [he, pow_add]
  simp only [coe_evalRingHom]
  field_simp

lemma eq_of_eval_nonzero [Infinite K] (p q : K[X])
    (h : ∀ x : K, x ≠ 0 → p.eval x = q.eval x) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
  intro x hx
  exact h x (by simpa using hx.2)

lemma supported_taylor (W d : ℕ) (P : K[X][X]) (hw : Supported W d P) (y : K) :
    Supported W d (P.taylor (C y)) := by
  intro j hj
  have hdeg : ((P.taylor (C y)).coeff j).natDegree ≤ W - j * d := by
    rw [taylor_coeff, eval_eq_sum, sum_def]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [hasseDeriv_coeff]
    have hne : P.coeff (i + j) ≠ 0 := by
      intro hh
      have hn := mem_support_iff.mp hi
      simp [hasseDeriv_coeff, hh] at hn
    have h := hw (i + j) hne
    rw [← C_pow, show ((i + j).choose j : K[X]) = C ((i + j).choose j : K) by simp]
    have hn := natDegree_mul_C_le (C ((i + j).choose j : K) * P.coeff (i + j)) (y ^ i)
    have hn' := natDegree_C_mul_le ((i + j).choose j : K) (P.coeff (i + j))
    have hmul : j * d ≤ (i + j) * d := Nat.mul_le_mul_right d (Nat.le_add_left j i)
    omega
  have hjd : j * d ≤ W := by
    by_contra hn
    have hz : (P.taylor (C y)).coeff j = 0 := by
      rw [taylor_coeff, eval_eq_sum, sum_def]
      apply sum_eq_zero
      intro i hi
      rw [hasseDeriv_coeff]
      have hh : P.coeff (i + j) = 0 := by
        by_contra hne
        have h := hw (i + j) hne
        have hmul : j * d ≤ (i + j) * d := Nat.mul_le_mul_right d (Nat.le_add_left j i)
        omega
      simp [hh]
    exact hj hz
  omega

lemma eval₂_taylor (f : K[X] →+* K) (P : K[X][X]) (a : K[X]) (y : K) :
    (P.taylor a).eval₂ f y = P.eval₂ f (y + f a) := by
  rw [← eval_map, map_taylor, taylor_eval, eval_map]

lemma plane_taylor [Infinite K] (c y : K) (W d : ℕ) (P : K[X][X])
    (hw : Supported W d P) :
    plane c W d (P.taylor (C y)) = (plane c W d P).taylor (C y * X ^ d) := by
  ext j : 2
  apply eq_of_eval_nonzero
  intro x hx
  have he : (plane c W d (P.taylor (C y))).map (evalRingHom x) =
      ((plane c W d P).taylor (C y * X ^ d)).map (evalRingHom x) := by
    apply Polynomial.funext
    intro z
    simp only [eval_map]
    rw [plane_eval_nonzero c x z hx W d _ (supported_taylor W d P hw y),
      eval₂_taylor, eval₂_taylor, plane_eval_nonzero c x _ hx W d P hw]
    simp only [coe_evalRingHom, eval_C, eval_mul, eval_pow, eval_X]
    congr 2
    field_simp
  have hh := congrArg (fun f : K[X] => f.coeff j) he
  simpa only [coeff_map, coe_evalRingHom] using hh

lemma shift_value_first (P : K[X][X]) (x y : K) :
    shiftBi x y P = (P.taylor (C y)).map (compRingHom (C x + X)) := by
  simp only [shiftBi, taylor_apply, map_comp, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]
  simp only [coe_compRingHom, C_comp]
  rw [add_comm X (C (C y))]

lemma local_coeff_divisibility (P : K[X][X]) (x y : K) (r : ℕ)
    (hr : biMultGE x y P r) (j : ℕ) :
    (X - C x) ^ (r - j) ∣ (P.taylor (C y)).coeff j := by
  apply X_sub_C_pow_dvd_of_X_pow_dvd_comp
  have hh := (biMultGE_iff_X_pow_dvd x y P r).mp hr j
  rwa [shift_value_first, coeff_map] at hh

lemma chart_root_power (p : K[X]) (c a : K) (ha : a ≠ c) (D r : ℕ)
    (hD : p.natDegree ≤ D) (hr : (X - C a) ^ r ∣ p) :
    (X - C ((a - c)⁻¹)) ^ r ∣ chart c D p := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q, hq⟩ := hr
  have hn : q ≠ 0 := by
    intro h
    exact hp (by simpa only [h, mul_zero] using hq)
  have hpower : (X - C a : K[X]) ^ r ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  have hdeg : p.natDegree = r + q.natDegree := by
    rw [hq, natDegree_mul hpower hn, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hd : D = r + (D - r) := by omega
  rw [hq, hd, chart_mul c r (D - r) _ q (by simp [natDegree_pow]) (by omega)]
  have hpow : chart c r ((X - C a) ^ r) = chart c 1 (X - C a) ^ r := by
    exact (by simpa only [Nat.mul_one] using chart_pow c 1 r (X - C a) (by simp))
  rw [hpow]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow_of_dvd
  apply dvd_iff_isRoot.mpr
  change (chart c 1 (X - C a)).eval ((a - c)⁻¹) = 0
  rw [chart_eval c a ha 1 _ (by simp)]
  simp

lemma mult_iff_diagonal (P : K[X][X]) (x y : K) (r : ℕ) :
    biMultGE x y P r ↔ X ^ r ∣ diagonal (shiftBi x y P) := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i hi
    ext j
    by_cases hj : j ≤ i
    · have hh := diagonal_coeff (shiftBi x y P) (i - j) j
      rw [Nat.sub_add_cancel hj] at hh
      rw [hh]
      exact h _ _ (by omega)
    · rw [diagonal, coeff_swap, comp_C_mul_X_coeff, coeff_mul_X_pow']
      simp [show ¬ j ≤ i by omega]
  · intro h i j hij
    have hh := congrArg (fun f : K[X] => f.coeff j) (h (i + j) hij)
    simpa only [diagonal_coeff, coeff_zero] using hh

lemma mult_mul (P Q : K[X][X]) (x y : K) (r s : ℕ)
    (hP : biMultGE x y P r) (hQ : biMultGE x y Q s) :
    biMultGE x y (P * Q) (r + s) := by
  apply (mult_iff_diagonal _ _ _ _).mpr
  have hshift : shiftBi x y (P * Q) = shiftBi x y P * shiftBi x y Q := by
    simp [shiftBi, mul_comp]
  rw [hshift, diagonal_mul, pow_add]
  exact mul_dvd_mul ((mult_iff_diagonal _ _ _ _).mp hP) ((mult_iff_diagonal _ _ _ _).mp hQ)

lemma mult_C (p : K[X]) (x y : K) (r : ℕ) (hr : (X - C x) ^ r ∣ p) :
    biMultGE x y (C p) r := by
  obtain ⟨q, rfl⟩ := hr
  have hdiv : X ^ r ∣ (((X - C x) ^ r * q).comp (C x + X)) := by
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    rw [show C x + X - C x = (X : K[X]) by ring]
    exact dvd_mul_right _ _
  intro i j hij
  simp only [shiftBi, Polynomial.map_C, C_comp, coe_compRingHom]
  by_cases hj : j = 0
  · subst j
    rw [coeff_C_zero]
    exact (X_pow_dvd_iff.mp hdiv) i (by omega)
  · simp only [coeff_C, ite_eq_right hj, coeff_zero]

lemma mult_one_of_eval (P : K[X][X]) (x y : K)
    (h : P.eval₂ (evalRingHom x) y = 0) : biMultGE x y P 1 := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i; subst j
  rw [shift_value_first, coeff_map]
  change (((P.taylor (C y)).coeff 0).comp (C x + X)).coeff 0 = 0
  rw [coeff_zero_eq_eval_zero, eval_comp]
  simp only [eval_add, eval_C, eval_X, add_zero, taylor_coeff_zero]
  change (evalRingHom x) (P.eval (C y)) = 0
  rw [← eval₂_at_apply]
  simpa only [coe_evalRingHom, eval_C] using h

lemma mult_pow (P : K[X][X]) (x y : K) (j : ℕ) (h : biMultGE x y P 1) :
    biMultGE x y (P ^ j) j := by
  induction j with
  | zero => intro i j hij; omega
  | succ j ih => simpa only [pow_succ] using mult_mul (P ^ j) P x y j 1 ih h

lemma mult_sum {ι : Type*} (T : Finset ι) (P : ι → K[X][X]) (x y : K) (r : ℕ)
    (h : ∀ i ∈ T, biMultGE x y (P i) r) : biMultGE x y (∑ i ∈ T, P i) r := by
  intro i j hij
  simp only [shiftBi, Polynomial.map_sum, Polynomial.sum_comp, finsetSum_coeff]
  apply sum_eq_zero
  intro k hk
  exact h k hk i j hij

/-- Weighted Mobius transport preserves every mixed local order at a finite
site away from the chart center. The polynomial may have repeated factors. -/
theorem mult_plane [Infinite K] (P : K[X][X]) (c x y : K) (hx : x ≠ c)
    (W d r : ℕ) (hw : Supported W d P) (hr : biMultGE x y P r) :
    biMultGE ((x - c)⁻¹) (((x - c)⁻¹) ^ d * y) (plane c W d P) r := by
  let T := P.taylor (C y)
  let U := plane c W d T
  let β := (x - c)⁻¹
  let B : K[X][X] := X - C (C y * X ^ d)
  have hT := supported_taylor W d P hw y
  have he : plane c W d P = U.comp B := by
    dsimp only [U, T, B]
    rw [plane_taylor c y W d P hw, taylor_apply, comp_assoc]
    simp only [add_comp, X_comp, C_comp]
    rw [show X - C (C y * X ^ d) + C (C y * X ^ d) = (X : K[X][X]) by ring, comp_X]
  have hB : biMultGE β (β ^ d * y) B 1 := by
    apply mult_one_of_eval
    dsimp only [B]
    simp only [eval₂_sub, eval₂_X, eval₂_C, coe_evalRingHom, eval_mul, eval_C,
      eval_pow, eval_X]
    ring
  rw [he, comp_eq_sum_left]
  apply mult_sum
  intro j hj
  have hdeg : (T.coeff j).natDegree ≤ W - j * d := by
    by_cases hz : T.coeff j = 0
    · simp [hz]
    · have hh := hT j hz
      change (T.coeff j).natDegree + j * d ≤ W at hh
      omega
  have hd := chart_root_power (T.coeff j) c x hx (W - j * d) (r - j) hdeg
    (local_coeff_divisibility P x y r hr j)
  have hd' : (X - C β) ^ (r - j) ∣ U.coeff j := by
    rw [plane_coeff]
    exact hd
  have hh := mult_mul (C (U.coeff j)) (B ^ j) β (β ^ d * y) (r - j) j
    (mult_C _ _ _ _ hd') (mult_pow B _ _ j hB)
  intro a b hab
  exact hh a b (by omega)

#print axioms mult_plane
#print axioms chart_root_power
#print axioms mult_sum
#print axioms plane_taylor
#print axioms plane_eval_nonzero
end ArkLib.ProximityGap.Frontier.ReceivedLineChartOrder
