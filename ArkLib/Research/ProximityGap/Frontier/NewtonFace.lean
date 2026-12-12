/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonProfile
import ArkLib.Research.ProximityGap.Frontier.TraceForward

/-! # Exposed coefficients of a product at arbitrary finite slopes

Use the largest ordinate exponent at a tie for least scaled order.
At the sum of the selected exponents only one product of coefficients
can contribute. This obtains the contact constraint on every face
from actual bivariate polynomials.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K]

noncomputable def mixed (a : K) (F : K[X][X]) (u j : ℕ) : K :=
  (taylor a (F.coeff j)).coeff u

structure Face (a : K) (S i : ℕ) (F : K[X][X]) (u j : ℕ) : Prop where
  nonzero : mixed a F u j ≠ 0
  least : ∀ v k, mixed a F v k ≠ 0 → S*u+i*j ≤ S*v+i*k
  last : ∀ v k, mixed a F v k ≠ 0 → j < k → S*u+i*j < S*v+i*k

variable {a y : K} {F G : K[X][X]} {S i u j v k : ℕ}

theorem mixed_mul (a : K) (F G : K[X][X]) (r s : ℕ) :
    mixed a (F*G) r s =
      ∑ b ∈ antidiagonal s, ∑ c ∈ antidiagonal r,
        mixed a F c.1 b.1 * mixed a G c.2 b.2 := by
  simp only [mixed, coeff_mul, map_sum, finsetSum_coeff, taylor_mul]

private theorem contributes (h : mixed a (F*G) u j ≠ 0) :
    ∃ r s t l, r+s = u ∧ t+l = j ∧ mixed a F r t ≠ 0 ∧ mixed a G s l ≠ 0 := by
  rw [mixed_mul] at h
  obtain ⟨⟨t,l⟩,hb,hb'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨r,s⟩,hc,hc'⟩ := exists_ne_zero_of_sum_ne_zero hb'
  exact ⟨r,s,t,l,mem_antidiagonal.mp hc,mem_antidiagonal.mp hb,
    left_ne_zero_of_mul hc', right_ne_zero_of_mul hc'⟩

private theorem only_pair (hS : 0 < S) (hf : Face a S i F u j)
    (hg : Face a S i G v k) {r s t l : ℕ} (hu : r+s = u+v) (hj : t+l = j+k)
    (hn : mixed a F r t * mixed a G s l ≠ 0) :
    (r,s) = (u,v) ∧ (t,l) = (j,k) := by
  have h₁ := left_ne_zero_of_mul hn
  have h₂ := right_ne_zero_of_mul hn
  have h₃ := hf.least r t h₁
  have h₄ := hg.least s l h₂
  have h₅ := hf.last r t h₁
  have h₆ := hg.last s l h₂
  have he := congrArg (S * ·) hu
  have he' := congrArg (i * ·) hj
  simp only [mul_add] at he he'
  have ht : t = j := by omega
  have hl : l = k := by omega
  subst t l
  have hr : S*r = S*u := by omega
  have hr' := Nat.eq_of_mul_eq_mul_left hS hr
  have hs : s = v := by omega
  exact ⟨Prod.ext hr' hs, rfl⟩

theorem Face.mul (hf : Face a S i F u j) (hg : Face a S i G v k) (hS : 0 < S) :
    Face a S i (F*G) (u+v) (j+k) := by
  constructor
  · rw [mixed_mul, sum_eq_single_of_mem (j,k) (mem_antidiagonal.mpr rfl)]
    · rw [sum_eq_single_of_mem (u,v) (mem_antidiagonal.mpr rfl)]
      · exact mul_ne_zero hf.nonzero hg.nonzero
      · rintro ⟨r,s⟩ hrs hne
        by_contra hn
        exact hne (only_pair hS hf hg (mem_antidiagonal.mp hrs) rfl hn).1
    · rintro ⟨t,l⟩ htl hne
      apply sum_eq_zero
      rintro ⟨r,s⟩ hrs
      by_contra hn
      exact hne (only_pair hS hf hg (mem_antidiagonal.mp hrs) (mem_antidiagonal.mp htl) hn).2
  · intro d e hd
    obtain ⟨r,s,t,l,rfl,rfl,h₁,h₂⟩ := contributes hd
    have h₃ := hf.least r t h₁
    have h₄ := hg.least s l h₂
    simp only [mul_add]
    omega
  · intro d e hd hlt
    obtain ⟨r,s,t,l,rfl,rfl,h₁,h₂⟩ := contributes hd
    have h₃ := hf.least r t h₁
    have h₄ := hg.least s l h₂
    have h₅ := hf.last r t h₁
    have h₆ := hg.last s l h₂
    simp only [mul_add]
    omega

private theorem mixed_le {r t : ℕ} (h : mixed a F r t ≠ 0) :
    F.coeff t ≠ 0 ∧ (F.coeff t).rootMultiplicity a ≤ r := by
  have hn : F.coeff t ≠ 0 := by
    intro hz
    exact h (by simp [mixed,hz])
  refine ⟨hn, ?_⟩
  obtain ⟨P,hP⟩ := pow_rootMultiplicity_dvd (F.coeff t) a
  have hx : taylor a (X - C a) = X := by
    rw [map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  have hd : X ^ (F.coeff t).rootMultiplicity a ∣ taylor a (F.coeff t) := by
    refine ⟨taylor a P, ?_⟩
    conv_lhs => rw [hP, taylor_mul, taylor_pow, hx]
  by_contra! hlt
  exact h (X_pow_dvd_iff.mp hd r hlt)

theorem Diagram.face {x : ℕ → ℕ} (h : Diagram F a S x) (t : ℕ) :
    Face a S (t+1) F ((F.coeff (x t)).rootMultiplicity a) (x t) := by
  constructor
  · have hz := TraceCentre.content_term (a := a) (h.nonzero t) (q := 1) (by simp)
    rw [mul_one] at hz
    exact hz
  · intro r j hn
    obtain ⟨hj,hle⟩ := mixed_le hn
    exact (h.least t j hj).trans (Nat.add_le_add_right (Nat.mul_le_mul_left S hle) _)
  · intro r j hn hlt
    obtain ⟨hj,hle⟩ := mixed_le hn
    exact (h.last t j hj hlt).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left S hle) _)

theorem content_face (a : K) (S i : ℕ) {c : K[X]} (hc : c ≠ 0) :
    Face a S i (C c) (c.rootMultiplicity a) 0 := by
  constructor
  · have h := TraceCentre.content_term (a := a) hc (q := 1) (by simp)
    simpa [mixed] using h
  · intro r j hn
    obtain ⟨hj,hle⟩ := mixed_le hn
    have h0 : j = 0 := by simpa [coeff_C, hc] using hj
    subst j
    rw [coeff_C_zero] at hle
    exact Nat.add_le_add_right (Nat.mul_le_mul_left S hle) _
  · intro r j hn hlt
    have h0 := (mixed_le hn).1
    simp [coeff_C, hlt.ne'] at h0

theorem Face.pow (hf : Face a S i F u j) (hS : 0 < S) (n : ℕ) :
    Face a S i (F^n) (n*u) (n*j) := by
  induction n with
  | zero =>
    have ho : (1 : K[X]).rootMultiplicity a = 0 :=
      rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
    simpa [ho] using content_face a S i (c := 1) one_ne_zero
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hf hS

open TraceBands TraceBands.Forward

/-- Mixed-order contact inequality from any two polynomial groups at
the same slope. The groups may themselves be products of arbitrary
multiplicities by Face.mul and Face.pow. -/
theorem exposed_contact {B : Key → K[X][X]} {e : Key} {c : K[X]} {g : ℕ}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1)
    (hmin : ∀ b ∈ Forward.support, wt b = 8 → len b < len e → B b = 0)
    (hcontact : Contact B a y g) (hb : B e = C c * (F * G))
    (hc : c ≠ 0) (hS : 0 < S)
    (hf : Face a S i (taylor (C y) F) u j)
    (hg : Face a S i (taylor (C y) G) v k) :
    g + loss (len e) (c.rootMultiplicity a + (u+v)) ≤
      j+k+len e+(c.rootMultiplicity a+(u+v)) := by
  have h := (content_face a S i hc).mul (hf.mul hg hS) hS
  have hn : translated B a y e (c.rootMultiplicity a + (u+v)) (j+k) ≠ 0 := by
    unfold translated
    rw [hb, taylor_mul, taylor_C, taylor_mul]
    simpa only [zero_add, mixed] using h.nonzero
  exact length_of_contact hchar hw hr hmin hcontact hn

#print axioms Face.mul
#print axioms Diagram.face
#print axioms exposed_contact

end ProximityGap.NewtonSylvester
