/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # A rotation product cannot have the required expansion at zero

If a small rational function agrees with a large power to sufficiently
high order, its logarithmic derivative agrees identically. At the other
end of the polynomial the two degrees must then agree in the field.
-/

set_option autoImplicit false
namespace ProximityGap.McaNearFibers
open Polynomial

variable {K : Type*} [Field K]

private theorem euler (f : K[X]) :
    (X * derivative f).natDegree ≤ f.natDegree ∧
    (X * derivative f).coeff f.natDegree = f.leadingCoeff * (f.natDegree : K) := by
  by_cases hf : f.natDegree = 0
  · have h : derivative f = 0 := by rw [eq_C_of_natDegree_eq_zero hf]; simp
    simp [h, hf]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf
  constructor
  · have hd := natDegree_derivative_le f
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  · have lead : f.coeff (n+1) = f.leadingCoeff :=
      (congrArg f.coeff hn.symm).trans coeff_natDegree
    rw [hn, coeff_X_mul, coeff_derivative, lead, Nat.cast_succ]

private theorem top (f g : K[X]) :
    (X * derivative f * g).coeff (f.natDegree + g.natDegree) =
      f.leadingCoeff * (f.natDegree : K) * g.leadingCoeff := by
  have h := euler f
  by_cases he : (X * derivative f).natDegree = f.natDegree
  · rw [← h.2, ← he, coeff_mul_degree_add_degree, coeff_natDegree]
  · have h₁ := natDegree_mul_le (p := X * derivative f) (q := g)
    rw [← h.2, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem equalDegrees (f g : K[X]) (hf : f ≠ 0) (hg : g ≠ 0)
    (he : derivative f * g = derivative g * f) :
    (f.natDegree : K) = (g.natDegree : K) := by
  have h : X * derivative f * g = X * derivative g * f := by
    rw [mul_assoc, he, mul_assoc]
  have u := top f g
  rw [h, add_comm, top] at u
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hf)
    (leadingCoeff_ne_zero.mpr hg))
  calc
    _ = f.leadingCoeff * (f.natDegree : K) * g.leadingCoeff := by ring
    _ = g.leadingCoeff * (g.natDegree : K) * f.leadingCoeff := u.symm
    _ = _ := by ring

/-- The two sides of a short rational approximation to `h^n` must
have the same degree in the field once the contact is high enough. -/
theorem contact (h b c : K[X]) (n : ℕ) (hh : h ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (gap : h.natDegree + b.natDegree + c.natDegree < n-1)
    (close : X^n ∣ c - h^n*b) :
    ((h^n * b).natDegree : K) = (c.natDegree : K) := by
  let f := h^n*b
  let k := C (n : K) * derivative h * b + h * derivative b
  have eq : h*b*derivative f = k*f := by
    have hn : n ≠ 0 := by omega
    have e : h * h^(n-1) = h^n := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    unfold k f
    rw [derivative_mul, derivative_pow]
    calc
      _ = C (n : K) * derivative h * b^2 * (h * h^(n-1)) +
          h*derivative b * (h^n*b) := by ring
      _ = _ := by rw [e]; ring
  have low : (k*c-h*b*derivative c).natDegree ≤ h.natDegree+b.natDegree+c.natDegree := by
    have dh := (natDegree_derivative_le h).trans (Nat.sub_le _ _)
    have db := (natDegree_derivative_le b).trans (Nat.sub_le _ _)
    have dc := (natDegree_derivative_le c).trans (Nat.sub_le _ _)
    have dk : k.natDegree ≤ h.natDegree+b.natDegree := by
      unfold k
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le_of_le
          (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact dh)) le_rfl
      · exact natDegree_mul_le_of_le le_rfl db
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le dk le_rfl)
      (natDegree_mul_le_of_le natDegree_mul_le dc))
  have high : X^(n-1) ∣ k*c-h*b*derivative c := by
    have h₁ : X^(n-1) ∣ c-f := (pow_dvd_pow X (Nat.sub_le n 1)).trans close
    have h₂ : X^(n-1) ∣ derivative (c-f) := pow_sub_one_dvd_derivative_of_pow_dvd close
    have e : k*c-h*b*derivative c = k*(c-f)-h*b*derivative (c-f) := by
      rw [map_sub, mul_sub, mul_sub, eq]
      ring
    rw [e]
    exact (h₁.mul_left _).sub (h₂.mul_left _)
  have hc' : k*c=h*b*derivative c := by
    by_contra hn
    have hle := (natDegree_le_of_dvd high (sub_ne_zero.mpr hn)).trans low
    rw [natDegree_X_pow] at hle
    omega
  apply equalDegrees _ _ (mul_ne_zero (pow_ne_zero n hh) hb) hc
  apply mul_left_cancel₀ (mul_ne_zero hh hb)
  change h*b*(derivative f*c) = h*b*(derivative c*f)
  rw [← mul_assoc, eq, ← mul_assoc (h*b) (derivative c) f, ← hc']
  ring

/-- Numerical obstruction from the cubic divided difference. -/
theorem cubic (h b c : K[X]) (hh : h ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hpos : 0 < h.natDegree) (dh : h.natDegree ≤ 2)
    (db : b.natDegree ≤ 16) (dc : c.natDegree ≤ 16)
    (char : ∀ i j : ℕ, i ≤ 144 → j ≤ 144 → (i : K) = (j : K) → i = j) :
    ¬ X^64 ∣ c-h^64*b := by
  intro close
  have eq := contact h b c 64 hh hb hc (by omega) close
  rw [natDegree_mul (pow_ne_zero _ hh) hb, natDegree_pow] at eq
  have := char _ _ (by omega) (by omega) eq
  omega

/-- Too much contact between short polynomials after a shift by 256
would force their logarithmic derivatives to agree exactly. -/
theorem shift (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (dp : p.natDegree ≤ 60)
    (dq : q.natDegree ≤ 60)
    (char : ∀ i j : ℕ, i ≤ 316 → j ≤ 316 → (i : K) = (j : K) → i = j) :
    X * (derivative p*q - p*derivative q) - C (256 : K)*p*q ≠ 0 := by
  intro h
  have h1 := sub_eq_zero.mp h
  have he : X*derivative p*q - X*derivative q*p = C (256 : K)*(p*q) := by
    rw [← mul_assoc (C (256 : K)) p q, ← h1]
    ring
  have coeff := congrArg (fun a : K[X] => a.coeff (p.natDegree+q.natDegree)) he
  rw [coeff_sub, top, coeff_C_mul, coeff_mul_degree_add_degree,
    add_comm p.natDegree, top] at coeff
  have ht : (p.natDegree : K) = ((q.natDegree + 256 : ℕ) : K) := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (leadingCoeff_ne_zero.mpr hq))
    rw [Nat.cast_add, Nat.cast_ofNat]
    calc
      _ = p.leadingCoeff * (p.natDegree : K) * q.leadingCoeff := by ring
      _ = 256 * (p.leadingCoeff * q.leadingCoeff) +
          q.leadingCoeff * (q.natDegree : K) * p.leadingCoeff :=
        sub_eq_iff_eq_add.mp coeff
      _ = _ := by ring
  have := char _ _ (by omega) (by omega) ht
  omega

private theorem wDvd (a q u : K[X]) (h₁ : u ∣ a) (h₂ : u ∣ derivative a) :
    u ∣ X * (derivative a*q - a*derivative q) - C (256 : K)*a*q := by
  exact (((h₂.mul_right q).sub (h₁.mul_right (derivative q))).mul_left X).sub
    ((h₁.mul_left (C (256 : K))).mul_right q)

/-- A short two-block polynomial cannot contain a large 32nd power.
The Euler derivative loses only one copy of the putative divisor. -/
theorem noPower (p q r : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (dp : p.natDegree ≤ 60) (dq : q.natDegree ≤ 60)
    (gap : p.natDegree + q.natDegree < r.natDegree * 31)
    (char : ∀ i j : ℕ, i ≤ 316 → j ≤ 316 → (i : K) = (j : K) → i = j) :
    ¬ r^32 ∣ p + X^256*q := by
  let w (a : K[X]) := X * (derivative a*q - a*derivative q) - C (256 : K)*a*q
  have eq : w (p + X^256*q) = w p := by
    have e : X * (X : K[X])^(256-1) = X^256 := by
      rw [← pow_succ']
    have der : (X : K[X]) * derivative (X^256) = C (256 : K)*X^256 := by
      rw [derivative_X_pow, mul_left_comm, e, Nat.cast_ofNat]
    unfold w
    rw [map_add, derivative_mul]
    linear_combination q^2 * der
  have ne : w p ≠ 0 := shift p q hp hq dp dq char
  have low : (w p).natDegree ≤ p.natDegree + q.natDegree := by
    have e : w p = (X * derivative p * q - p * (X * derivative q)) -
        C (256 : K) * (p*q) := by unfold w; ring
    rw [e]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le
        (natDegree_mul_le_of_le (euler p).1 le_rfl)
        (natDegree_mul_le_of_le le_rfl (euler q).1))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_mul_le)
  intro dvd
  have big : r^31 ∣ w p := by
    have h₁ : r^31 ∣ p + X^256*q := (pow_dvd_pow r (by decide : 31 ≤ 32)).trans dvd
    have h₂ := pow_sub_one_dvd_derivative_of_pow_dvd
      (p := p + X^256*q) (q := r) (n := 32) dvd
    rw [show 32 - 1 = 31 from rfl] at h₂
    rw [← eq]
    exact wDvd (p + X^256*q) q (r^31) h₁ h₂
  have := (natDegree_le_of_dvd big ne).trans low
  rw [natDegree_pow] at this
  omega

/-- The cubic graph argument retains the full auxiliary space. -/
theorem cubicSpace {d n dim t : ℕ}
    (hd : 1 ≤ d ∧ d ≤ 6) (hn : n = (31 * ((d+1)/2)+1)/2)
    (hspace : 12*n ≤ dim + 8*n + 28*d)
    (hmatch : 8*t + dim ≤ 256 + 5*97 + n) : t ≤ 96 := by
  omega

#print axioms noPower
#print axioms cubicSpace
#print axioms shift
#print axioms equalDegrees
#print axioms contact
#print axioms cubic
end ProximityGap.McaNearFibers
