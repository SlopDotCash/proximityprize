/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Ring

/-!
# Differential avoidance at infinity

The coordinate test works in the ambient ring, with characteristic measured
in the quotient by the prime. The Taylor calculation is independent of any
characteristic bound and uses an indeterminate fixed by the derivation.
-/

namespace ProximityGap.DifferentialInfinity

open Finset

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (D : Derivation K R R)

/-- Differentiating the evaluation form shifts the coefficient list. -/
theorem differentiate_eval (t : R) (ht : D t = 1) (n : ℕ) (x : ℕ → R)
    (hx : ∀ i ≤ n, D (x i) = 0) :
    D (∑ i ∈ range (n + 1), x i * t ^ i) =
      ∑ i ∈ range n, ((↑(i + 1 : ℕ) : R) * x (i + 1)) * t ^ i := by
  rw [sum_range_succ', map_add, pow_zero, mul_one, hx 0 (Nat.zero_le _), add_zero, map_sum]
  apply sum_congr rfl
  intro i hi
  rw [D.leibniz, hx _ (mem_range.mp hi), D.leibniz_pow, ht]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, add_zero, mul_one]
  ring

/-- A stable prime containing the evaluation form contains all its coordinates,
provided the positive indices remain nonzero at the prime. -/
theorem coords_mem {P : Ideal R} (hp : P.IsPrime) (hs : ∀ a ∈ P, D a ∈ P)
    {t : R} (ht : D t = 1) (n : ℕ) (x : ℕ → R)
    (hc : ∀ i : ℕ, 0 < i → i < n → (i : R) ∉ P)
    (hx : ∀ i < n, D (x i) = 0) (he : ∑ i ∈ range n, x i * t ^ i ∈ P) :
    ∀ i < n, x i ∈ P := by
  induction n generalizing x with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    have hd := hs _ he
    rw [differentiate_eval D t ht n x (fun i hi => hx i (Nat.lt_succ_of_le hi))] at hd
    have tail (i : ℕ) (hi : i < n) : x (i + 1) ∈ P := by
      have h := ih (fun j => (↑(j + 1 : ℕ) : R) * x (j + 1))
        (fun j hj hj' => hc j hj (Nat.lt_succ_of_lt hj')) (by
          intro j hj
          simp only [D.leibniz, D.map_natCast, hx _ (Nat.succ_lt_succ hj), smul_zero,
            add_zero]) hd i hi
      exact (hp.mem_or_mem h).resolve_left (hc _ (Nat.succ_pos i) (Nat.succ_lt_succ hi))
    intro i hi
    cases i with
    | succ j => exact tail j (Nat.lt_of_succ_lt_succ hi)
    | zero =>
      rw [sum_range_succ', pow_zero, mul_one] at he
      refine (P.add_mem_iff_right ?_).mp he
      exact P.sum_mem (fun i hi => P.mul_mem_right _ (tail i (mem_range.mp hi)))

/-- At a projective point at infinity at least one coordinate survives.
In residue characteristic p this excludes the evaluation hyperplane for n ≤ p. -/
theorem avoids_eval {P : Ideal R} (hp : P.IsPrime) (hs : ∀ a ∈ P, D a ∈ P)
    {t : R} (ht : D t = 1) {n p : ℕ} [CharP (R ⧸ P) p] (hn : n ≤ p)
    (x : ℕ → R) (hx : ∀ i < n, D (x i) = 0) (hnz : ∃ i < n, x i ∉ P) :
    ∑ i ∈ range n, x i * t ^ i ∉ P := by
  intro he
  obtain ⟨i, hi, h⟩ := hnz
  refine h (coords_mem D hp hs ht n x ?_ hx he i hi)
  intro j hj hj' hm
  have hz := (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hm
  rw [map_natCast, CharP.cast_eq_zero_iff _ p] at hz
  exact (Nat.not_le_of_lt (hj'.trans_le hn)) (Nat.le_of_dvd hj hz)

/-- For a Taylor block in a parameter with derivative −1 only the last
coefficient contributes to the derivative. -/
theorem telescope (t : R) (ht : D t = -1) (n : ℕ) (c : ℕ → R)
    (hc : ∀ i < n, D (c i) = (↑(i + 1 : ℕ) : R) * c (i + 1)) :
    D (∑ i ∈ range (n + 1), c i * t ^ i) = D (c n) * t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, map_add, ih (fun i hi => hc i (Nat.lt_succ_of_lt hi)),
      hc n (Nat.lt_succ_self n), D.leibniz, D.leibniz_pow, ht]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring

open Polynomial

/-- The ordinary coefficients of the translated Taylor block are constants
when the next Taylor function vanishes. Here X denotes the fixed formal
indeterminate and t the element of the coefficient ring with derivative one. -/
theorem taylor_constants (d : Derivation ℤ R R) (t : R) (ht : d t = 1)
    (n : ℕ) (c : ℕ → R) (hc : ∀ i < n, d (c i) = (↑(i + 1 : ℕ) : R) * c (i + 1))
    (hz : c n = 0) (j : ℕ) :
    d ((∑ i ∈ range n, C (c i) * (X - C t) ^ i).coeff j) = 0 := by
  letI : Differential R := ⟨d⟩
  let δ : Derivation ℤ R[X] R[X] := Differential.mapCoeffs
  have hC (a : R) : δ (C a) = C (d a) := Differential.mapCoeffs_C a
  have hX : δ X = 0 := Differential.mapCoeffs_X
  have hu : δ (X - C t) = -1 := by rw [map_sub, hX, hC, ht, map_one, zero_sub]
  change (δ (∑ i ∈ range n, C (c i) * (X - C t) ^ i)).coeff j = 0
  cases n with
  | zero => simp
  | succ n =>
    have rec' (i : ℕ) (hi : i < n) :
        δ (C (c i)) = (↑(i + 1 : ℕ) : R[X]) * C (c (i + 1)) := by
      rw [hC, hc i (Nat.lt_succ_of_lt hi), map_mul, map_natCast]
    rw [telescope δ _ hu n (fun i => C (c i)) rec']
    rw [hC, hc n (Nat.lt_succ_self n), hz]
    simp

#print axioms taylor_constants
#print axioms avoids_eval
end ProximityGap.DifferentialInfinity
