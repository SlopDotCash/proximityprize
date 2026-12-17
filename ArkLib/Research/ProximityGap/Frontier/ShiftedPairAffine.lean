/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Recovering the puncture in the supplied coordinates

The received pair can have many components and arbitrary codeword
translations. The component that carries the ordinary support can differ
from the one that detects the hole. A single quadratic relation still
recovers both the hole and the original direction.
-/

set_option autoImplicit false
noncomputable section
open Polynomial
namespace ProximityGap.ShiftedPairAffine

variable {F I J : Type*} [Field F]

/-- First argument is the linear coefficient. -/
def affine (b c : F) : F[X] := C b * X + C c

private theorem deg_affine (b c : F) : (affine b c).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le (by simpa using (natDegree_mul_le (p := C b) (q := X)))
    (by simp)

private theorem deg_mix {b c : F} {p q : F[X]} (hp : p.natDegree ≤ 2)
    (hq : q.natDegree ≤ 2) : (C b * p + C c * q).natDegree ≤ 2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (natDegree_mul_le.trans (by simpa using hp))
  · exact (natDegree_mul_le.trans (by simpa using hq))

/-- An affine mixing sends the multiplier pair to (A, -XA).
The determinant gives the inverse without dividing polynomial coefficients. -/
theorem inverse_direction (b c d e : F) (p q : F[X])
    (h : p * affine b c + q * affine d e = 0) :
    let A := C b * p + C d * q
    C (b*e-c*d) * p = affine d e * A ∧
    C (b*e-c*d) * q = -(affine b c * A) ∧
    A * X = -(C c * p + C e * q) := by
  dsimp only
  unfold affine at *
  simp only [map_sub, map_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (C d * X + C e) * (C b * p + C d * q) -
          C d * (p * (C b * X + C c) + q * (C d * X + C e)) := by ring
      _ = _ := by rw [h, mul_zero, sub_zero]
  · calc
      _ = -((C b * X + C c) * (C b * p + C d * q)) +
          C b * (p * (C b * X + C c) + q * (C d * X + C e)) := by ring
      _ = _ := by rw [h, mul_zero, add_zero]
  · apply eq_neg_of_add_eq_zero_left
    calc
      _ = p * (C b * X + C c) + q * (C d * X + C e) := by ring
      _ = 0 := h

/-- A relation modulo the code can first be stripped of every codeword translation. -/
theorem strip_translation {k : ℕ} (x u v : I → F) (hx : Function.Injective x)
    (Z : Finset I) (hz : k+2 ≤ Z.card) (A B R p q : F[X])
    (ha : A.natDegree < k) (hb : B.natDegree < k) (hr : R.natDegree < k+2)
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2)
    (hZ : ∀ i ∈ Z, u i = A.eval (x i) ∧ v i = B.eval (x i))
    (hrel : ∀ i, p.eval (x i) * u i + q.eval (x i) * v i = R.eval (x i)) :
    ∀ i, p.eval (x i) * (u i - A.eval (x i)) +
        q.eval (x i) * (v i - B.eval (x i)) = 0 := by
  have h : p*A + q*B = R := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : Z => x i.val) (hx.comp Subtype.val_injective)
    · intro i
      simpa only [eval_add, eval_mul, (hZ i i.property).1, (hZ i i.property).2] using hrel i
    · rw [Fintype.card_coe]
      have := natDegree_add_le (p*A) (q*B)
      have h₁ := natDegree_mul_le (p := p) (q := A)
      have h₂ := natDegree_mul_le (p := q) (q := B)
      omega
  intro i
  have hi := hrel i
  rw [← h, eval_add, eval_mul, eval_mul] at hi
  calc
    _ = p.eval (x i) * u i + q.eval (x i) * v i -
        (p.eval (x i) * A.eval (x i) + q.eval (x i) * B.eval (x i)) := by ring
    _ = 0 := sub_eq_zero.mpr hi

/-- Every nonzero common quadratic relation recovers the actual affine
direction and puncture in the original coordinates, up to a common unit. -/
theorem recover {k : ℕ} (x : I → F) (hx : Function.Injective x)
    (u v : J → I → F) (A B R : J → F[X]) (p q : F[X])
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) (hnon : p ≠ 0 ∨ q ≠ 0)
    (hdeg : ∀ j, (A j).natDegree < k ∧ (B j).natDegree < k ∧ (R j).natDegree < k+2)
    (Z E : Finset I) (hz : k+2 ≤ Z.card) (he : 4 ≤ E.card)
    (hZ : ∀ j, ∀ i ∈ Z, u j i = (A j).eval (x i) ∧ v j i = (B j).eval (x i))
    (b c d e : F) (hdet : b*e-c*d ≠ 0)
    (active off : J) (a : I) (w : I → F)
    (hE : ∀ i ∈ E, w i ≠ 0 ∧
      u active i - (A active).eval (x i) = (affine b c).eval (x i) * w i ∧
      v active i - (B active).eval (x i) = (affine d e).eval (x i) * w i)
    (hoff : (affine d e).eval (x a) * (u off a - (A off).eval (x a)) -
      (affine b c).eval (x a) * (v off a - (B off).eval (x a)) ≠ 0)
    (hrel : ∀ j i, p.eval (x i) * u j i + q.eval (x i) * v j i = (R j).eval (x i)) :
    ∃ t : F, t ≠ 0 ∧ p = affine d e * ((X - C (x a)) * C t) ∧
      q = -(affine b c * ((X - C (x a)) * C t)) := by
  have clean (j : J) := strip_translation x (u j) (v j) hx Z hz (A j) (B j) (R j) p q
    (hdeg j).1 (hdeg j).2.1 (hdeg j).2.2 hp hq (hZ j) (hrel j)
  have h : p * affine b c + q * affine d e = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : E => x i.val) (hx.comp Subtype.val_injective)
    · intro i
      obtain ⟨hne, hu, hv⟩ := hE i i.property
      have hi := clean active i
      rw [hu, hv, ← mul_assoc, ← mul_assoc, ← add_mul] at hi
      rw [eval_add, eval_mul, eval_mul]
      exact (mul_eq_zero.mp hi).resolve_right hne
    · rw [Fintype.card_coe]
      have h₁ := natDegree_mul_le (p := p) (q := affine b c)
      have h₂ := natDegree_mul_le (p := q) (q := affine d e)
      have h₃ := natDegree_add_le (p * affine b c) (q * affine d e)
      have h₄ := deg_affine b c
      have h₅ := deg_affine d e
      omega
  let D := b*e-c*d
  let L := C b * p + C d * q
  obtain ⟨h₁,h₂,h₃⟩ := inverse_direction b c d e p q h
  change C D * p = affine d e * L at h₁
  change C D * q = -(affine b c * L) at h₂
  change L * X = _ at h₃
  have hd : C D ≠ 0 := C_ne_zero.mpr hdet
  have hL : L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h₁
    rw [h0, mul_zero, neg_zero] at h₂
    exact hnon.elim (fun h => h ((mul_eq_zero.mp h₁).resolve_left hd))
      (fun h => h ((mul_eq_zero.mp h₂).resolve_left hd))
  have ha : L.IsRoot (x a) := by
    have h₁' := congrArg (eval (x a)) h₁
    have h₂' := congrArg (eval (x a)) h₂
    simp only [eval_mul, eval_C, eval_neg] at h₁' h₂'
    have hi := congrArg (fun z => D * z) (clean off a)
    simp only [mul_add, ← mul_assoc, h₁', h₂', mul_zero, neg_mul] at hi
    have hh : L.eval (x a) * ((affine d e).eval (x a) * (u off a - (A off).eval (x a)) -
        (affine b c).eval (x a) * (v off a - (B off).eval (x a))) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_comm (L.eval (x a)),
        mul_comm (L.eval (x a)), sub_eq_add_neg]
      exact hi
    exact (mul_eq_zero.mp hh).resolve_right hoff
  obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr ha
  have ht0 : t ≠ 0 := by
    intro h0
    exact hL (by rw [ht, h0, mul_zero])
  have hdeg' : (L*X).natDegree ≤ 2 := by
    rw [h₃, natDegree_neg]
    exact deg_mix hp hq
  rw [natDegree_mul_X hL, ht, natDegree_mul (X_sub_C_ne_zero (x a)) ht0, natDegree_X_sub_C]
    at hdeg'
  have ht' := eq_C_of_natDegree_eq_zero (p := t) (by omega)
  have hn : t.coeff 0 ≠ 0 := by
    intro h0
    exact ht0 (by rw [ht', h0, map_zero])
  have hc : C (t.coeff 0 / D) * C D = t := by
    rw [← map_mul, div_mul_cancel₀ _ hdet]
    exact ht'.symm
  have hfinal : L = (X - C (x a)) * (C (t.coeff 0 / D) * C D) := by rw [hc, ht]
  refine ⟨t.coeff 0 / D, div_ne_zero hn hdet, ?_, ?_⟩
  · apply mul_right_injective₀ hd
    change C D * p = _
    rw [h₁, hfinal]
    ring
  · apply mul_right_injective₀ hd
    change C D * q = _
    rw [h₂, hfinal]
    ring

/-- The recovered pair really yields a simultaneous nonzero relation in
the supplied coordinates. Each row may use its own ordinary word. -/
theorem supply {k : ℕ} (x : I → F) (u v : J → I → F) (A B : J → F[X])
    (hdeg : ∀ j, (A j).natDegree < k ∧ (B j).natDegree < k)
    (b c d e : F) (hdet : b*e-c*d ≠ 0) (a : I) (w : J → I → F)
    (hline : ∀ j i, i ≠ a →
      u j i - (A j).eval (x i) = (affine b c).eval (x i) * w j i ∧
      v j i - (B j).eval (x i) = (affine d e).eval (x i) * w j i) :
    let p := affine d e * (X - C (x a))
    let q := -(affine b c * (X - C (x a)))
    p.natDegree ≤ 2 ∧ q.natDegree ≤ 2 ∧ (p ≠ 0 ∨ q ≠ 0) ∧
      ∀ j, ∃ R : F[X], R.natDegree < k+2 ∧
        ∀ i, p.eval (x i) * u j i + q.eval (x i) * v j i = R.eval (x i) := by
  intro p q
  have bound (r s : F) : (affine r s * (X - C (x a))).natDegree ≤ 2 := by
    have h := natDegree_mul_le (p := affine r s) (q := X - C (x a))
    rw [natDegree_X_sub_C] at h
    have := deg_affine r s
    omega
  have hp : p.natDegree ≤ 2 := bound d e
  have hq : q.natDegree ≤ 2 := by
    unfold q
    rw [natDegree_neg]
    exact bound b c
  refine ⟨hp, hq, Or.inl ?_, ?_⟩
  · apply mul_ne_zero _ (X_sub_C_ne_zero _)
    intro hz
    have he : e = 0 := by simpa [affine] using congrArg (eval 0) hz
    have hd : d = 0 := by simpa [affine, he] using congrArg (eval 1) hz
    exact hdet (by rw [he, hd]; ring)
  · intro j
    refine ⟨p * A j + q * B j, ?_, ?_⟩
    · have h₁ := natDegree_mul_le (p := p) (q := A j)
      have h₂ := natDegree_mul_le (p := q) (q := B j)
      have h₃ := natDegree_add_le (p * A j) (q * B j)
      obtain ⟨ha,hb⟩ := hdeg j
      omega
    · intro i
      by_cases hi : i = a
      · simp [hi, p, q]
      obtain ⟨hu,hv⟩ := hline j i hi
      rw [sub_eq_iff_eq_add.mp hu, sub_eq_iff_eq_add.mp hv]
      simp only [p, q, eval_mul, eval_add, eval_neg]
      ring

#print axioms supply
#print axioms strip_translation
#print axioms inverse_direction
#print axioms recover
end ProximityGap.ShiftedPairAffine
