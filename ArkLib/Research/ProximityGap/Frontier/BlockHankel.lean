/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HankelMultiplicity
import Mathlib.Tactic.Ring

/-!
# One recurrence across several Taylor blocks

Different columns may come from different sequences, even with
different offsets. A single denominator controls the multiplicity of
the whole determinant. The last theorem specializes to four blocks of
width 3s and a common recurrence of order 6s.
-/

set_option autoImplicit false
namespace ProximityGap.BlockHankel

open Finset Matrix HankelMultiplicity

variable {R : Type*} [CommRing R] {r h : ℕ}

/-- Rows are Taylor coefficients. Each column has its own sequence. -/
def matrix (a : Fin r → ℕ → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => a j i.val

/-- The convolution runs in the row direction of the block matrix. -/
theorem entry (a : Fin r → ℕ → R) (d : ℕ → R) (i j : Fin r) :
    ((matrix a)ᵀ * convolution (r := r) d) i j =
      ∑ t ∈ range (j.val + 1), d t * a i (j.val - t) := by
  have hz : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have he := HankelMultiplicity.entry (a i) d 0 (⟨0, hz⟩ : Fin r) j
  simpa [Matrix.mul_apply, matrix, hankel] using he

/-- Over any commutative ring, a common recurrence modulo I contributes
one factor of I for each row at and beyond the recurrence order. -/
theorem shared (I : Ideal R) (a : Fin r → ℕ → R) (d : ℕ → R)
    (hr : h < r) (hd : d 0 = 1) (hdeg : ∀ t, h < t → d t = 0)
    (hrec : ∀ i m, h ≤ m → m < r →
      (∑ t ∈ range (h + 1), d t * a i (m - t)) ∈ I) :
    (matrix a).det ∈ I ^ (r - h) := by
  let s : Finset (Fin r) := Ici ⟨h, hr⟩
  have hc : s.card = r - h := Fin.card_Ici _
  rw [← hc, ← Matrix.det_transpose, ← mul_one (matrix a)ᵀ.det,
    ← det_convolution (r := r) d hd, ← Matrix.det_mul]
  apply columns
  intro i j hj
  have hj' : (⟨h, hr⟩ : Fin r) ≤ j := mem_Ici.mp hj
  change h ≤ j.val at hj'
  rw [entry, ← sum_subset (range_mono (Nat.succ_le_succ hj')) (by
    intro t _ ht
    have hlt : h < t := by simp only [mem_range] at ht; omega
    rw [hdeg t hlt, zero_mul])]
  exact hrec i j.val hj' j.isLt

/-- Arbitrarily interleave the shifted columns of a family of sequences. -/
theorem shifted {ι : Type*} (I : Ideal R) (a : ι → ℕ → R) (d : ℕ → R)
    (label : Fin r → ι) (offset : Fin r → ℕ)
    (hr : h < r) (hd : d 0 = 1) (hdeg : ∀ t, h < t → d t = 0)
    (hrec : ∀ i m, h ≤ m → m < r + offset i →
      (∑ t ∈ range (h + 1), d t * a (label i) (m - t)) ∈ I) :
    (matrix fun i m => a (label i) (m + offset i)).det ∈ I ^ (r - h) := by
  apply shared I _ d hr hd hdeg
  intro i m hm hm'
  have he := hrec i (m + offset i) (by omega) (by omega)
  have hs : (∑ t ∈ range (h + 1), d t * a (label i) (m - t + offset i)) =
      ∑ t ∈ range (h + 1), d t * a (label i) (m + offset i - t) := by
    apply sum_congr rfl
    intro t ht
    simp only [mem_range] at ht
    rw [show m - t + offset i = m + offset i - t by omega]
  exact hs.symm ▸ he

/-- For deficit threshold U = 2s, the four observables have a common
padded denominator of degree at most 3U. No rank hypothesis is needed. -/
theorem four (I : Ideal R) (a : ℕ → ℕ → R) (d : ℕ → R) {s : ℕ} (hs : 0 < s)
    (hd : d 0 = 1) (hdeg : ∀ t, 6*s < t → d t = 0)
    (hrec : ∀ j m, j < 4 → 6*s ≤ m → m < 15*s - 1 →
      (∑ t ∈ range (6*s + 1), d t * a j (m - t)) ∈ I) :
    (matrix fun (i : Fin (12*s)) m =>
      a (i.val / (3*s)) (m + i.val % (3*s))).det ∈ I ^ (6*s) := by
  have h := shifted (h := 6*s) I a d (fun i : Fin (12*s) => i.val / (3*s))
    (fun i => i.val % (3*s)) (by omega) hd hdeg
  rw [show 12*s - 6*s = 6*s by omega] at h
  apply h
  intro i m hm hu
  have hm' := Nat.mod_lt i.val (by omega : 0 < 3*s)
  exact hrec _ m ((Nat.div_lt_iff_lt_mul (by omega : 0 < 3*s)).mpr (by omega))
    hm (by omega)

/-- The clearing level and multiplicity give cost 15s+4, below 8U+2
for U = 2s and s greater than two. -/
theorem cost {s : ℕ} (hs : 2 < s) :
    10 * (3*s)^2 + 8 * (3*s) = (6*s) * (15*s+4) ∧ 15*s+4 < 8*(2*s)+2 := by
  constructor
  · ring
  · omega

#print axioms shared
#print axioms shifted
#print axioms four
#print axioms cost

end ProximityGap.BlockHankel
