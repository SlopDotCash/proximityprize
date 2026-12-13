/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Lowest powers in a determinant with repeated frequency blocks

The columns with the same frequency form a block. Selecting the same
derivative order twice in that block kills a determinant. For an
indeterminate representing the inverse frequency parameter, this
bounds the lowest possible power and identifies its coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetBlocks

open Finset Polynomial Matrix
variable {ι β R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [CommRing R]

/-- Number of columns having the same frequency. -/
def size (block : ι → β) (i : ι) : ℕ :=
  #{j | block j = block i}

/-- Number of strictly smaller orders within one block. -/
def before (block : ι → β) (a : ι → ℕ) (i : ι) : ℕ :=
  #{j | block j = block i ∧ a j < a i}

/-- Distinct orders on columns having the same frequency. -/
def Separated (block : ι → β) (a : ι → ℕ) : Prop :=
  ∀ i j, block i = block j → a i = a j → i = j

omit [DecidableEq ι] in
theorem before_le {block : ι → β} {a : ι → ℕ}
    (ha : Separated block a) (i : ι) : before block a i ≤ a i := by
  let S := univ.filter fun j => block j = block i ∧ a j < a i
  have hinj : Set.InjOn a S := by
    intro x hx y hy e
    exact ha x y ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) e
  have hsub : S.image a ⊆ range (a i) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (mem_filter.mp hx).2.2
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at h
  exact h

omit [DecidableEq ι] in
theorem before_lt_size (block : ι → β) (a : ι → ℕ) (i : ι) :
    before block a i < size block i := by
  apply card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1⟩
  · intro h
    have hi := h (show i ∈ univ.filter (fun j => block j = block i) by simp)
    simp at hi

/-- Each unordered pair of distinct columns in a common block contributes once. -/
theorem twice_sum_before {block : ι → β} {a : ι → ℕ} (ha : Separated block a) :
    (∑ i, before block a i) + (∑ i, before block a i) =
      ∑ i, ∑ j, if block j = block i ∧ i ≠ j then 1 else 0 := by
  simp only [before, card_filter]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : block j = block i
  · by_cases hij : i = j
    · subst j
      simp
    · have hn : a i ≠ a j := fun eq => hij (ha i j he.symm eq)
      rcases lt_or_gt_of_ne hn with h | h
      · simp [he, hij, h, h.not_gt]
      · simp [he, hij, h, h.not_gt]
  · simp [he, Ne.symm he]

/-- An enumeration o takes consecutive values starting at zero in each block. -/
structure Enumeration (block : ι → β) (o : ι → ℕ) : Prop where
  sep : Separated block o
  full : ∀ i, o i = before block o i

omit [DecidableEq ι] in
theorem min_order {block : ι → β} {a o : ι → ℕ}
    (ho : Enumeration block o) (ha : Separated block a) :
    (∑ i, o i) ≤ ∑ i, a i := by
  classical
  have he : (∑ i, before block a i) = ∑ i, before block o i := by
    have h := (twice_sum_before ha).trans (twice_sum_before ho.sep).symm
    omega
  have hf := sum_congr (s₁ := univ) rfl (fun i _ => ho.full i)
  rw [hf, ← he]
  exact sum_le_sum fun i _ => before_le ha i

omit [DecidableEq ι] in
theorem min_order_strict {block : ι → β} {a o : ι → ℕ}
    (ho : Enumeration block o) (ha : Separated block a)
    (extra : ∃ i, size block i ≤ a i) :
    (∑ i, o i) < ∑ i, a i := by
  classical
  have he : (∑ i, before block a i) = ∑ i, before block o i := by
    have h := (twice_sum_before ha).trans (twice_sum_before ho.sep).symm
    omega
  have hf : (∑ i, o i) = ∑ i, before block o i := sum_congr rfl fun i _ => ho.full i
  rw [hf, ← he]
  obtain ⟨i,hi⟩ := extra
  exact sum_lt_sum (fun j _ => before_le ha j)
    ⟨i,mem_univ _,lt_of_lt_of_le (before_lt_size block a i) hi⟩

/-- Expand the determinant by choosing one term per column. -/
theorem det_column_sums {κ : Type*} [Fintype κ] (v : ι → ι → κ → R) :
    (Matrix.of fun i j => ∑ s, v i j s).det =
      ∑ a : ι → κ, (Matrix.of fun i j => v i j (a j)).det := by
  classical
  simp only [det_apply', Matrix.of_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [sum_comm]

/-- Cauchy--Binet expansion, with the derivative order recorded as a power of X. -/
def jets (block : ι → β) (u : ι → β → ℕ → R) (f : ι → ℕ → R) (d : ℕ) :
    Matrix ι ι R[X] :=
  Matrix.of fun i j => ∑ s : Fin d, X ^ s.val * C (f j s.val * u i (block j) s.val)

def term (block : ι → β) (u : ι → β → ℕ → R) (f : ι → ℕ → R) (a : ι → ℕ) : R :=
  (∏ j, f j (a j)) * (Matrix.of fun i j => u i (block j) (a j)).det

omit [DecidableEq β] in
theorem jets_expansion (block : ι → β) (u : ι → β → ℕ → R) (f : ι → ℕ → R) (d : ℕ) :
    (jets block u f d).det =
      ∑ a : ι → Fin d, X ^ (∑ j, (a j).val) * C (term block u f fun j => (a j).val) := by
  classical
  unfold jets
  rw [det_column_sums (fun i j (s : Fin d) => X ^ s.val * C (f j s.val * u i (block j) s.val))]
  apply sum_congr rfl
  intro a _
  let M := Matrix.of fun i j => u i (block j) (a j).val
  have hm : (Matrix.of fun i j => X ^ (a j).val * C (f j (a j).val * u i (block j) (a j).val)) =
      Matrix.of (fun i j => (X ^ (a j).val * C (f j (a j).val)) * M.map C i j) := by
    ext i j : 1
    simp only [M, of_apply, Matrix.map_apply, map_mul]
    ring
  rw [hm, det_mul_row, prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod]
  change _ * (C.mapMatrix M).det = _ * C (_ * M.det)
  rw [← RingHom.map_det, map_mul, mul_assoc]

omit [DecidableEq β] in
theorem term_zero {block : ι → β} (u : ι → β → ℕ → R) (f : ι → ℕ → R) (a : ι → ℕ)
    (h : ¬Separated block a) : term block u f a = 0 := by
  unfold Separated at h
  push Not at h
  obtain ⟨i,j,he,ha,hij⟩ := h
  unfold term
  rw [det_zero_of_column_eq hij (by intro k; simp [he,ha]), mul_zero]

/-- No power below the sum of the within-block ranks can occur. -/
theorem jets_order {block : ι → β} {o : ι → ℕ} (ho : Enumeration block o)
    (u : ι → β → ℕ → R) (f : ι → ℕ → R) (d : ℕ) :
    X ^ (∑ i, o i) ∣ (jets block u f d).det := by
  classical
  rw [jets_expansion]
  apply dvd_sum
  intro a _
  by_cases h : Separated block (fun j => (a j).val)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow X (min_order ho h)) _
  · rw [term_zero u f _ h, map_zero, mul_zero]
    exact dvd_zero _

/-- Keep the derivative orders below the size of their own block. -/
def cut (block : ι → β) (f : ι → ℕ → R) (j : ι) (s : ℕ) : R :=
  if s < size block j then f j s else 0

theorem truncation {block : ι → β} {o : ι → ℕ} (ho : Enumeration block o)
    (u : ι → β → ℕ → R) (f : ι → ℕ → R) (d : ℕ) :
    (jets block u f d).det.coeff (∑ i, o i) =
      (jets block u (cut block f) d).det.coeff (∑ i, o i) := by
  classical
  rw [jets_expansion, jets_expansion, finsetSum_coeff, finsetSum_coeff]
  apply sum_congr rfl
  intro a _
  by_cases ha : Separated block fun j => (a j).val
  · by_cases hi : ∃ i, size block i ≤ (a i).val
    · have h := min_order_strict ho ha hi
      rw [coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_right h.not_ge, ite_eq_right h.not_ge]
    · push Not at hi
      have eq : term block u (cut block f) (fun j => (a j).val) =
          term block u f (fun j => (a j).val) := by
        unfold term
        simp only [cut, hi, ite_true]
      rw [eq]
  · rw [term_zero u f _ ha, term_zero u (cut block f) _ ha]

omit [DecidableEq ι] in
theorem sum_orders {block : ι → β} {o : ι → ℕ} (ho : Enumeration block o)
    (j : ι) (g : ℕ → R) :
    (∑ i ∈ univ.filter (fun i => block i = block j), g (o i)) =
      ∑ s ∈ range (size block j), g s := by
  classical
  let S := univ.filter fun i => block i = block j
  have inj : Set.InjOn o S := by
    intro x hx y hy h
    exact ho.sep x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  have hs : S.image o = range (size block j) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have he := (mem_filter.mp hi).2
      have hl := before_lt_size block o i
      rw [← ho.full i] at hl
      exact mem_range.mpr (by simpa only [size, he] using hl)
    · rw [card_image_of_injOn inj, card_range]
      exact le_rfl
  rw [← hs, sum_image inj]

/-- The first determinant is the confluent Vandermonde when u is the
coefficient of a divided derivative of a monomial. -/
def interpolation (block : ι → β) (o : ι → ℕ) (u : ι → β → ℕ → R) : Matrix ι ι R :=
  Matrix.of fun i j => u i (block j) (o j)

/-- The within-block derivative table. -/
def derivatives (block : ι → β) (o : ι → ℕ) (f : ι → ℕ → R) : Matrix ι ι R :=
  Matrix.of fun i j => if block i = block j then f j (o i) else 0

theorem factor_cut {block : ι → β} {o : ι → ℕ} (ho : Enumeration block o)
    (u : ι → β → ℕ → R) (f : ι → ℕ → R) :
    jets block u (cut block f) (Fintype.card ι) =
      C.mapMatrix (interpolation block o u) *
        (Matrix.of fun i j => X ^ o i * C (derivatives block o f i j)) := by
  classical
  ext i j : 1
  let g := fun s => X ^ s * C (f j s * u i (block j) s)
  change (∑ s : Fin (Fintype.card ι),
    X ^ s.val * C (cut block f j s.val * u i (block j) s.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun s => X ^ s * C (cut block f j s * u i (block j) s))]
  have hsize : size block j ≤ Fintype.card ι := card_le_univ _
  have eq : (∑ s ∈ range (Fintype.card ι), X ^ s * C (cut block f j s * u i (block j) s)) =
      ∑ s ∈ range (size block j), g s := by
    rw [← sum_subset (range_mono hsize)
      (f := fun s => X ^ s * C (cut block f j s * u i (block j) s))
      (by intro s _ hs; simp [cut, show ¬s < size block j from fun h => hs (mem_range.mpr h)])]
    apply sum_congr rfl
    intro s hs
    simp only [g, cut, mem_range.mp hs, ite_true]
  rw [eq, ← sum_orders ho j g, sum_filter, Matrix.mul_apply]
  apply sum_congr rfl
  intro a _
  change _ = C (u i (block a) (o a)) * (X ^ o a * C (if block a = block j then f j (o a) else 0))
  by_cases he : block a = block j
  · simp only [g, he, ite_true, map_mul]
    ring
  · simp [he]

/-- The lowest allowed coefficient is the product of two ordinary determinants.
It is nonzero whenever both matrices are nonsingular over a domain. -/
theorem first_coefficient {block : ι → β} {o : ι → ℕ} (ho : Enumeration block o)
    (u : ι → β → ℕ → R) (f : ι → ℕ → R) :
    (jets block u f (Fintype.card ι)).det.coeff (∑ i, o i) =
      (interpolation block o u).det * (derivatives block o f).det := by
  rw [truncation ho, factor_cut ho, det_mul, ← RingHom.map_det]
  let A := derivatives block o f
  change (C _ * (Matrix.of fun i j => X ^ o i * (C.mapMatrix A) i j).det).coeff _ = _
  rw [det_mul_column, prod_pow_eq_pow_sum, ← RingHom.map_det, coeff_C_mul]
  simp [A]

#print axioms first_coefficient
#print axioms min_order_strict
#print axioms jets_expansion
#print axioms jets_order

end ProximityGap.LocatorJetBlocks
