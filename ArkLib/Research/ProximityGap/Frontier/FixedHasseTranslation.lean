/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FixedHasseDeterminant
import ArkLib.Research.ProximityGap.Frontier.TangentVeronesePacking
import Mathlib.Algebra.Polynomial.Coeff

/-! # A shared column translation for fixed Hasse jets

The actual binomial Hasse rows, including order-zero rational tangent rows, obey one
column translation. Applying the frozen determinant bounds gives `mixed_incidence`
without an assumed change of columns. No characteristic hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section
open Finset Polynomial Matrix
namespace ArkLib.ProximityGap.Frontier.FixedHasseTranslation
open TangentVeronesePacking
variable {R : Type*} [CommRing R]

/-- Hasse evaluation of an affine monomial. -/
def jet (A B : R) (w o : ℕ × ℕ) : R :=
  if o.1 ≤ w.1 ∧ o.2 ≤ w.2 then
    ((w.1.choose o.1 : R) * (w.2.choose o.2 : R)) *
      A ^ (w.1 - o.1) * B ^ (w.2 - o.2)
  else 0

/-- Homogeneous Hasse row; order zero is the usual rational tangent row. -/
def mixed (s : ℕ) (w o : ℕ × ℕ) (H A B : R) : R :=
  H ^ (s - (w.1 + w.2)) * jet A B w o

/-- The common translation matrix coefficient. -/
def translation (u v : R) (w j : ℕ × ℕ) : R :=
  if j.1 ≤ w.1 ∧ j.2 ≤ w.2 then
    u ^ (w.1 - j.1) * v ^ (w.2 - j.2) * (w.1.choose j.1) * (w.2.choose j.2)
  else 0

@[simp] theorem mixed_zero (s : ℕ) (w : ℕ × ℕ) (H A B : R) :
    mixed s w (0,0) H A B = TangentVeronesePacking.monomial s w H A B := by
  simp [mixed, jet, TangentVeronesePacking.monomial, mul_assoc]

theorem jet_eq (A B : R) (w o : ℕ × ℕ) :
    jet A B w o = (w.1.choose o.1 : R) * (w.2.choose o.2 : R) *
      A ^ (w.1 - o.1) * B ^ (w.2 - o.2) := by
  unfold jet
  split_ifs with h
  · rfl
  · by_cases h₁ : o.1 ≤ w.1
    · have h₂ : w.2 < o.2 := by omega
      simp [Nat.choose_eq_zero_of_lt h₂]
    · have h₁' : w.1 < o.1 := by omega
      simp [Nat.choose_eq_zero_of_lt h₁']

theorem coeff_mixed (s : ℕ) (w o : ℕ × ℕ) (H A B : R) :
    (((TangentVeronesePacking.monomial s w (C (C H)) (C (X + C A))
      (X + C (C B)) : R[X][X]).coeff o.2).coeff o.1) =
      mixed s w o H A B := by
  unfold TangentVeronesePacking.monomial
  simp only [← C_pow]
  rw [← C_mul, coeff_C_mul, coeff_X_add_C_pow]
  simp only [← C_pow, ← C_mul, ← map_natCast (C : R →+* R[X])]
  rw [mul_assoc, mul_comm ((X + C A) ^ w.1), ← mul_assoc, ← C_mul, coeff_C_mul,
    coeff_X_add_C_pow]
  rw [mixed, jet_eq]
  ring

theorem translation_C (u v : R) (w j : ℕ × ℕ) :
    translation (C u) (C v) w j = C (translation u v w j) := by
  unfold translation
  split_ifs <;> simp

/-- All Hasse orders use the same column transformation, including ordinary rows. -/
theorem translate_mixed (s : ℕ) (w o : ℕ × ℕ) (hw : w.1 + w.2 ≤ s) (H A B u v : R) :
    mixed s w o H A B = ∑ j ∈ monomials s,
      mixed s j o H (A - u * H) (B - v * H) * translation u v w j := by
  have hh := translate_row s w.1 w.2 hw (C (C H))
    (C (X + C A)) (X + C (C B)) (C (C u)) (C (C v))
  change (TangentVeronesePacking.monomial s w (C (C H)) (C (X + C A)) (X + C (C B)) : R[X][X]) =
    ∑ j ∈ monomials s,
      TangentVeronesePacking.monomial s j (C (C H)) (C (X + C A) - C (C u) * C (C H))
        (X + C (C B) - C (C v) * C (C H)) * translation (C (C u)) (C (C v)) w j at hh
  have ha : (C (X + C A) - C (C u) * C (C H) : R[X][X]) = C (X + C (A - u * H)) := by
    simp only [← C_mul, ← C_sub]; congr 1; simp only [map_sub, map_mul]; ring
  have hb : (X + C (C B) - C (C v) * C (C H) : R[X][X]) = X + C (C (B - v * H)) := by
    simp only [map_sub, map_mul]; ring
  rw [ha, hb] at hh
  have hh' := congrArg (fun f : R[X][X] => (f.coeff o.2).coeff o.1) hh
  rw [coeff_mixed] at hh'
  simpa only [finsetSum_coeff, translation_C, coeff_mul_C, coeff_mixed] using hh'


/-- Hasse rows commute with coefficient maps. -/
theorem map_mixed {S : Type*} [CommRing S] (φ : R →+* S)
    (s : ℕ) (w o : ℕ × ℕ) (H A B : R) :
    φ (mixed s w o H A B) = mixed s w o (φ H) (φ A) (φ B) := by
  unfold mixed jet
  split_ifs <;> simp

variable {K I : Type*} [Field K] [Fintype I]

theorem mixed_degree (s : ℕ) (w o : ℕ × ℕ) (hw : w.1 + w.2 ≤ s)
    (H A B : K[X]) {c d : ℕ}
    (hH : H.natDegree ≤ c) (hA : A.natDegree ≤ d + c) (hB : B.natDegree ≤ d + c)
    (hne : mixed s w o H A B ≠ 0) :
    (mixed s w o H A B).natDegree + (o.1 + o.2) * d ≤ s * c + (w.1 + w.2) * d := by
  have hj : jet A B w o = FixedHasseDeterminant.entry A B w o := by
    unfold jet FixedHasseDeterminant.entry
    split_ifs <;> simp
  have hn : FixedHasseDeterminant.entry A B w o ≠ 0 := by
    intro hz; apply hne; simp [mixed, hj, hz]
  have hd := FixedHasseDeterminant.entry_degree A B w o hA hB hn
  have hm := natDegree_mul_le (p := H ^ (s - (w.1 + w.2)))
    (q := FixedHasseDeterminant.entry A B w o)
  have hh := (natDegree_pow_le (p := H) (n := s - (w.1 + w.2))).trans
    (Nat.mul_le_mul_left _ hH)
  have he : s - (w.1 + w.2) + (w.1 + w.2)=s := Nat.sub_add_cancel hw
  change (H ^ (s - (w.1 + w.2)) * jet A B w o).natDegree + _ ≤ _
  rw [hj]
  nlinarith

/-- Site aggregation for actual mixed Hasse rows; no column-change hypothesis. -/
theorem mixed_incidence (s d a : ℕ) (dom : I ↪ K) (u v : I → K)
    (H A B : ↥(monomials s) → K[X]) (c : ↥(monomials s) → ℕ)
    (o : ↥(monomials s) → ℕ × ℕ)
    (hdeg : ∀ i, (H i).natDegree ≤ c i ∧ (A i).natDegree ≤ d + c i ∧
      (B i).natDegree ≤ d + c i)
    (hn : Matrix.det (fun i j : ↥(monomials s) => mixed s j.val (o i) (H i) (A i) (B i)) ≠ 0)
    (S : I → Finset ↥(monomials s))
    (hag : ∀ x, ∀ i ∈ S x, (A i).eval (dom x) = u x * (H i).eval (dom x) ∧
      (B i).eval (dom x) = v x * (H i).eval (dom x)) :
    a * (∑ x, (S x).card) + (∑ i, ((o i).1 + (o i).2)) * d ≤
      Fintype.card I * (∑ j : ↥(monomials s), (a - (j.val.1 + j.val.2))) +
      (∑ x, ∑ i ∈ S x, ((o i).1 + (o i).2)) +
      (∑ i, s * c i) + (∑ j : ↥(monomials s), (j.val.1 + j.val.2)) * d := by
  classical
  let M : Matrix ↥(monomials s) ↥(monomials s) K[X] :=
    fun i j => mixed s j.val (o i) (H i) (A i) (B i)
  let L : I → Matrix ↥(monomials s) ↥(monomials s) K[X] := fun x i j =>
    mixed s j.val (o i) (H i) (A i - C (u x) * H i) (B i - C (v x) * H i)
  let T : I → Matrix ↥(monomials s) ↥(monomials s) K[X] := fun x i j =>
    translation (C (u x)) (C (v x)) j.val i.val
  have hw (j : ↥(monomials s)) : j.val.1 + j.val.2 ≤ s := (mem_filter.mp j.property).2
  apply FixedHasseDeterminant.incidence dom M hn (fun j => j.val.1 + j.val.2)
    (fun i => s * c i) (fun i => (o i).1 + (o i).2) d a _ S L T
  · intro x; apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    exact (translate_mixed s j.val (o i) (hw j) _ _ _ (C (u x)) (C (v x))).trans
      ((monomials s).sum_coe_sort _).symm
  · intro x i hi j
    have hx : X - C (dom x) ∣ A i - C (u x) * H i :=
      dvd_iff_isRoot.mpr (by simp [IsRoot, (hag x i hi).1])
    have hy : X - C (dom x) ∣ B i - C (v x) * H i :=
      dvd_iff_isRoot.mpr (by simp [IsRoot, (hag x i hi).2])
    have he : jet (A i - C (u x) * H i) (B i - C (v x) * H i) j.val (o i) =
        FixedHasseDeterminant.entry (A i - C (u x) * H i) (B i - C (v x) * H i) j.val (o i) := by
      unfold jet FixedHasseDeterminant.entry; split_ifs <;> simp
    change _ ∣ H i ^ _ * _
    rw [he]
    exact dvd_mul_of_dvd_right (FixedHasseDeterminant.entry_divisibility _ _ _ _ _ hx hy) _
  · intro i j hij
    exact mixed_degree s j.val (o i) (hw j) _ _ _ (hdeg i).1 (hdeg i).2.1 (hdeg i).2.2 hij


/-- The site inequality with agreement sets indexed by rows. The Hasse-order
charge is exactly the order times the number of selected sites of that row. -/
theorem row_incidence (s d a : ℕ) (dom : I ↪ K) (u v : I → K)
    (H A B : ↥(monomials s) → K[X]) (c : ↥(monomials s) → ℕ)
    (o : ↥(monomials s) → ℕ × ℕ)
    (hdeg : ∀ i, (H i).natDegree ≤ c i ∧ (A i).natDegree ≤ d + c i ∧
      (B i).natDegree ≤ d + c i)
    (hn : Matrix.det (fun i j : ↥(monomials s) =>
      mixed s j.val (o i) (H i) (A i) (B i)) ≠ 0)
    (S : ↥(monomials s) → Finset I)
    (hag : ∀ i, ∀ x ∈ S i, (A i).eval (dom x) = u x * (H i).eval (dom x) ∧
      (B i).eval (dom x) = v x * (H i).eval (dom x)) :
    a * (∑ i, (S i).card) + (∑ i, ((o i).1 + (o i).2)) * d ≤
      Fintype.card I * (∑ j : ↥(monomials s), (a - (j.val.1 + j.val.2))) +
      (∑ i, (S i).card * ((o i).1 + (o i).2)) +
      (∑ i, s * c i) + (∑ j : ↥(monomials s), (j.val.1 + j.val.2)) * d := by
  classical
  have hh := mixed_incidence s d a dom u v H A B c o hdeg hn
    (fun x => univ.filter (fun i => x ∈ S i)) (by
      intro x i hi; exact hag i x (mem_filter.mp hi).2)
  have hcount : (∑ x : I, (univ.filter (fun i => x ∈ S i)).card) =
      ∑ i, (S i).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  have hcharge : (∑ x : I, ∑ i ∈ univ.filter (fun i => x ∈ S i),
      ((o i).1 + (o i).2)) = ∑ i, (S i).card * ((o i).1 + (o i).2) := by
    simp only [sum_filter]
    rw [sum_comm]
    simp
  simpa only [hcount, hcharge] using hh

#print axioms row_incidence
#print axioms translate_mixed
#print axioms mixed_incidence
end ArkLib.ProximityGap.Frontier.FixedHasseTranslation
