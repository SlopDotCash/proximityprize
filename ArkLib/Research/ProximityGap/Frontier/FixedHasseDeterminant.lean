/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! # Determinant charges for fixed Hasse rows

Ports the local contact and global degree-saving steps of
`docs/research/proximity-gap/core-multiplicity-mca.md`, "Tangent determinants with fixed jets".
The determinant proofs generalize `TangentVeronesePacking.local_charge`, `degree_bound`, and
`incidence` to nonzero derivative orders. The entry bounds are for the explicit two-variable
Hasse formula, valid in every characteristic.

`incidence` retains the common column-change identity as an explicit hypothesis. It is a
polynomial determinant theorem, not a completed polar-cap assembly. In particular it does not
supply the Gauss-graph height estimate used by the written P2 floors.
-/

set_option autoImplicit false
noncomputable section
open Finset Matrix Polynomial
namespace ArkLib.ProximityGap.Frontier.FixedHasseDeterminant
variable {K I J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- Two-variable Hasse derivative of the monomial with exponents `w`,
evaluated at the polynomial point `(A,B)`. -/
def entry (A B : K[X]) (w o : ℕ × ℕ) : K[X] :=
  if o.1 ≤ w.1 ∧ o.2 ≤ w.2 then
    C ((w.1.choose o.1 : K) * (w.2.choose o.2 : K)) *
      A ^ (w.1 - o.1) * B ^ (w.2 - o.2)
  else 0

/-- Each nonzero fixed Hasse entry saves its derivative order times `d`. -/
theorem entry_degree (A B : K[X]) (w o : ℕ × ℕ) {d : ℕ}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hne : entry A B w o ≠ 0) :
    (entry A B w o).natDegree + (o.1 + o.2) * d ≤ (w.1 + w.2) * d := by
  classical
  unfold entry at hne ⊢
  split_ifs with h
  · have h₁ := natDegree_mul_le (p := C ((w.1.choose o.1 : K) * (w.2.choose o.2 : K)))
      (q := A ^ (w.1 - o.1))
    have h₂ := natDegree_mul_le
      (p := C ((w.1.choose o.1 : K) * (w.2.choose o.2 : K)) * A ^ (w.1 - o.1))
      (q := B ^ (w.2 - o.2))
    have h₃ := (natDegree_pow_le (p := A) (n := w.1 - o.1)).trans
      (Nat.mul_le_mul_left _ hA)
    have h₄ := (natDegree_pow_le (p := B) (n := w.2 - o.2)).trans
      (Nat.mul_le_mul_left _ hB)
    rw [natDegree_C] at h₁
    have he₁ : w.1 - o.1 + o.1 = w.1 := Nat.sub_add_cancel h.1
    have he₂ : w.2 - o.2 + o.2 = w.2 := Nat.sub_add_cancel h.2
    nlinarith
  · exact (hne (ite_eq_right h)).elim

/-- At a translated agreement site, an order-`o` row loses at most `|o|`
orders of contact in a column of weight `|w|`. -/
theorem entry_divisibility (A B P : K[X]) (w o : ℕ × ℕ)
    (hA : P ∣ A) (hB : P ∣ B) :
    P ^ (w.1 + w.2 - (o.1 + o.2)) ∣ entry A B w o := by
  classical
  unfold entry
  split_ifs with h
  · have he : w.1 + w.2 - (o.1 + o.2) = (w.1 - o.1) + (w.2 - o.2) := by omega
    rw [he, pow_add, mul_assoc]
    apply dvd_mul_of_dvd_right
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hA _) (pow_dvd_pow_of_dvd hB _)
  · exact dvd_zero _

/-- Local determinant charge with a derivative order attached to each row. -/
theorem local_charge (M : Matrix J J K[X]) (x : K) (S : Finset J)
    (w o : J → ℕ) (a : ℕ)
    (h : ∀ i ∈ S, ∀ j, (X - C x) ^ (w j - o i) ∣ M i j) :
    (X - C x) ^ (a * S.card - ∑ j, (a - w j) - ∑ i ∈ S, o i) ∣ M.det := by
  classical
  rw [det_apply]
  apply dvd_sum
  intro σ _
  let v := fun j => if σ j ∈ S then w j - o (σ j) else 0
  have hcount : (∑ j, if σ j ∈ S then a else 0) = a * S.card := by
    rw [Equiv.sum_comp σ (fun j => if j ∈ S then a else 0)]
    simp [Nat.mul_comm]
  have horder : (∑ j, if σ j ∈ S then o (σ j) else 0) = ∑ i ∈ S, o i := by
    rw [Equiv.sum_comp σ (fun j => if j ∈ S then o j else 0)]
    simp
  have pointwise (j : J) :
      (if σ j ∈ S then a else 0) ≤ v j + (a - w j) +
        (if σ j ∈ S then o (σ j) else 0) := by
    by_cases hj : σ j ∈ S
    · simp only [v, hj, ite_true]; omega
    · simp [v, hj]
  have hs := sum_le_sum (s := univ) (fun j _ => pointwise j)
  rw [hcount, sum_add_distrib, sum_add_distrib, horder] at hs
  have hd : (X - C x) ^ (a * S.card - ∑ j, (a - w j) - ∑ i ∈ S, o i) ∣
      ∏ j, M (σ j) j := by
    apply (pow_dvd_pow (X - C x) (show
      a * S.card - ∑ j, (a - w j) - ∑ i ∈ S, o i ≤ ∑ j, v j by omega)).trans
    rw [← prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro j _
    by_cases hj : σ j ∈ S
    · simpa only [v, hj, ite_true] using h (σ j) hj j
    · simp [v, hj]
  obtain ⟨b, hb⟩ := hd
  exact ⟨Equiv.Perm.sign σ • b, by rw [hb, mul_smul_comm]⟩

/-- Nonzero entries may save a row-dependent degree; zero entries cause no
spurious requirement when a derivative order exceeds a column degree. -/
theorem degree_bound (M : Matrix J J K[X]) (hn : M.det ≠ 0)
    (height col drop : J → ℕ)
    (h : ∀ i j, M i j ≠ 0 → (M i j).natDegree + drop i ≤ height i + col j) :
    M.det.natDegree + (∑ i, drop i) ≤ (∑ i, height i) + (∑ j, col j) := by
  classical
  have term (σ : Equiv.Perm J) (hp : (∏ j, M (σ j) j) ≠ 0) :
      (∏ j, M (σ j) j).natDegree + (∑ i, drop i) ≤
        (∑ i, height i) + (∑ j, col j) := by
    have he (j : J) : M (σ j) j ≠ 0 := (prod_ne_zero_iff.mp hp) j (mem_univ j)
    have hs := sum_le_sum (s := univ) (fun j _ => h (σ j) j (he j))
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp, Equiv.sum_comp] at hs
    exact (Nat.add_le_add_right (natDegree_prod_le _ _) _).trans hs
  have room : (∑ i, drop i) ≤ (∑ i, height i) + (∑ j, col j) := by
    have hd : (∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • ∏ j, M (σ j) j) ≠ 0 := by
      simpa only [det_apply] using hn
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hd
    have hp : (∏ j, M (σ j) j) ≠ 0 := by
      intro hz; exact hσ (by rw [hz, smul_zero])
    have := term σ hp
    omega
  suffices hd : M.det.natDegree ≤ ((∑ i, height i) + ∑ j, col j) - ∑ i, drop i by omega
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases hp : (∏ j, M (σ j) j) = 0
  · simp [hp]
  · apply (natDegree_smul_le _ _).trans
    have := term σ hp
    omega

/-- Fixed Hasse orders contribute their selected-site load but save the same
orders times `d` in global degree. This is the determinant inequality before
specializing the fixed rows to equal core sizes. -/
theorem incidence [Fintype I] (dom : I ↪ K) (M : Matrix J J K[X]) (hn : M.det ≠ 0)
    (w height o : J → ℕ) (d a : ℕ)
    (hdeg : ∀ i j, M i j ≠ 0 → (M i j).natDegree + o i * d ≤ height i + w j * d)
    (S : I → Finset J) (localM basis : I → Matrix J J K[X])
    (heq : ∀ x, M = localM x * basis x)
    (hvan : ∀ x, ∀ i ∈ S x, ∀ j,
      (X - C (dom x)) ^ (w j - o i) ∣ localM x i j) :
    a * (∑ x, (S x).card) + (∑ i, o i) * d ≤
      Fintype.card I * (∑ j, (a - w j)) + (∑ x, ∑ i ∈ S x, o i) +
        (∑ i, height i) + (∑ j, w j) * d := by
  classical
  have ht (x : I) : a * (S x).card ≤ (∑ j, (a - w j)) +
      (∑ i ∈ S x, o i) + M.det.rootMultiplicity (dom x) := by
    have hd := local_charge (localM x) (dom x) (S x) w o a (hvan x)
    have hm : M.det = (localM x).det * (basis x).det := by rw [heq x, det_mul]
    have hdiv : (X - C (dom x)) ^
        (a * (S x).card - ∑ j, (a - w j) - ∑ i ∈ S x, o i) ∣ M.det := by
      rw [hm]; exact dvd_mul_of_dvd_left hd _
    have hh := (le_rootMultiplicity_iff hn).mpr hdiv
    omega
  have hs := sum_le_sum (s := univ) (fun x _ => ht x)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hs
  have hr : (∑ x, M.det.rootMultiplicity (dom x)) ≤ M.det.natDegree := by
    calc
      _ = ∑ x ∈ univ.image dom, M.det.rootMultiplicity x := by
        rw [sum_image dom.injective.injOn]
      _ ≤ _ := Polynomial.sum_rootMultiplicity_le_natDegree _
  have hd := degree_bound M hn height (fun j => w j * d) (fun i => o i * d) hdeg
  rw [← sum_mul, ← sum_mul] at hd
  omega

#print axioms entry_degree
#print axioms entry_divisibility
#print axioms local_charge
#print axioms degree_bound
#print axioms incidence
end ArkLib.ProximityGap.Frontier.FixedHasseDeterminant
