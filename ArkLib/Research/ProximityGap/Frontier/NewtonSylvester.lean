/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # Newton profile bounds on an actual Sylvester determinant

Each level t carries the number n(t) of roots passing that level.
Only the resulting coefficient inequalities are needed. Summing the
row prices in a determinant term recovers the full pair charge.
For the derivative pair, the last row also pays for the leading
coefficient, so it can be removed when passing to the discriminant.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.NewtonSylvester

private def triangle (m x : ℕ) : ℕ := ∑ j ∈ range m, (x - j)

private theorem triangle_add (m n x y : ℕ) (hy : y ≤ n) :
    x * y + (triangle m x + triangle n y) ≤ triangle (m+n) (x+y) := by
  have hn : triangle n y = triangle y y := by
    unfold triangle
    symm
    apply sum_subset (range_mono hy)
    intro j _ hj
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hj))
  have hs : triangle (y+m) (x+y) = x * y + (triangle m x + triangle y y) := by
    unfold triangle
    rw [sum_range_add]
    have h₁ : ∑ i ∈ range y, (x + y - i) = ∑ i ∈ range y, (x + (y-i)) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      omega
    have h₂ : ∑ i ∈ range m, (x + y - (y+i)) = ∑ i ∈ range m, (x-i) := by
      apply sum_congr rfl
      intro i _
      omega
    rw [h₁, h₂, sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.mul_comm y x]
    omega
  rw [hn, ← hs]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => Nat.zero_le _

variable {ι K : Type*} [Fintype ι] [Field K]

def price (x : ι → ℕ) (j : ℕ) : ℕ := ∑ i, (x i - j)

private theorem price_sum (x : ι → ℕ) (m : ℕ) :
    ∑ j : Fin m, price x j.val = ∑ i, triangle m (x i) := by
  unfold price triangle
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => x i - j) m

private theorem price_shift {j r : ℕ} (h : j ≤ r) (x y : ι → ℕ) :
    price (fun i => x i + y i) r ≤ price x j + price y (r-j) := by
  unfold price
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by dsimp only; omega

/-- Coefficient orders controlling a Newton diagram at a site a. -/
def Profile (F : K[X][X]) (a : K) (S : ℕ) (x : ι → ℕ) : Prop :=
  ∀ j, F.coeff j ≠ 0 → price x j ≤ S * (F.coeff j).rootMultiplicity a

private theorem det_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) K[X]) (a : K)
    {S q : ℕ} (_hS : 0 < S) (R C' : Fin d → ℕ)
    (hentry : ∀ i j, A i j ≠ 0 → R i ≤ C' j + S * (A i j).rootMultiplicity a)
    (hprice : q + ∑ j, C' j ≤ ∑ i, R i) (hne : A.det ≠ 0) :
    q ≤ S * A.det.rootMultiplicity a := by
  classical
  by_contra! hlt
  let m := A.det.rootMultiplicity a + 1
  have hd : (X - C a)^m ∣ A.det := by
    rw [Matrix.det_apply']
    apply Finset.dvd_sum
    intro σ _
    apply dvd_mul_of_dvd_right
    by_cases hz : ∃ i, A (σ i) i = 0
    · obtain ⟨i,hi⟩ := hz
      rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) hi]
      exact dvd_zero _
    push Not at hz
    have h := sum_le_sum (s := univ) fun i _ => hentry (σ i) i (hz i)
    rw [Equiv.sum_comp σ R, sum_add_distrib, ← Finset.mul_sum] at h
    have hmul : S * A.det.rootMultiplicity a < S * ∑ i, (A (σ i) i).rootMultiplicity a :=
      by omega
    have hm : m ≤ ∑ i, (A (σ i) i).rootMultiplicity a :=
      Nat.lt_of_mul_lt_mul_left hmul
    apply dvd_trans (pow_dvd_pow (X - C a) hm)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_rootMultiplicity_dvd _ _
  have := (le_rootMultiplicity_iff hne).mpr hd
  unfold m at this
  omega

private theorem entry_bound {F : K[X][X]} {a : K} {S m n b j r : ℕ}
    {x y : ι → ℕ} (hf : Profile F a S x) (hx : ∀ i, x i ≤ m)
    (hb : F.coeff m ≠ 0 → b ≤ (F.coeff m).rootMultiplicity a)
    (hr : j ≤ r) (hr' : r ≤ j+m) (hj : j < n) (hne : F.coeff (r-j) ≠ 0) :
    price (fun i => y i + x i) r + (if r+1 = m+n then S*b else 0) ≤
      price y j + S * (F.coeff (r-j)).rootMultiplicity a := by
  split
  · have he : r-j = m := by omega
    rw [he] at hne ⊢
    have hz : price x m = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hx i)
    have h := price_shift hr y x
    rw [he,hz,add_zero] at h
    exact Nat.add_le_add h (Nat.mul_le_mul_left _ (hb hne))
  · rw [add_zero]
    exact (price_shift hr y x).trans (Nat.add_le_add_left (hf _ hne) _)

/-- Full local charge, including a common order b of the two leading
coefficients. The latter is paid by the last Sylvester row. -/
theorem resultant_bound {F G : K[X][X]} {a : K} {S m n b : ℕ}
    {x y : ι → ℕ} (hS : 0 < S) (hmn : 0 < m+n)
    (hf : Profile F a S x) (hg : Profile G a S y)
    (hx : ∀ i, x i ≤ m) (hy : ∀ i, y i ≤ n)
    (hF : F.coeff m ≠ 0 → b ≤ (F.coeff m).rootMultiplicity a)
    (hG : G.coeff n ≠ 0 → b ≤ (G.coeff n).rootMultiplicity a)
    (hne : resultant F G m n ≠ 0) :
    (∑ i, x i * y i) + S*b ≤ S * (resultant F G m n).rootMultiplicity a := by
  let R (r : Fin (m+n)) :=
    price (fun i => x i + y i) r.val + (if r.val+1 = m+n then S*b else 0)
  let T : Fin (m+n) → ℕ :=
    Fin.addCases (fun j => price x j.val) (fun j => price y j.val)
  apply det_bound (sylvester F G m n) a hS R T _ _ hne
  · intro r j h
    induction j using Fin.addCases with
    | left k =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left, T] at h ⊢
        split_ifs at h ⊢ with hi
        · have e := entry_bound (y := x) hg hy hG hi.1 hi.2 k.isLt h
          rw [Nat.add_comm n m] at e
          exact e
        · exact (h rfl).elim
    | right k =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right, T] at h ⊢
        split_ifs at h ⊢ with hi
        · have he : (fun i => x i + y i) = (fun i => y i + x i) :=
            funext fun _ => Nat.add_comm _ _
          unfold R
          rw [he]
          exact entry_bound (y := y) hf hx hF hi.1 hi.2 k.isLt h
        · exact (h rfl).elim
  · have ht : ∑ j, T j = (∑ i, triangle m (x i)) + ∑ i, triangle n (y i) := by
      rw [Fin.sum_univ_add]
      simp only [T, Fin.addCases_left, Fin.addCases_right, price_sum]
    have hr : ∑ r, R r = (∑ i, triangle (m+n) (x i + y i)) + S*b := by
      unfold R
      rw [sum_add_distrib, price_sum]
      congr 1
      let last : Fin (m+n) := ⟨m+n-1,by omega⟩
      rw [sum_eq_single last]
      · exact ite_eq_left (by dsimp [last]; omega)
      · intro r _ hn
        exact ite_eq_right (fun h => hn (Fin.ext (by dsimp [last]; omega)))
      · simp
    have h := sum_le_sum (s := univ) fun i _ => triangle_add m n (x i) (y i) (hy i)
    rw [sum_add_distrib, sum_add_distrib] at h
    rw [ht,hr]
    omega

theorem derivative_profile {F : K[X][X]} {a : K} {S : ℕ} {x : ι → ℕ}
    (hf : Profile F a S x) :
    Profile F.derivative a S (fun i => x i - 1) := by
  intro j h
  rw [coeff_derivative] at h ⊢
  have hj := hf (j+1) (left_ne_zero_of_mul h)
  have hp : price (fun i => x i - 1) j = price x (j+1) := by
    apply sum_congr rfl
    intro i _
    dsimp only; omega
  rw [hp]
  exact hj.trans (Nat.mul_le_mul_left S
    ((Nat.le_add_right _ _).trans (le_rootMultiplicity_mul a h)))

/-- The diagonal charge, with the order of the leading coefficient
paid in addition to the Newton discriminant cost. -/
theorem diagonal {F : K[X][X]} {a : K} {S d : ℕ} {x : ι → ℕ}
    (hS : 0 < S) (hd : 0 < d) (hf : Profile F a S x)
    (hx : ∀ i, x i ≤ d)
    (hne : resultant F F.derivative d (d-1) ≠ 0) :
    (∑ i, x i * (x i - 1)) + S * (F.coeff d).rootMultiplicity a ≤
      S * (resultant F F.derivative d (d-1)).rootMultiplicity a := by
  refine resultant_bound hS (by omega) hf (derivative_profile hf) hx
    (fun i => Nat.sub_le_sub_right (hx i) 1) (fun _ => le_rfl) ?_ hne
  intro h
  rw [coeff_derivative, Nat.sub_add_cancel hd] at h ⊢
  exact (Nat.le_add_right _ _).trans (le_rootMultiplicity_mul a h)

/-- Distinct groups at an arbitrary received ordinate, measured on
the original resultant before translating the ordinate. -/
theorem pair_at_mark {F G : K[X][X]} {a y : K} {S : ℕ} {x z : ι → ℕ}
    (hS : 0 < S) (hd : 0 < F.natDegree + G.natDegree)
    (hf : Profile (taylor (C y) F) a S x) (hg : Profile (taylor (C y) G) a S z)
    (hx : ∀ i, x i ≤ F.natDegree) (hz : ∀ i, z i ≤ G.natDegree)
    (hne : resultant F G ≠ 0) :
    (∑ i, x i * z i) ≤ S * (resultant F G).rootMultiplicity a := by
  have he := resultant_taylor F G (C y)
  rw [natDegree_taylor, natDegree_taylor] at he
  have hb := resultant_bound (b := 0) hS hd hf hg hx hz
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (by rw [he]; exact hne)
  simpa only [he, mul_zero, add_zero] using hb

/-- Diagonal version on the original resultant at the original leading
coefficient, including sites where that coefficient vanishes. -/
theorem diagonal_at_mark {F : K[X][X]} {a y : K} {S : ℕ} {x : ι → ℕ}
    (hS : 0 < S) (hd : 0 < F.natDegree)
    (hd' : F.derivative.natDegree = F.natDegree - 1)
    (hf : Profile (taylor (C y) F) a S x) (hx : ∀ i, x i ≤ F.natDegree)
    (hne : resultant F F.derivative ≠ 0) :
    (∑ i, x i * (x i - 1)) + S * F.leadingCoeff.rootMultiplicity a ≤
      S * (resultant F F.derivative).rootMultiplicity a := by
  have he := resultant_taylor F F.derivative (C y)
  have ht : taylor (C y) F.derivative = (taylor (C y) F).derivative := by
    simp [taylor_apply, derivative_comp]
  rw [natDegree_taylor, natDegree_taylor, ht] at he
  conv_lhs at he => arg 4; rw [hd']
  have hb := diagonal hS hd hf hx (by rw [he]; exact hne)
  rw [coeff_taylor_natDegree, he] at hb
  exact hb

#print axioms resultant_bound
#print axioms pair_at_mark
#print axioms diagonal_at_mark

end ProximityGap.NewtonSylvester
