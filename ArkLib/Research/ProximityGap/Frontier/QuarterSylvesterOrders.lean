/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination

/-! # Local resultant orders for the quarter-rate contact problem

At one site, Taylor expansion gives divisibility bounds for coefficients.
A certificate assigns a nonnegative potential to each Sylvester column,
less a nonnegative debit for each row. Every permutation uses each row once.
The conclusion is divisibility of the actual resultant over any commutative ring.
-/

set_option autoImplicit false

namespace ProximityGap.QuarterSylvesterOrders

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- Rows have debits `u` and columns have potentials `v`. -/
theorem det_order {I : Type*} [Fintype I] [DecidableEq I] (t : R) (M : Matrix I I R)
    (u v : I → ℕ) {e : ℕ} (he : e + ∑ i, u i ≤ ∑ i, v i)
    (h : ∀ i j, t ^ (v j - u i) ∣ M i j) : t ^ e ∣ M.det := by
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  have he' : e ≤ ∑ i, (v i - u (σ i)) := by
    have hs := sum_le_sum (s := univ) fun i _ =>
      show v i ≤ v i - u (σ i) + u (σ i) from by omega
    rw [sum_add_distrib, Equiv.sum_comp σ u] at hs
    omega
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow t he').trans
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  exact fun i _ => h _ _

/-- A list of lower bounds in ascending order of the vertical exponent. -/
def Orders (t : R) (f : R[X]) (a : List ℕ) (m : ℕ) : Prop :=
  ∀ j, j ≤ m → t ^ a.getD j 0 ∣ f.coeff j

private def fits (n m : ℕ) (a v u : List ℕ) : Prop :=
  ∀ i : Fin n, ∀ j : Fin (m+1), v.getD i 0 ≤ a.getD j 0 + u.getD (i.val + j.val) 0

private instance (n m : ℕ) (a v u : List ℕ) : Decidable (fits n m a v u) := by
  unfold fits
  infer_instance

/-- Validate the two shifted coefficient bands separately. -/
private theorem certify {m n e : ℕ} {f g : R[X]} {t : R} {a b : List ℕ}
    (hf : Orders t f a m) (hg : Orders t g b n) (v w u : List ℕ)
    (hv : fits n m a v u) (hw : fits m n b w u)
    (he : e + ∑ i : Fin (m+n), u.getD i 0 ≤
      (∑ i : Fin m, w.getD i 0) + ∑ i : Fin n, v.getD i 0) :
    t ^ e ∣ resultant f g m n := by
  let c : Fin (m+n) → ℕ := Fin.addCases (fun i => w.getD i 0) (fun i => v.getD i 0)
  unfold resultant
  refine det_order t (sylvester f g m n) (fun i => u.getD i 0) c ?_ ?_
  · rw [show (∑ i, c i) = _ from Fin.sum_univ_add c]
    simpa only [c, Fin.addCases_left, Fin.addCases_right] using he
  intro i j
  induction j using Fin.addCases with
  | left z =>
    simp only [sylvester, Matrix.of_apply, c, Fin.addCases_left]
    split_ifs with h
    · obtain ⟨hz, hi⟩ := h
      have hle : i.val - z.val ≤ n := by omega
      have k := hw z ⟨_, Nat.lt_succ_of_le hle⟩
      simp only [Nat.add_sub_of_le hz] at k
      exact (pow_dvd_pow t (Nat.sub_le_iff_le_add.mpr k)).trans (hg _ hle)
    · exact dvd_zero _
  | right z =>
    simp only [sylvester, Matrix.of_apply, c, Fin.addCases_right]
    split_ifs with h
    · obtain ⟨hz, hi⟩ := h
      have hle : i.val - z.val ≤ m := by omega
      have k := hv z ⟨_, Nat.lt_succ_of_le hle⟩
      simp only [Nat.add_sub_of_le hz] at k
      exact (pow_dvd_pow t (Nat.sub_le_iff_le_add.mpr k)).trans (hf _ hle)
    · exact dvd_zero _

/-! Normalized Taylor block. The accompanying proof describes the reduction to
ten columns. `B`, the grade-zero column, is absent at horizontal indices below four.
At index one omit `F, G, H` as well, and at index two omit `F`. -/

section Taylor

variable (Q R' S J K L G H F : R)

theorem couple_one
    (h0 : J + Q = 0)
    (h1 : -J + 2*K + 2*R' = 0)
    (h2 : -4*K - 2*R' = 0) : 2 * (R' + Q) = 0 := by
  linear_combination 2*h0 + 2*h1 + h2

theorem couple_two
    (h0 : G + J + Q = 0)
    (h1 : -2*G + 2*H - J + 2*K + 2*R' = 0)
    (h2 : G - 6*H - 4*K - 2*R' = 0)
    (h3 : 6*H + 2*K = 0)
    (he : -2*G - J = 0) : 2 * (R' + Q) = 0 := by
  linear_combination 2*h0 + 3*h1 + 2*h2 + h3 - he

theorem couple_three
    (h0 : F + G + J + Q = 0)
    (h1 : -3*F - 2*G + 2*H - J + 2*K + 2*R' = 0)
    (h2 : 3*F + G - 6*H - 4*K - 2*R' = 0)
    (h3 : -F + 6*H + 2*K = 0)
    (h4 : -2*H = 0)
    (hc : 3*F + 2*G + J + 6*L + 6*S = 0)
    (hbc : -6*F - 2*G + 6*H + 4*K - 18*L + 2*R' - 12*S = 0)
    (hbbc : 3*F - 12*H - 4*K + 18*L + 6*S = 0) : 2 * (R' + Q) = 0 := by
  linear_combination 2*h0 + 5*h1 + 6*h2 + 5*h3 + 2*h4 + 3*hc + 2*hbc + hbbc

/-- The pure horizontal second coefficient vanishes at order seven. -/
theorem horizontal_two
    (h0 : G + J + Q = 0)
    (h1 : -2*G + 2*H - J + 2*K + 2*R' = 0)
    (h2 : G - 6*H - 4*K - 2*R' = 0)
    (h3 : 6*H + 2*K = 0)
    (h4 : -2*H = 0) : Q = 0 := by
  linear_combination h0 + h1 + h2 + h3 + h4

/-! When the square of the second jet occurs, the block has an additional
column `4 b² (1-b+c-e)²` with coefficient `A`. The following identities use
only weights at most three. -/

variable (A : R)

theorem square_first
    (h0 : J + Q = 0)
    (h1 : -J + 2*K + 2*R' = 0)
    (h2 : -4*K - 2*R' + 4*A = 0) : 2 * (Q + R' + 2*A) = 0 := by
  linear_combination 2*h0 + 2*h1 + h2

theorem square_second
    (h0 : G + J + Q = 0)
    (h1 : -2*G + 2*H - J + 2*K + 2*R' = 0)
    (h2 : G - 6*H - 4*K - 2*R' + 4*A = 0)
    (h3 : 6*H + 2*K - 8*A = 0)
    (he : -2*G - J = 0) : 2 * (Q + R') = 0 := by
  linear_combination 2*h0 + 3*h1 + 2*h2 + h3 - he

theorem square_second_combination
    (h0 : G + J + Q = 0)
    (h2 : G - 6*H - 4*K - 2*R' + 4*A = 0)
    (hc : 2*G + J + 6*L + 6*S = 0)
    (hbc : -2*G + 6*H + 4*K - 18*L + 2*R' - 12*S = 0)
    (he : -2*G - J = 0) : Q - 6*S - 4*A = 0 := by
  linear_combination h0 - h2 - hbc - 3*hc - 2*he

theorem square_third
    (h0 : F + G + J + Q = 0)
    (h1 : -3*F - 2*G + 2*H - J + 2*K + 2*R' = 0)
    (h2 : 3*F + G - 6*H - 4*K - 2*R' + 4*A = 0)
    (h3 : -F + 6*H + 2*K - 8*A = 0)
    (hc : 3*F + 2*G + J + 6*L + 6*S = 0)
    (hbc : -6*F - 2*G + 6*H + 4*K - 18*L + 2*R' - 12*S = 0)
    (he : -3*F - 2*G - J = 0) : Q + 2*R' + 6*S + 4*A = 0 := by
  linear_combination h0 + 3*h1 + 3*h2 + h3 + hbc + 3*hc + he

#print axioms square_first
#print axioms square_second
#print axioms square_second_combination
#print axioms square_third

end Taylor

#print axioms couple_one
#print axioms couple_two
#print axioms couple_three
#print axioms horizontal_two
#print axioms det_order

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {t : R} {f g : R[X]}

theorem mixed_six (hf : Orders t f [2,2,1,1,1,1,0,0] 7) (hg : Orders t g [3,3,2,2,1,1,0,0,0] 8) :
    t ^ 12 ∣ resultant f g 7 8 := by
  exact certify hf hg [2,2,3,3,4,4,4,4] [3,3,3,3,4,4,4]
    [0,0,1,1,2,2,3,3,3,3,4,4,4,4,4] (by decide) (by decide) (by decide)

theorem six (hf : Orders t f [2,1,1,1,1,0,0] 6) (hg : Orders t g [2,2,1,1,1,1,0] 6) :
    t ^ 8 ∣ resultant f g 6 6 := by
  exact certify hf hg [1,2,2,2,2,3] [2,2,2,2,3,3]
    [0,0,1,1,1,1,2,2,2,2,3,3] (by decide) (by decide) (by decide)

theorem six_five (hf : Orders t f [2,2,1,1,1,0,0] 6) (hg : Orders t g [3,2,2,1,1,1,0] 6) :
    t ^ 11 ∣ resultant f g 6 6 := by
  exact certify hf hg [2,2,3,3,3,4] [2,3,3,3,4,4]
    [0,0,1,1,2,2,2,3,3,3,4,4] (by decide) (by decide) (by decide)

theorem six_six (hf : Orders t f [3,2,2,1,1,0,0] 6) (hg : Orders t g [3,3,2,2,1,1,0] 6) :
    t ^ 15 ∣ resultant f g 6 6 := by
  exact certify hf hg [2,3,3,4,4,5] [3,3,4,4,5,5]
    [0,0,1,1,2,2,3,3,4,4,5,5] (by decide) (by decide) (by decide)

theorem cubic_six (hf : Orders t f [1,0,0] 2) (hg : Orders t g [1,1,0] 2) :
    t ^ 1 ∣ resultant f g 2 2 := by
  exact certify hf hg [0,1] [1,1]
    [0,0,1,1] (by decide) (by decide) (by decide)

theorem mixed_seven (hf : Orders t f [3,2,2,1,1,1,1,0] 7) (hg : Orders t g [4,3,3,2,2,1,1,0,0] 8) :
    t ^ 18 ∣ resultant f g 7 8 := by
  exact certify hf hg [3,3,4,4,5,5,6,6] [4,4,5,5,5,5,6]
    [0,1,1,2,2,3,3,4,4,5,5,5,5,6,6] (by decide) (by decide) (by decide)

theorem seven (hf : Orders t f [2,2,1,1,1,1,0] 6) (hg : Orders t g [3,2,2,1,1,1,1] 6) :
    t ^ 12 ∣ resultant f g 6 6 := by
  exact certify hf hg [2,2,3,3,3,3] [2,3,3,3,3,4]
    [0,0,1,1,2,2,2,2,3,3,3,3] (by decide) (by decide) (by decide)

theorem seven_six (hf : Orders t f [3,2,2,1,1,1,0] 6) (hg : Orders t g [3,3,2,2,1,1,1] 6) :
    t ^ 16 ∣ resultant f g 6 6 := by
  exact certify hf hg [2,3,3,4,4,4] [3,3,4,4,4,5]
    [0,0,1,1,2,2,3,3,3,4,4,4] (by decide) (by decide) (by decide)

theorem seven_seven (hf : Orders t f [3,3,2,2,1,1,0] 6) (hg : Orders t g [4,3,3,2,2,1,1] 6) :
    t ^ 21 ∣ resultant f g 6 6 := by
  exact certify hf hg [3,3,4,4,5,5] [3,4,4,5,5,6]
    [0,0,1,1,2,2,3,3,4,4,5,5] (by decide) (by decide) (by decide)

theorem cubic_seven (hf : Orders t f [1,1,0] 2) (hg : Orders t g [2,1,1] 2) :
    t ^ 3 ∣ resultant f g 2 2 := by
  exact certify hf hg [1,1] [1,2]
    [0,0,1,1] (by decide) (by decide) (by decide)

theorem quartic (hf : Orders t f [1,1,0,0] 3) (hg : Orders t g [2,1,1,0] 3) :
    t ^ 3 ∣ resultant f g 3 3 := by
  exact certify hf hg [1,1,2] [1,2,2]
    [0,0,1,1,2,2] (by decide) (by decide) (by decide)

theorem quartic_tangent (hf : Orders t f [2,1,0,0] 3) (hg : Orders t g [2,2,1,0] 3) :
    t ^ 4 ∣ resultant f g 3 3 := by
  exact certify hf hg [1,2,2] [2,2,2]
    [0,0,1,2,2,2] (by decide) (by decide) (by decide)

theorem quartic_vertical (hf : Orders t f [1,1,1,0] 3) (hg : Orders t g [2,1,1,1] 3) :
    t ^ 4 ∣ resultant f g 3 3 := by
  exact certify hf hg [1,1,1] [1,1,2]
    [0,0,0,1,1,1] (by decide) (by decide) (by decide)

#print axioms quartic
#print axioms quartic_tangent
#print axioms quartic_vertical
#print axioms mixed_six
#print axioms six
#print axioms six_five
#print axioms six_six
#print axioms cubic_six
#print axioms mixed_seven
#print axioms seven
#print axioms seven_six
#print axioms seven_seven
#print axioms cubic_seven

end ProximityGap.QuarterSylvesterOrders
