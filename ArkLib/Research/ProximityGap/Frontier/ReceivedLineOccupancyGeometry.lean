/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCompatibilityReserve

/-! # Integer occupancy charges for received-line contact

The local order on a primitive coordinate fibre is at most the value degree.
Restriction to an avoiding polynomial head pays all contacts on its core.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyGeometry
open Polynomial Finset ReceivedLineNewtonLoss PrimeHDQuadraticDiscriminant
open ReceivedLineChartOrder
open private X_sub_C_pow_dvd_of_X_pow_dvd_comp from
  ArkLib.Research.ProximityGap.Frontier.PrimeHDQuadraticDiscriminant
variable {K I : Type} [Field K] [Fintype I]

/-- Irreducibility of positive value degree excludes every zero coordinate fibre. -/
theorem irreducible_fiber (P : K[X][X][X]) (hi : Irreducible P)
    (hb : 0 < P.natDegree) (x : K[X]) : P.map (evalRingHom x) ≠ 0 := by
  intro hz
  have hd : C (Polynomial.X - C x) ∣ P := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply dvd_iff_isRoot.mpr
    simpa using congrArg (fun Q : K[X][X] => Q.coeff j) hz
  have hu := isPrimitive_iff_isUnit_of_C_dvd.mp (hi.isPrimitive (by omega)) _ hd
  exact not_isUnit_X_sub_C x hu

/-- An irreducible positive-degree surface has no excess contact at any site. -/
theorem irreducible_order_le (P : K[X][X][X]) (hi : Irreducible P)
    (hb : 0 < P.natDegree) (x y : K[X]) : order P x y ≤ P.natDegree :=
  order_le_value_degree P hi.ne_zero x y (irreducible_fiber P hi hb x)

/-- Restriction degree over a polynomial coefficient ring. -/
theorem restriction_degree (P : K[X][X][X]) (q : K[X][X]) (d : ℕ)
    (hq : q.natDegree ≤ d) : (P.eval q).natDegree ≤ coordinateWeight d P := by
  rw [eval_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hw := Bivariate.coeff_natDegree_le_degreeX
    (P.comp (C (Polynomial.X ^ d) * Polynomial.X)) j
  rw [comp_C_mul_X_coeff, ← pow_mul,
    natDegree_mul (mem_support_iff.mp hj) (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hw
  have hd := natDegree_mul_le (p := P.coeff j) (q := q ^ j)
  rw [natDegree_pow] at hd
  change _ ≤ coordinateWeight d P at hw
  rw [Nat.mul_comm j q.natDegree] at hd
  exact hd.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right j hq) _).trans hw)

/-- The local restriction divisibility works over the full scalar polynomial ring. -/
theorem restriction_on_site (P : K[X][X][X]) (hP : P ≠ 0) (q : K[X][X])
    (x y : K[X]) (hag : q.eval x = y) :
    (Polynomial.X - C x) ^ order P x y ∣ P.eval q := by
  have hq : Polynomial.X - C x ∣ q - C y := dvd_iff_isRoot.mpr (by simp [hag])
  have he : (P.taylor (C y)).eval (q - C y) = P.eval q := by
    rw [taylor_apply, eval_comp]
    congr 1
    simp
  rw [← he, eval_eq_sum]
  apply Finset.dvd_sum
  intro j _
  have hc : (Polynomial.X - C x) ^ (order P x y - j) ∣ (P.taylor (C y)).coeff j := by
    apply X_sub_C_pow_dvd_of_X_pow_dvd_comp
    have hh := (biMultGE_iff_X_pow_dvd x y P (order P x y)).mp
      ((order_ge_iff P hP x y _).mp le_rfl) j
    have hs : shiftBi x y P = (P.taylor (C y)).map (compRingHom (C x + Polynomial.X)) := by
      simp only [shiftBi, taylor_apply, map_comp, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, coe_compRingHom, C_comp]
      rw [add_comm Polynomial.X (C (C y))]
    rwa [hs, coeff_map] at hh
  have hh := mul_dvd_mul hc (pow_dvd_pow_of_dvd hq j)
  rw [← pow_add] at hh
  exact (pow_dvd_pow _ (by omega)).trans hh

/-- A nonzero head restriction pays the contact sum on its entire agreement core. -/
theorem core_order_le (P : K[X][X][X]) (q : K[X][X]) (he : P.eval q ≠ 0)
    (dom : I ↪ K) (y : I → K[X]) (S : Finset I) (d : ℕ) (hq : q.natDegree ≤ d)
    (hag : ∀ i ∈ S, q.eval (C (dom i)) = y i) :
    ∑ i ∈ S, order P (C (dom i)) (y i) ≤ coordinateWeight d P := by
  have hP : P ≠ 0 := by intro h; simp [h] at he
  have hd : ∀ i ∈ S, (Polynomial.X - C (C (dom i))) ^ order P (C (dom i)) (y i) ∣
      P.eval q := fun i hi => restriction_on_site P hP q _ _ (hag i hi)
  have hp : (∏ i ∈ S, (Polynomial.X - C (C (dom i))) ^ order P (C (dom i)) (y i)) ∣
      P.eval q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply IsCoprime.pow_left
      apply IsCoprime.pow_right
      apply isCoprime_X_sub_C_of_isUnit_sub
      rw [← map_sub]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (dom.injective.ne hij)))
    · exact hd
  have hdeg := natDegree_le_of_dvd hp he
  rw [natDegree_prod S _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hdeg
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using
    hdeg.trans (restriction_degree P q d hq)

/-- Adjacent integers give a nonnegative quadratic over the integers. -/
lemma adjacent (w a : ℤ) : 0 ≤ (w - a) * (w - a - 1) := by
  by_cases h : w ≤ a
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Scaled occupancy needs no division and retains integer site multiplicities. -/
theorem occupancy_charge (own contact : I → ℕ) (b W d e c r : ℕ) (u v : ℤ)
    (huv : u ≤ v) (hcap : ∀ i, contact i ≤ b)
    (hmean : (∑ i, own i) = r * c)
    (hpairs : (∑ i, own i ^ 2) ≤ r * c + r * (r - 1) * d)
    (hmeet : (∑ i, own i * contact i) ≤ r * W) :
    (2 * (v - u) * r - (v - u) * (u + v + 1)) * (W : ℤ)+
      (v - u) * (u + v + 1) * ((W : ℤ) + e * b-∑ i, (contact i : ℤ)) ≥
      b * ((v - u) * (u + v + 1) * e-
        ((r : ℤ) * (r - 1 : ℕ) * d - 2 * v * r * c + v * (v + 1) * Fintype.card I)) := by
  have hpoint (i : I) :
      (v - u) * (u + v + 1) * (contact i : ℤ) ≤
        2 * (v - u) * (own i : ℤ) * contact i+
        b * ((own i : ℤ) ^ 2 - own i - 2 * v * own i + v * (v + 1)) := by
    have h1 := mul_nonneg (show (0 : ℤ) ≤ b - (contact i : ℤ) by
      have hh : (contact i : ℤ) ≤ b := by exact_mod_cast hcap i
      omega)
      (adjacent (own i) v)
    have h2 := mul_nonneg (Int.natCast_nonneg (contact i)) (adjacent (own i) u)
    nlinarith only [h1,h2]
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => hpoint i)
  simp_rw [mul_assoc (2 * (v - u))] at hs
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul] at hs
  have hm : (∑ i, (own i : ℤ)) = (r : ℤ) * c := by exact_mod_cast hmean
  have hp : (∑ i, (own i : ℤ) ^ 2) ≤ (r : ℤ) * c + r * (r - 1 : ℕ) * d := by exact_mod_cast hpairs
  have ht : (∑ i, (own i : ℤ) * contact i) ≤ (r : ℤ) * W := by exact_mod_cast hmeet
  have hmult := mul_le_mul_of_nonneg_left ht (show (0 : ℤ) ≤ 2 * (v - u) by omega)
  have hpair := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg b)
  rw [hm] at hs
  nlinarith only [hs,hmult,hpair]

/-- Exact core occupancy supplies the weighted meet identity, not just its
unweighted version. -/
theorem core_moments {J : Type} [Fintype J] (Cores : J → Finset I) (c d : ℕ)
    (hc : ∀ j, (Cores j).card = c)
    (hd : ∀ j k, j ≠ k → (Cores j ∩ Cores k).card ≤ d) :
    ∃ own : I → ℕ, (∑ i, own i) = Fintype.card J * c ∧
      (∑ i, own i ^ 2) ≤ Fintype.card J * c + Fintype.card J * (Fintype.card J - 1) * d ∧
      ∀ a : I → ℕ, (∑ i, own i * a i) = ∑ j, ∑ i ∈ Cores j, a i := by
  let own : I → ℕ := fun i => ∑ j, if i ∈ Cores j then 1 else 0
  have hw (a : I → ℕ) : (∑ i, own i * a i) = ∑ j, ∑ i ∈ Cores j, a i := by
    simp only [own, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter]
    congr 1
    ext i
    simp
  have hm : (∑ i, own i) = Fintype.card J * c := by
    have hh := hw (fun _ => 1)
    simpa [hc] using hh
  refine ⟨own,hm,?_,hw⟩
  have hpoint (i : I) : own i ^ 2 = ∑ j, ∑ k, if i ∈ Cores j ∩ Cores k then 1 else 0 := by
    rw [sq]
    dsimp [own]
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases hj : i ∈ Cores j <;> by_cases hk : i ∈ Cores k <;> simp [hj,hk]
  have hs : (∑ i, own i ^ 2) = ∑ j, ∑ k, (Cores j ∩ Cores k).card := by
    simp_rw [hpoint]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    simp only [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [hs]
  have hi (j : J) : (∑ k, (Cores j ∩ Cores k).card) ≤ c + (Fintype.card J - 1) * d := by
    rw [← add_sum_erase univ (fun k => (Cores j ∩ Cores k).card) (mem_univ j), inter_self,hc]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _k ∈ univ.erase j, d := sum_le_sum fun k hk => hd j k (ne_of_mem_erase hk).symm
      _ = _ := by simp [card_erase_of_mem]
  have hh := sum_le_sum (s := univ) (fun j _ => hi j)
  simpa only [sum_const,card_univ,smul_eq_mul,Nat.mul_add,Nat.mul_assoc] using hh

#print axioms irreducible_order_le
#print axioms core_order_le
#print axioms occupancy_charge
#print axioms core_moments
end ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyGeometry
