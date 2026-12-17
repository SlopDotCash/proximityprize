/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedHeight

/-! # A lower loss bound for every nonlinear irreducible component

The full discriminant degree bounds contact mass without the extra unit per
site needed when estimating its squarefree part. Every value-separable
polynomial of value degree at least two consumes a degree-proportional loss.
This includes reducible cofactors and repeated copies of irreducible factors
via additivity. Single value-linear components are deliberately excluded.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineComponentLoss
open Polynomial Finset PrimeHDQuadraticDiscriminant ReceivedLineNewtonLoss
open ReceivedLineHeightDiscount ReceivedLineSharedLoss SecondPrimeCoordinateWeight
open CoordinateChartAndHeightSum DiscriminantFactorSplit

private theorem adjacent (m a : ℕ) : (2 * a + 1) * m ≤ m ^ 2 + a * (a + 1) := by
  by_cases h : m ≤ a
  · nlinarith [Nat.zero_le ((a - m) * (a - m + 1))]
  · have : a + 1 ≤ m := by omega
    nlinarith [Nat.zero_le ((m - a) * (m - a - 1))]

/-- Supporting lines for the full discriminant, including its saturated tail. -/
theorem saturated_full (b r a : ℕ) (hb : 2 ≤ b) (ha : a < b) :
    2 * a * r ≤ discOrdQuad b r + a * (a + 1) := by
  by_cases hr : r ≤ b
  · rw [discOrdQuad, ite_eq_left hr]
    have h := adjacent r a
    have he : r * (r - 1) + r = r * r := by cases r <;> simp; ring
    nlinarith
  · have hbr : b ≤ r := by omega
    have hbb : b * (b - 1) + b = b * b := by
      have he := Nat.sub_add_cancel (show 1 ≤ b by omega)
      nlinarith
    have h2 : 2 * b - 2 + 2 = 2 * b := by omega
    have hm := Nat.mul_le_mul_left (2 * b - 2) hbr
    have hd : b * (b - 1) ≤ (2 * b - 2) * r := by nlinarith
    rw [discOrdQuad, ite_eq_right hr]
    have he := Nat.sub_add_cancel hd
    have hlin := Nat.mul_le_mul_right (r - b) (show 2 * a ≤ 2 * b - 2 by omega)
    have he2 : r - b + b = r := by omega
    have hq := adjacent b a
    nlinarith

variable {K I : Type} [Field K] [Fintype I]

/-- The sum of actual vertical discriminant orders uses the full coordinate
weight, with no per-site squarefree loss. No plane-degree bound is needed. -/
theorem full_discriminant_budget_of_discr_ne_zero (F : K[X][X][X]) (d W : ℕ)
    (hF : F ≠ 0) (hb : 2 ≤ F.natDegree) (hw : weight d F ≤ W)
    (hdiscr : F.discr ≠ 0)
    (dom : I ↪ K) (u v : I → K) :
    ∑ x, discOrdQuad F.natDegree (receivedOrder F (dom x) (u x) (v x)) ≤
      (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d := by
  classical
  let P := F.map Bivariate.swap.toRingHom
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hF
  have hdeg : P.natDegree = F.natDegree := natDegree_map_eq_of_injective Bivariate.swap.injective F
  have hdisc : P.discr = Bivariate.swap F.discr :=
    DiscriminantFactorSplit.discr_map_of_natDegree_eq (R := K[X][X]) (S := K[X][X])
      Bivariate.swap.toRingHom F hdeg
  have hD : Bivariate.swap F.discr ≠ 0 := by
    intro hz
    exact hdiscr (Bivariate.swap.injective (hz.trans (map_zero _).symm))
  let ord := fun x => discOrdQuad F.natDegree (receivedOrder F (dom x) (u x) (v x))
  have hdiv : ∀ x, (Polynomial.X - C (C (dom x))) ^ (ord x) ∣ Bivariate.swap F.discr := by
    intro x
    have hh := X_sub_C_pow_dvd_discr_of_biMultGE (C (dom x))
      (C (u x) + Polynomial.X * C (v x) : K[X]) P (hdeg ▸ hb) (receivedOrder F (dom x) (u x) (v x))
      ((order_ge_iff P hP _ _ _).mp le_rfl)
    rw [hdeg, hdisc] at hh
    exact hh
  have hp : (∏ x, (Polynomial.X - C (C (dom x))) ^ (ord x)) ∣ Bivariate.swap F.discr := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      have hs : IsUnit (C (dom x) - C (dom y) : K[X]) := by
        rw [← map_sub]
        exact ((sub_ne_zero.mpr (fun he => hxy (dom.injective he))).isUnit).map C
      exact (isCoprime_X_sub_C_of_isUnit_sub hs).pow_left.pow_right
    · intro x _; exact hdiv x
  have hd : (∏ x, (Polynomial.X - C (C (dom x))) ^ (ord x)).natDegree = ∑ x, ord x := by
    rw [natDegree_prod univ _ (fun x _ => pow_ne_zero _ (X_sub_C_ne_zero (C (dom x))))]
    simp [natDegree_pow]
  have hh := natDegree_le_of_dvd hp hD
  rw [hd] at hh
  change ∑ x, ord x ≤ Bivariate.natDegreeY (Bivariate.swap F.discr) at hh
  rw [Bivariate.natDegreeY_swap] at hh
  exact hh.trans (discr_degreeX_le F hb (fun j i k hn => (coeff_weight_le d F hn).trans hw))

/-- Every nonlinear factor consumes a minimum signed error loss. The slope is
free, so several lower bounds can be combined in an exact allocation. -/
theorem loss_lower_of_discr_ne_zero (F : K[X][X][X]) (d e a : ℕ)
    (hF : F ≠ 0) (hb : 2 ≤ F.natDegree)
    (hdiscr : F.discr ≠ 0) (ha : a < F.natDegree)
    (dom : I ↪ K) (u v : I → K) :
    2 * (a : ℤ) * ((weight d F : ℤ) + e * F.natDegree) -
      (((2 * F.natDegree - 2) * weight d F - F.natDegree * (F.natDegree - 1) * d : ℕ) : ℤ) -
      Fintype.card I * (a * (a + 1) : ℕ) ≤ 2 * a * loss d e F dom u v := by
  have hd := full_discriminant_budget_of_discr_ne_zero F d (weight d F) hF hb le_rfl hdiscr dom u v
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    saturated_full F.natDegree (receivedOrder F (dom x) (u x) (v x)) a hb ha)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hs
  have hmass : 2 * a * (∑ x, receivedOrder F (dom x) (u x) (v x)) ≤
      ((2 * F.natDegree - 2) * weight d F - F.natDegree * (F.natDegree - 1) * d)+
      Fintype.card I * (a * (a + 1)) := by
    calc
      _ ≤ _ := hs
      _ ≤ _ := Nat.add_le_add_right hd _
      _ = _ := by ring
  have hm : (2 : ℤ) * a * (∑ x, (receivedOrder F (dom x) (u x) (v x) : ℤ)) ≤
      (((2 * F.natDegree - 2) * weight d F - F.natDegree * (F.natDegree - 1) * d : ℕ) : ℤ)+
      Fintype.card I * (a * (a + 1) : ℕ) := by exact_mod_cast hmass
  unfold ReceivedLineSharedLoss.loss
  nlinarith only [hm]

/-- Every nonlinear irreducible consumes a degree-proportional signed loss.
The characteristic need only avoid its value degree. The conclusion is useful
when `2*e+d>n`, and requires neither a section family nor a plane-degree bound. -/
theorem loss_degree_lower_of_discr_ne_zero (F : K[X][X][X]) (d e : ℕ)
    (hF : F ≠ 0) (hb : 2 ≤ F.natDegree)
    (hdiscr : F.discr ≠ 0) (dom : I ↪ K) (u v : I → K) :
    (F.natDegree : ℤ) * (2 * (e : ℤ) + d - Fintype.card I) ≤
      2 * ReceivedLineSharedLoss.loss d e F dom u v := by
  let b := F.natDegree
  let W := weight d F
  have hlead := leadingCoeff_ne_zero.mpr hF
  have hlead2 := leadingCoeff_ne_zero.mpr hlead
  have hlead3 := leadingCoeff_ne_zero.mpr hlead2
  have hw : b * d ≤ W := (Nat.le_add_left _ _).trans (coeff_weight_le d F hlead3)
  have hg : 2 * b - 2 = 2 * (b - 1) := by omega
  have hA : b * (b - 1) * d ≤ (2 * b - 2) * W := by
    rw [hg]
    have hh := Nat.mul_le_mul_left (b - 1) hw
    nlinarith
  have h := loss_lower_of_discr_ne_zero F d e (b - 1) hF hb hdiscr (by dsimp [b]; omega) dom u v
  have hsub : (((2 * b - 2) * W - b * (b - 1) * d : ℕ) : ℤ) =
      2 * ((b : ℤ) - 1) * W - (b : ℤ) * ((b : ℤ) - 1) * d := by
    rw [Nat.cast_sub hA, hg]
    push_cast
    rw [Nat.cast_sub (show 1 ≤ b by dsimp [b]; omega)]
    norm_num
  change 2 * ((b - 1 : ℕ) : ℤ) * ((W : ℤ) + e * b) -
      (((2 * b - 2) * W - b * (b - 1) * d : ℕ) : ℤ) -
      Fintype.card I * ((b - 1) * (b - 1 + 1) : ℕ) ≤ _ at h
  rw [hsub] at h
  push_cast at h
  rw [Nat.cast_sub (show 1 ≤ b by dsimp [b]; omega)] at h
  norm_num only [Nat.cast_one] at h
  have hbz : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hp : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have hh : ((b : ℤ) - 1) * ((b : ℤ) * (2 * (e : ℤ) + d - Fintype.card I)) ≤
      ((b : ℤ) - 1) * (2 * ReceivedLineSharedLoss.loss d e F dom u v) := by
    nlinarith only [h]
  exact (mul_le_mul_iff_right₀ hp).mp hh

/-- Irreducible specialization of the nonzero-discriminant bound. -/
theorem loss_degree_lower (F : K[X][X][X]) (d e : ℕ)
    (hi : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hchar : (F.natDegree : K) ≠ 0) (dom : I ↪ K) (u v : I → K) :
    (F.natDegree : ℤ) * (2 * (e : ℤ) + d - Fintype.card I) ≤
      2 * ReceivedLineSharedLoss.loss d e F dom u v :=
  loss_degree_lower_of_discr_ne_zero F d e hi.ne_zero hb (discr_ne_zero F hi hb hchar) dom u v

/-- Repeated copies pay repeatedly; multiplicity is not discarded. -/
theorem power_loss_degree_lower (F : K[X][X][X]) (d e a : ℕ)
    (hi : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hchar : (F.natDegree : K) ≠ 0) (dom : I ↪ K) (u v : I → K) :
    (a : ℤ) * F.natDegree * (2 * (e : ℤ) + d - Fintype.card I) ≤
      2 * ReceivedLineSharedLoss.loss d e (F ^ a) dom u v := by
  have h := mul_le_mul_of_nonneg_left (loss_degree_lower F d e hi hb hchar dom u v)
    (show (0 : ℤ) ≤ a by positivity)
  rw [ReceivedLineSharedLoss.loss_pow d e a F hi.ne_zero]
  nlinarith only [h]

/-- A separable nonlinear cofactor must consume loss before the chosen factor
is priced. This also covers cofactors that split into distinct linear factors. -/
theorem cofactor_reserve (F H : K[X][X][X]) (d e : ℕ)
    (hF : F ≠ 0) (hH : H ≠ 0) (hb : 2 ≤ H.natDegree) (hdiscr : H.discr ≠ 0)
    (dom : I ↪ K) (u v : I → K) :
    2 * ReceivedLineSharedLoss.loss d e F dom u v +
      (H.natDegree : ℤ) * (2 * (e : ℤ) + d - Fintype.card I) ≤
      2 * ReceivedLineSharedLoss.loss d e (F * H) dom u v := by
  rw [ReceivedLineSharedLoss.loss_mul d e F H hF hH]
  have hh := loss_degree_lower_of_discr_ne_zero H d e hH hb hdiscr dom u v
  linarith

/-- Integer resource form of the cofactor reserve. A nonnegative chosen loss
and a nonzero complementary discriminant force a real deduction from the
single parent budget, rounded upward once. -/
theorem natural_cofactor_reserve (F H : K[X][X][X]) (d e : ℕ)
    (hF : F ≠ 0) (hH : H ≠ 0) (hb : 2 ≤ H.natDegree) (hdiscr : H.discr ≠ 0)
    (dom : I ↪ K) (u v : I → K) (hn : Fintype.card I ≤ 2 * e + d)
    (hpos : 0 ≤ ReceivedLineSharedLoss.loss d e F dom u v) :
    (weight d F + e * F.natDegree - ∑ x, receivedOrder F (dom x) (u x) (v x)) +
      (H.natDegree * (2 * e + d - Fintype.card I) + 1) / 2 ≤
    weight d (F * H) + e * (F * H).natDegree - ∑ x, receivedOrder (F * H) (dom x) (u x) (v x) := by
  have hC : (0 : ℤ) ≤ 2 * (e : ℤ) + d - Fintype.card I := by
    have hz : (Fintype.card I : ℤ) ≤ 2 * (e : ℤ) + d := by exact_mod_cast hn
    omega
  have hHloss := loss_degree_lower_of_discr_ne_zero H d e hH hb hdiscr dom u v
  have hHpos : 0 ≤ ReceivedLineSharedLoss.loss d e H dom u v := by
    have hh := mul_nonneg (show (0 : ℤ) ≤ H.natDegree by positivity) hC
    omega
  have hQpos : 0 ≤ ReceivedLineSharedLoss.loss d e (F * H) dom u v := by
    rw [ReceivedLineSharedLoss.loss_mul d e F H hF hH]
    exact add_nonneg hpos hHpos
  have h := cofactor_reserve F H d e hF hH hb hdiscr dom u v
  have hf := ReceivedLineSharedHeight.natural_loss d e F dom u v
  have hq := ReceivedLineSharedHeight.natural_loss d e (F * H) dom u v
  rw [max_eq_right hpos] at hf
  rw [max_eq_right hQpos] at hq
  rw [← hf, ← hq] at h
  have hcast : ((H.natDegree * (2 * e + d - Fintype.card I) : ℕ) : ℤ) =
      (H.natDegree : ℤ) * (2 * (e : ℤ) + d - Fintype.card I) := by
    rw [Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    rfl
  rw [← hcast] at h
  have hh : 2 * (weight d F + e * F.natDegree - ∑ x, receivedOrder F (dom x) (u x) (v x)) +
      H.natDegree * (2 * e + d - Fintype.card I) ≤
      2 * (weight d (F * H) + e * (F * H).natDegree
        - ∑ x, receivedOrder (F * H) (dom x) (u x) (v x)) := by
    exact_mod_cast h
  omega

#print axioms natural_cofactor_reserve
#print axioms cofactor_reserve
#print axioms loss_degree_lower_of_discr_ne_zero
#print axioms loss_degree_lower
#print axioms power_loss_degree_lower
#print axioms saturated_full
#print axioms full_discriminant_budget_of_discr_ne_zero
#print axioms loss_lower_of_discr_ne_zero
end ArkLib.ProximityGap.Frontier.ReceivedLineComponentLoss
