/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineHeightDiscount

/-! # Aggregate factor contacts give actual tangent-height discounts

The supporting lines of the quadratic discriminant order remain valid in
its saturated linear tail. No nonzero-fiber or local-order cap is needed.
The resulting height bound concerns actual polynomial factors and sections.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineFactorHeight
open Polynomial Finset
open PrimeHDQuadraticDiscriminant ReceivedLineDiscriminantDiscount
open ReceivedLineNewtonLoss ReceivedLineHeightDiscount
open CoordinateChartAndHeightSum
open ArkLib.ProximityGap.RepeatedSectionSpecialization

/-- Supporting lines remain valid beyond value degree, where discriminant
order grows linearly. The guard `a < b` is essential. -/
theorem saturated_discount (b r a : ℕ) (hb : 2 ≤ b) (ha : a < b) :
    2 * a * r ≤ (discOrdQuad b r - 1) + a * (a + 1) + 1 := by
  by_cases hr : r ≤ b
  · simpa only [discOrdQuad, ite_eq_left hr] using quadratic_discount r a
  · have hbr : b ≤ r := by omega
    have hbb : b * (b - 1) + b = b ^ 2 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
      ring
    have h2 : 2 * b - 2 + 2 = 2 * b := by omega
    have hbig : b * (b - 1) ≤ (2 * b - 2) * r := by
      have h := Nat.mul_le_mul_left (2 * b - 2) hbr
      nlinarith
    have hd : discOrdQuad b r + b * (b - 1) = (2 * b - 2) * r := by
      rw [discOrdQuad, ite_eq_right hr, Nat.sub_add_cancel hbig]
    have hlin := Nat.mul_le_mul_right (r - b) (show 2 * a ≤ 2 * b - 2 by omega)
    have hdiff : r - b + b = r := Nat.sub_add_cancel hbr
    have hquad := quadratic_discount b a
    have hsub : b * (b - 1) - 1 + 1 = b * (b - 1) := by
      have : 1 ≤ b * (b - 1) := by nlinarith
      omega
    have htrunc : discOrdQuad b r ≤ (discOrdQuad b r - 1) + 1 := by omega
    nlinarith

/-- A first-moment discount without a local-order upper bound. -/
theorem mass_discount {ι : Type*} (T : Finset ι) (r : ι → ℕ) (b a R : ℕ)
    (hb : 2 ≤ b) (ha : a < b) (hr : R ≤ ∑ i ∈ T, r i) :
    2 * a * R - T.card * (a * (a + 1) + 1) ≤ ∑ i ∈ T, (discOrdQuad b (r i) - 1) := by
  have hh := sum_le_sum (s := T) (fun i _ => saturated_discount b (r i) a hb ha)
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hh
  have hm := Nat.mul_le_mul_left (2 * a) hr
  have he : T.card * (a * (a + 1) + 1) = T.card * (a * (a + 1)) + T.card := by ring
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith

private lemma nat_budget (n d b w V W R S : ℕ) (hd : d ≤ n)
    (h : ((n : ℤ) - d) * b + w - (((n : ℤ) - d) * V + W - R) ≤ S) :
    (n - d) * b + w - ((n - d) * V + W - R) ≤ S := by
  rw [← Nat.cast_sub hd] at h
  have hR : (((n - d) * V + W : ℕ) : ℤ) - R ≤ ((n - d) * V + W - R : ℕ) := by omega
  have hc : (((n - d) * b + w : ℕ) : ℤ) ≤ (S : ℤ) + ((n - d) * V + W - R : ℕ) := by
    push_cast at hR ⊢
    linarith
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast hc)

/-- Natural-number form of the multiplicative loss bound over any integral domain. -/
theorem factor_mass_generic {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι]
    (P Q : A[X][X]) (hQ : Q ≠ 0) (hdvd : P ∣ Q)
    (x y : ι → A) (hsep : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (d V W R : ℕ) (hd : d ≤ Fintype.card ι) (hv : Q.natDegree ≤ V)
    (hw : coordinateWeight d Q ≤ W) (hr : R ≤ ∑ i, order Q (x i) (y i)) :
    (Fintype.card ι - d) * P.natDegree + coordinateWeight d P-
      ((Fintype.card ι - d) * V + W - R) ≤ ∑ i, order P (x i) (y i) := by
  apply nat_budget _ _ _ _ _ _ _ _ hd
  simpa only [Nat.cast_sum] using factor_order_budget d V W R P Q hQ hdvd x y hsep hd hv hw hr

variable {K : Type} [Field K]

private lemma oriented_ne_zero (Q : K[X][X][X]) (hQ : Q ≠ 0) :
    Q.map Bivariate.swap.toRingHom ≠ 0 :=
  (Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hQ

private lemma oriented_degree (P : K[X][X][X]) :
    (P.map Bivariate.swap.toRingHom).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective Bivariate.swap.injective P

private lemma oriented_dvd (F Q : K[X][X][X]) (h : F ∣ Q) :
    F.map Bivariate.swap.toRingHom ∣ Q.map Bivariate.swap.toRingHom :=
  Polynomial.map_dvd Bivariate.swap.toRingHom h

private lemma received_sum (T : Finset K) (u v : K → K) (P : K[X][X][X]) :
    ∑ i : T, order (P.map Bivariate.swap.toRingHom) (C (i : K))
      (C (u i) + Polynomial.X * C (v i)) = ∑ i ∈ T, receivedOrder P i (u i) (v i) := by
  classical
  exact Finset.sum_coe_sort T (fun i => receivedOrder P i (u i) (v i))

private lemma separated_constants (T : Finset K) :
    ∀ i j : T, i ≠ j → IsUnit (C (i : K) - C (j : K) : K[X]) := by
  intro i j hij
  rw [← map_sub]
  exact ((sub_ne_zero.mpr (fun he => hij (Subtype.ext he))).isUnit).map C

/-- An explicit contact budget for a divisor, in the surface's original
coordinate chart. Content and repeated factors are permitted. -/
theorem factor_mass (F Q : K[X][X][X]) (hQ : Q ≠ 0) (hdvd : F ∣ Q)
    (T : Finset K) (u v : K → K) (d V W R : ℕ)
    (hd : d ≤ T.card) (hv : Q.natDegree ≤ V)
    (hw : coordinateWeight d (Q.map Bivariate.swap.toRingHom) ≤ W)
    (hr : R ≤ ∑ x ∈ T, receivedOrder Q x (u x) (v x)) :
    (T.card - d) * F.natDegree + coordinateWeight d (F.map Bivariate.swap.toRingHom) -
      ((T.card - d) * V + W - R) ≤ ∑ x ∈ T, receivedOrder F x (u x) (v x) := by
  classical
  have hv' : (Q.map Bivariate.swap.toRingHom).natDegree ≤ V :=
    (oriented_degree Q).le.trans hv
  have hr' : R ≤ ∑ i : T, order (Q.map Bivariate.swap.toRingHom) (C (i : K))
      (C (u i) + Polynomial.X * C (v i)) := (received_sum T u v Q).symm ▸ hr
  have hh := factor_mass_generic (A := K[X]) (ι := T) (F.map Bivariate.swap.toRingHom)
    (Q.map Bivariate.swap.toRingHom) (oriented_ne_zero Q hQ) (oriented_dvd F Q hdvd)
    (fun i : T => C (i : K)) (fun i : T => C (u i) + Polynomial.X * C (v i))
    (separated_constants T) d V W R (by simpa only [Fintype.card_coe] using hd) hv' hw hr'
  rw [Fintype.card_coe, oriented_degree] at hh
  exact hh.trans_eq (received_sum T u v F)

/-- Height bound from an aggregate received-line contact mass. The vertical
orders and the geometric saving are derived, not supplied as hypotheses. -/
theorem height_of_mass [Infinite K]
    (F : K[X][X][X]) {d W m : ℕ}
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree
          → (r : K) ≠ 0)
    (T : Finset K) (u v : K → K) (a R : ℕ) (ha : a < F.natDegree)
    (hR : R ≤ ∑ x ∈ T, receivedOrder F x (u x) (v x))
    (S : Finset K) (q : K → K[X])
    (hF0 : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hFgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let A := (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d
    let G := (2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1)
    let E := 2 * a * R - T.card * (a * (a + 1) + 1)
    ∑ z ∈ S, ((tangentPair (L := FractionRing K[X]) F z (q z)).2).natDegree ≤
      2 * (A - E) * G + 2 * W * m := by
  have hh := total_denominator_height_le_of_received_lines F hFirr hb hTot hWt
      hchar T u v S q hF0 hFgood
  have he := mass_discount T (fun x => receivedOrder F x (u x) (v x)) F.natDegree a R hb ha hR
  exact hh.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left he _))) _)

theorem capped_growth (u C L B x y : ℕ) (hxy : x ≤ y) :
    u * (C + y - L) - B ≤ (u * (C + x - L) - B) + u * (y - x) := by
  have h : C + y - L ≤ C + x - L + (y - x) := by omega
  have hm := Nat.mul_le_mul_left u h
  rw [Nat.mul_add] at hm
  omega

theorem discounted_weight_mono (v u A C L B x y : ℕ) (huv : u ≤ v) (hxy : x ≤ y) :
    (v * x - A) - (u * (C + x - L) - B) ≤ (v * y - A) - (u * (C + y - L) - B) := by
  by_cases hx : v * x ≤ A
  · rw [Nat.sub_eq_zero_of_le hx, Nat.zero_sub]
    exact Nat.zero_le _
  have hgrow := capped_growth u C L B x y hxy
  have hlin := Nat.mul_le_mul_right (y - x) huv
  have hstep : v * (y - x) + v * x = v * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hxy]
  omega

/-- The complete factor-height bound: only the parent's aggregate contact is
supplied; the factor's order and discriminant saving are both derived. -/
theorem height_of_factor [Infinite K]
    (F Q : K[X][X][X]) {d W m V Wq Rq : ℕ}
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree) (hQ : Q ≠ 0) (hdvd : F ∣ Q)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree
          → (r : K) ≠ 0)
    (T : Finset K) (u v : K → K) (a : ℕ) (ha : a < F.natDegree)
    (hd : d ≤ T.card) (hv : Q.natDegree ≤ V)
    (hwq : coordinateWeight d (Q.map Bivariate.swap.toRingHom) ≤ Wq)
    (hrq : Rq ≤ ∑ x ∈ T, receivedOrder Q x (u x) (v x))
    (S : Finset K) (q : K → K[X])
    (hF0 : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hFgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let A := (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d
    let G := (2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1)
    let R := (T.card - d) * F.natDegree + coordinateWeight d (F.map Bivariate.swap.toRingHom)-
      ((T.card - d) * V + Wq - Rq)
    let E := 2 * a * R - T.card * (a * (a + 1) + 1)
    ∑ z ∈ S, ((tangentPair (L := FractionRing K[X]) F z (q z)).2).natDegree ≤
      2 * (A - E) * G + 2 * W * m :=
  height_of_mass F hFirr hb hTot hWt hchar T u v a _ ha
    (factor_mass F Q hQ hdvd T u v d V Wq Rq hd hv hwq hrq) S q hF0 hFgood

/-- A fully numerical weight cap suffices: the discount may be evaluated at
that cap, even though the actual factor can have smaller weight. -/
theorem height_of_factor_weight_cap [Infinite K]
    (F Q : K[X][X][X]) {d W m V Wq Rq : ℕ}
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree) (hQ : Q ≠ 0) (hdvd : F ∣ Q)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree
          → (r : K) ≠ 0)
    (T : Finset K) (u v : K → K) (a : ℕ) (ha : a < F.natDegree)
    (hd : d ≤ T.card) (hv : Q.natDegree ≤ V)
    (hwq : coordinateWeight d (Q.map Bivariate.swap.toRingHom) ≤ Wq)
    (hrq : Rq ≤ ∑ x ∈ T, receivedOrder Q x (u x) (v x))
    (S : Finset K) (q : K → K[X])
    (hF0 : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hFgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let A := (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d
    let G := (2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1)
    let R := (T.card - d) * F.natDegree + W - ((T.card - d) * V + Wq - Rq)
    let E := 2 * a * R - T.card * (a * (a + 1) + 1)
    ∑ z ∈ S, ((tangentPair (L := FractionRing K[X]) F z (q z)).2).natDegree ≤
      2 * (A - E) * G + 2 * W * m := by
  let w := SecondPrimeCoordinateWeight.weight d F
  have hw : w ≤ W := SecondPrimeCoordinateWeight.weight_le_of_coeff d F hWt
  have hwdef : coordinateWeight d (F.map Bivariate.swap.toRingHom) = w := rfl
  have hchar' : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * w - F.natDegree * (F.natDegree - 1) * d) F.natDegree
          → (r : K) ≠ 0 := by
    intro r hr hle
    apply hchar r hr
    exact hle.trans (max_le_max
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hw) _) le_rfl)
  have hh := height_of_factor F Q hFirr hb hQ hdvd hTot
    (fun j i k hne => SecondPrimeCoordinateWeight.coeff_weight_le d F hne)
    hchar' T u v a ha hd hv hwq hrq S q hF0 hFgood
  dsimp only at hh ⊢
  rw [hwdef] at hh
  have hmono := discounted_weight_mono (2 * F.natDegree - 2) (2 * a)
    (F.natDegree * (F.natDegree - 1) * d) ((T.card - d) * F.natDegree)
    ((T.card - d) * V + Wq - Rq) (T.card * (a * (a + 1) + 1)) w W (by omega) hw
  exact hh.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hmono))
    (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hw)))

/-- The first excluded slope fails already one order above the value degree. -/
theorem slope_guard_sharp (b : ℕ) (hb : 2 ≤ b) :
    (discOrdQuad b (b + 1) - 1) + b * (b + 1) + 1 < 2 * b * (b + 1) := by
  have hbb : b * (b - 1) + b = b * b := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
  have htwo : 2 * b - 2 + 2 = 2 * b := by omega
  have hbig : b * (b - 1) + 1 ≤ (2 * b - 2) * (b + 1) := by nlinarith
  have hd : discOrdQuad b (b + 1) + b * (b - 1) = (2 * b - 2) * (b + 1) := by
    rw [discOrdQuad, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  have hpos : 1 ≤ discOrdQuad b (b + 1) := by omega
  have hs : discOrdQuad b (b + 1) - 1 + 1 = discOrdQuad b (b + 1) := Nat.sub_add_cancel hpos
  nlinarith

#print axioms saturated_discount
#print axioms mass_discount
#print axioms factor_mass_generic
#print axioms factor_mass
#print axioms height_of_factor
#print axioms height_of_factor_weight_cap
#print axioms discounted_weight_mono
#print axioms slope_guard_sharp
#print axioms height_of_mass
end ArkLib.ProximityGap.Frontier.ReceivedLineFactorHeight
