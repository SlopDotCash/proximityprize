/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaRootPackets

/-! # Discriminant order on a split chart

Map the global discriminant to a splitting field by transporting
the fixed-size resultant. Padding on the derivative side costs
nothing for the monic root product, even if the derivative loses
degree in positive characteristic. -/

set_option autoImplicit false
set_option warningAsError true
namespace ProximityGap.McaRootPackets

open Finset Polynomial
variable {ι κ E F R : Type*} [Field E] [Field F] [CommRing R]

private theorem monic_padding (f : E[X]) (hf : f.Monic) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) = resultant f f.derivative := by
  have h := resultant_add_right_deg f f.derivative f.natDegree f.derivative.natDegree
    (f.natDegree - 1 - f.derivative.natDegree) le_rfl
  rwa [Nat.add_sub_of_le (natDegree_derivative_le f), coeff_natDegree, hf.leadingCoeff,
    one_pow, one_mul] at h

/-- Translation leaves all root differences unchanged. -/
theorem signedDisc_shift (s : Finset ι) (r : ι → E) (z : E) :
    signedDisc s (fun a => r a + z) = signedDisc s r := by
  classical
  simp only [signedDisc_eq, add_sub_add_right_eq_sub]

/-- A nonmonic split polynomial contributes exactly two fewer powers of
the leading coefficient than twice its degree. -/
theorem split_discr (P : R[X]) (hdeg : 0 < P.natDegree) (φ : R →+* E)
    (hc : φ P.leadingCoeff ≠ 0) (s : Finset ι) (r : ι → E)
    (hsplit : P.map φ = C (φ P.leadingCoeff) * ∏ a ∈ s, (X - C (r a))) :
    (φ P.leadingCoeff) ^ (2 * (P.natDegree - 1)) * signedDisc s r =
      (-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * φ P.discr := by
  let f := ∏ a ∈ s, (X - C (r a))
  have hf : f.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have he : f.natDegree = P.natDegree := by
    have H := natDegree_map_of_leadingCoeff_ne_zero φ hc
    rw [hsplit, natDegree_C_mul hc] at H
    exact H
  have pad : resultant f f.derivative P.natDegree (P.natDegree - 1) = signedDisc s r := by
    rw [← he, monic_padding f hf]
    rfl
  have H := congrArg φ (resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg))
  rw [← resultant_map_map, ← derivative_map, hsplit, derivative_C_mul,
    resultant_C_mul_left, resultant_C_mul_right, pad, map_mul, map_mul, map_pow,
    map_neg, map_one] at H
  apply mul_left_cancel₀ hc
  calc
    _ = (φ P.leadingCoeff) ^ (P.natDegree - 1) *
        ((φ P.leadingCoeff) ^ P.natDegree * signedDisc s r) := by
      rw [← mul_assoc, ← pow_succ', ← mul_assoc, ← pow_add,
        show 2 * (P.natDegree - 1) + 1 = P.natDegree - 1 + P.natDegree by omega]
    _ = _ := H.trans (by ring)

/-- At sites where the leading coefficient is a unit, a local splitting
of the mapped polynomial suffices to compute the global multiplicity.
The packet roots may be centered at any z. -/
theorem PacketData.split_chart_order (p : PacketData ι κ E) (P : F[X][X])
    (hdeg : 0 < P.natDegree) (hd : P.discr ≠ 0) (y : F) (φ : F[X] →+* E)
    (hparam : p.ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ))
    (hunits : ∀ q : F[X], q.eval y ≠ 0 → p.ν (φ q) = 0)
    (hunit : P.leadingCoeff.eval y ≠ 0) (z : E)
    (hsplit : P.map φ = C (φ P.leadingCoeff) * ∏ a ∈ p.roots, (X - C (p.r a + z))) :
    p.ν (signedDisc p.roots p.r) = ((P.discr.rootMultiplicity y : ℚ) : WithTop ℚ) := by
  have hu := hunits _ hunit
  have hc : φ P.leadingCoeff ≠ 0 := by
    intro h
    rw [h, p.ν.map_zero] at hu
    exact WithTop.top_ne_coe hu
  have H := split_discr P hdeg φ hc p.roots (fun a => p.r a + z) hsplit
  rw [signedDisc_shift] at H
  let a := (φ P.leadingCoeff) ^ (2 * (P.natDegree - 1))
  let b := (-1 : E) ^ (P.natDegree * (P.natDegree - 1) / 2)
  apply p.chart_order P.discr hd y φ hparam hunits (a⁻¹ * b)
  · simp [a, b, hu]
  · rw [mul_assoc]
    exact ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hc)).mpr H.symm).symm

/-- The restriction of a normalized local valuation to global site polynomials. -/
theorem order_map (q : F[X]) (hq : q ≠ 0) (y : F) (φ : F[X] →+* E)
    (ν : AddValuation E (WithTop ℚ))
    (hparam : ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ))
    (hunits : ∀ f : F[X], f.eval y ≠ 0 → ν (φ f) = 0) :
    ν (φ q) = (q.rootMultiplicity y : WithTop ℚ) := by
  obtain ⟨f, hf, hn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq y
  rw [dvd_iff_isRoot, IsRoot] at hn
  conv_lhs => rw [hf, map_mul, map_pow, ν.map_mul, ν.map_pow, hparam, hunits f hn, add_zero]
  rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one, WithTop.coe_natCast]

/-- Exact valuation formula allowing a nonunit leading coefficient and
roots with poles. The correction charges its full order 2d−2 times. -/
theorem split_chart_order_sum (P : F[X][X]) (hdeg : 0 < P.natDegree) (hd : P.discr ≠ 0)
    (y : F) (φ : F[X] →+* E) (ν : AddValuation E (WithTop ℚ))
    (hparam : ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ))
    (hunits : ∀ q : F[X], q.eval y ≠ 0 → ν (φ q) = 0)
    (hc : φ P.leadingCoeff ≠ 0) (s : Finset ι) (r : ι → E) (z : E)
    (hsplit : P.map φ = C (φ P.leadingCoeff) * ∏ a ∈ s, (X - C (r a + z))) :
    (P.discr.rootMultiplicity y : WithTop ℚ) =
      (2 * P.natDegree - 2) • ν (φ P.leadingCoeff) + ν (signedDisc s r) := by
  have H := congrArg ν (split_discr P hdeg φ hc s (fun a => r a + z) hsplit)
  rw [signedDisc_shift, ν.map_mul, ν.map_pow, ν.map_mul, ν.map_pow, ν.map_neg,
    ν.map_one, smul_zero, zero_add, order_map _ hd y φ ν hparam hunits, Nat.mul_sub,
    Nat.mul_one] at H
  exact H.symm

#print axioms split_discr
#print axioms PacketData.split_chart_order
#print axioms split_chart_order_sum

end ProximityGap.McaRootPackets
