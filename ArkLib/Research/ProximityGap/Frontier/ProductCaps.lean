/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CoupledIncidence
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Deletion with a quadratic coefficient and product-dependent supports

Treat the equation as a univariate polynomial in the last jet over a
coefficient domain. The evaluation maps may specialize all jet variables.
The numerical checks use the ranks, moments, maximum losses and residual
charges computed by product_caps.py. See product-caps.md for the external
interpolation, geometry, and maximizations.
-/

namespace ProximityGap.ProductCaps

open Polynomial
open scoped Function

/-- If the auxiliary vanishes on the trajectories with nonzero quadratic
coefficient, multiplying by that coefficient covers all the trajectories.
Some prime factor involving the last jet still fails to divide the result. -/
theorem quadratic_deletion {R S I T : Type*} [CommRing R] [IsDomain R]
    [DecompositionMonoid R[X]] [CommRing S]
    (s : Finset I) (H : I → R[X]) (Q : R[X]) (ev : T → R[X] →+* S)
    (hprime : ∀ i ∈ s, Prime (H i))
    (hpos : ∀ i ∈ s, 0 < (H i).natDegree)
    (hpair : (s : Set I).Pairwise (IsRelPrime on H))
    (hdeg : (∏ i ∈ s, H i).natDegree = 2)
    (hmiss : ¬ (∏ i ∈ s, H i) ∣ Q)
    (hvan : ∀ t, ev t (C ((∏ i ∈ s, H i).coeff 2)) ≠ 0 → ev t Q = 0) :
    let P := Q * C ((∏ i ∈ s, H i).coeff 2)
    (∃ i ∈ s, ¬ H i ∣ P) ∧ ∀ t, ev t P = 0 := by
  let G := ∏ i ∈ s, H i
  have hg : G ≠ 0 := by
    intro he
    change G.natDegree = 2 at hdeg
    simp [he] at hdeg
  have hc : G.coeff 2 ≠ 0 := by
    change G.natDegree = 2 at hdeg
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hg
  have hC : C (G.coeff 2) ≠ 0 := C_ne_zero.mpr hc
  constructor
  · by_contra! hall
    apply hmiss
    refine Finset.prod_dvd_of_isRelPrime hpair fun i hi => ?_
    refine ((hprime i hi).dvd_or_dvd (hall i hi)).resolve_right ?_
    exact not_dvd_of_natDegree_lt hC (by simpa only [natDegree_C] using hpos i hi)
  · intro t
    change ev t (Q * C (G.coeff 2)) = 0
    rw [map_mul]
    by_cases h : ev t (C (G.coeff 2)) = 0
    · exact mul_eq_zero_of_right _ h
    · exact mul_eq_zero_of_left (hvan t h) _

#print axioms quadratic_deletion

theorem rate_2_linear :
    CoupledIncidence.checkWithPadding 2 724077938 2330 1628 3109 39 50 1679985831617
      18717188689081140 30054091420472 56611410345784070
      18811 13438 25048 5486638185688319484262 1096017745976791794
      16705815289142315417126 11626289286260848211411 68353132630065094800159125690
      8 7 184277835221 603979776 48422703193487572992 0 0 = true := by
  decide +kernel

#print axioms rate_2_linear

theorem rate_2_multiple :
    CoupledIncidence.checkWithPadding 2 724077938 2330 1628 3109 39 50 1679985831617
      18717188689081140 30054091420472 56611410345784070
      18811 13438 25048 5199711605746088503689 1040898998679534303
      15892847899198247110604 10962154782133940236955 58594206334615395325614964748
      8 7 184277835221 603979776 48422703193487572992 0 0 = true := by
  decide +kernel

#print axioms rate_2_multiple

theorem rate_4_linear :
    CoupledIncidence.checkWithPadding 4 475641313 2330 2215 4089 44 47 1099334363126
      53585707715208199 133659186793005 333036935998152580
      12155 11787 21495 1134069546344468894075 551860547747167693
      7246562089512431172158 5130545100827702907244 27605602461650609833706393313
      14 8 35770604944165 38654705664 117597993469898391552 0 0 = true := by
  decide +kernel

#print axioms rate_4_linear

theorem rate_4_multiple :
    CoupledIncidence.checkWithPadding 4 475641313 2330 2215 4089 44 47 1099334363126
      53585707715208199 133659186793005 333036935998152580
      12155 11787 21495 1104950546054421348995 538292163394584295
      7074775737312932840915 4985743003359314091139 26239670554002058644234464179
      14 8 35770604944165 38654705664 117597993469898391552 0 0 = true := by
  decide +kernel

#print axioms rate_4_multiple

theorem rate_8_linear :
    CoupledIncidence.checkWithPadding 8 312850697 3200 3776 7367 70 52 988791106580
      750713718574313618 2057027427960855 9148550915891361030
      70300 82926 163863 81461682667421060075948972 10358529305728733088519
      1023536153312182512638167571 676730880604543338731164962 2952598524819161628767610819053112
      0 0 0 1 124515522497539473408 0 0 = true := by
  decide +kernel

#print axioms rate_8_linear

theorem rate_8_multiple :
    CoupledIncidence.checkWithPadding 8 312850697 3200 3776 7367 70 52 988791106580
      750713718574313618 2057027427960855 9148550915891361030
      70300 82926 163863 78464389653011486058419116 9981705461596030257967
      987359137170288695337340585 649041412836288682939438876 2760085103756599804883963376331733
      0 0 0 1 124515522497539473408 0 0 = true := by
  decide +kernel

#print axioms rate_8_multiple

theorem rate_16 :
    CoupledIncidence.checkWithPadding 16 206881940 2850 3734 8642 61 67 581194578864
      538282750482586720 2405946545370524 12224113927751286418
      8000 10600 24662 249361325035548543026 408440315647157159
      5931221846535389839852 3393564111130379038769 10204163581861385668828673739
      9 10 1253647 144 71481133285624512512 150 2 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.ProductCaps
