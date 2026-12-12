/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CoupledIncidence

/-!
# A degree bound from simultaneous derivative contacts

The two derivative estimates for a single word constrain the degree of
one polynomial shared by the entire list. See shared-contact.md for the
derivative estimates, exceptional sets and the application to interpolation.
-/

namespace ProximityGap.SharedContact

/-- The bound on the product degree forced by one high-contact word. -/
def forced (A D u : Nat) : Nat :=
  D - 4 + 4 * (A - u) + 5 * (D - 4 - u)

/-- The two sum bounds and the zeros of the first derivative at the high
sites imply a dichotomy for the entire family, including an empty family. -/
theorem degree_alternative {ι : Type} {A D Δ u : Nat} {s b h : ι → Nat}
    (hD : 4 ≤ D) (hA : D ≤ A)
    (first : ∀ i, s i + D ≤ Δ + 4 + b i)
    (second : ∀ i, s i + 2 * D ≤ Δ + 8 + A + h i)
    (zeros : ∀ i, 4 * b i + 5 * h i + D ≤ Δ + 4) :
    (∀ i, s i + u ≤ Δ + (A - D + 4)) ∨ forced A D u ≤ Δ := by
  by_cases hi : forced A D u ≤ Δ
  · exact Or.inr hi
  left
  intro i
  have := first i
  have hs := second i
  have hz := zeros i
  unfold forced at hi
  omega

#print axioms degree_alternative

/-- For a fixed contact allowance, raising a lower bound on the degree
can only decrease the loss between the two widths. -/
theorem width_mono {L gap x y : Nat} (h : x ≤ y) :
    L + gap - y - (L - y) ≤ L + gap - x - (L - x) := by
  omega

#print axioms width_mono

theorem rate_2 :
    CoupledIncidence.check 2 724305591 2330 1601 3110 39 50 1680509508888
      17679039245730782 28257419174263 53093094054204330
      7600 5320 10187 22054134568995978591 10937125558069333
      67521196872029083812 45860170798037498884 274408658355722698344639117
      10 7 2752 9 48422703193487572992 = true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    CoupledIncidence.check 4 475899917 2330 2202 4097 44 49 1099882109254
      52580618458619829 131109637300380 326883552869546902
      8000 7520 14182 81437201300125835516 59844917241731179
      515850662233091972687 354111134668049002776 1926393227440263162236883993
      14 8 35790053257985 38654705664 117597993469898391552 = true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    CoupledIncidence.check 8 313154632 2850 3249 6569 60 55 881779886640
      333600801561258723 1015893362400558 4005381500608073986
      8000 9040 18665 142154856184571671587 156777016802978079
      1755420325014201274326 1107481285665003403622 4517452304234480695692157036
      14 10 80605 36 126821365506753167360 = true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    CoupledIncidence.check 16 207135816 2850 3734 8642 62 67 581682595535
      539376255454685121 2405946545370524 12224113927751286418
      8000 10600 24692 249984614315132270532 409047651641330579
      5946209380531604411902 3398662427540231432159 10365069601680204424512438664
      9 10 1253647 144 70328211781017665536 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.SharedContact
