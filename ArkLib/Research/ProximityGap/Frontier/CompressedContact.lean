/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CoupledIncidence

/-!
# Turning compressed Taylor fibers into lattice-point counts

Check the two endpoint descriptions and the three additional inequalities for
the discarded weight range, including ties. The construction of the integer
pivots, cone sums, global interpolation argument and maxima over residual
charts are external inputs to the numerical checks. See compressed-contact.md.
-/

namespace ProximityGap.CompressedContact

/-- Least uncompressed first coordinate for a fixed triple. -/
def lower (M c j a r : Int) : Int :=
  max (j + a + r) (max ((M + 3*j + 2*a + r + 3) / 4) ((M - c + 2*j + a + r + 2) / 3))

/-- Largest first coordinate, including the total degree cap. -/
def upper (t W M c j a r : Int) : Int :=
  let U := W - 2*r - a - max 0 (a + r + M - W)
  min t (min (U - j - a - r)
    (min (2*U - M - r + c - a - 2*j) ((3*U - M - r - 2*a - 3*j) / 2)))

def cuts (x U M c j a r : Int) : Prop :=
  x ≤ U - j - a - r ∧ x ≤ 2*U - M - r + c - a - 2*j ∧
  2*x ≤ 3*U - M - r - 2*a - 3*j

theorem lower_iff (x M c j a r : Int) :
    lower M c j a r ≤ x ↔
      j + a + r ≤ x ∧ M + 3*j + 2*a + r ≤ 4*x ∧ M - c + 2*j + a + r ≤ 3*x := by
  unfold lower
  omega

theorem upper_iff (x t W M c j a r : Int) :
    x ≤ upper t W M c j a r ↔ x ≤ t ∧
      cuts x (W - 2*r - a) M c j a r ∧ cuts x (2*W - 3*r - 2*a - M) M c j a r := by
  dsimp only [upper, cuts]
  omega

/-- Weight equal to the cutoff belongs to the discarded part. -/
theorem discarded_iff (x y M c j a r : Int) :
    y ≤ x - lower M c j a r + 2*j + 3*a + 4*r ↔
      (let z := j + 2*a + 3*r
       let h := x + z - y
       0 ≤ h ∧ M - z ≤ 4*h ∧ M - c - z + r ≤ 3*h) := by
  unfold lower
  omega

#print axioms lower_iff
#print axioms upper_iff
#print axioms discarded_iff

theorem rate_2 :
    CoupledIncidence.check 2 724180944 2330 1601 3110 39 50 1680180648886
      17670384711911718 28257419174263 53093094054204330
      7600 5320 10187 22045428759275063083 10937125558069333
      67521196872029083812 45860170798037498884 274214784102783037840181700
      10 7 2752 9 48422703193487572992 = true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    CoupledIncidence.check 4 475751974 2330 2202 4095 44 49 1099415825292
      52523700348417057 131027183822244 326545782196362778
      8000 7520 14178 81373380575186469718 59823213893911359
      515542897909333015177 353981094859822965708 1924102538293050863781311852
      14 8 17889463602335 19327352832 117597993469898391552 = true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    CoupledIncidence.check 8 312993089 2850 3249 6565 60 55 881221965940
      333073122696027782 1015114296894814 4000264987899100266
      8000 9040 18655 141972876565131212583 156671309937494459
      1753447782050844183316 1106725470022180253052 4510306843879023478255564105
      14 10 80605 36 126821365506753167360 = true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    CoupledIncidence.check 16 206922169 2850 3734 8642 62 67 581194578864
      538282750482586720 2405946545370524 12224113927751286418
      8000 10600 24667 249361325035548543026 408541538312852729
      5933718503584771073902 3394413830532021104334 10335624328576649628962685418
      9 10 1253647 144 70328211781017665536 = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.CompressedContact
