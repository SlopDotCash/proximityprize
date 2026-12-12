/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Std

/-!
# Counting local relations in a Taylor block

The exponent vector is (a,y,z,d). The first three slots have a choice
of exact or short lifts. After reserving the costs of the relation and
the power of T, this lemma verifies that the upper-corner test covers
every vector in the claimed box. The arithmetic checks at the end use
the externally counted gains and dimensions in contact-relations.md.
-/

namespace ProximityGap.ContactBox

/-- The numbers of short lifts in slots zero through two are u, q and p.
The constraints are exponent availability, T, derivative weight, degree,
last exponent and the additional tilted support bound. -/
def Fits (M W v c B a y z d u q p : Nat) : Prop :=
  u ≤ a ∧ q ≤ y ∧ p ≤ z ∧
  (a - u) + 2 * (y - q) + 3 * (z - p) + 4 * d ≤ M ∧
  y + 2 * z + 3 * d + u + q + p ≤ W ∧
  a + y + z + d ≤ v ∧ d + p ≤ c ∧
  2 * y + 5 * z + 8 * d + 2 * u + 3 * (q + p) ≤ B

/-- The three kinds of short lifts are allocated in decreasing slot order. -/
theorem corner (M W v c B a y z d : Nat)
    (hw : y + 2 * z + 3 * d ≤ W)
    (hb : 2 * y + 5 * z + 8 * d ≤ B)
    (hc : d ≤ c) (hv : a + y + z + d ≤ v) :
    let U := W - (y + 2 * z + 3 * d)
    let R := B - (2 * y + 5 * z + 8 * d)
    let p := min z (min (c - d) (min U (R / 3)))
    let q := min y (min (U - p) (R / 3 - p))
    let u := min (U - p - q) ((R - 3 * (p + q)) / 2)
    let H := 4 * d + 3 * (z - p) + 2 * (y - q)
    H ≤ M → a ≤ u + (M - H) → Fits M W v c B a y z d (min a u) q p := by
  intro U R p q u H hm ha
  have hp : p ≤ z ∧ p ≤ c - d ∧ p ≤ U ∧ p ≤ R / 3 := by
    unfold p
    omega
  have hq : q ≤ y ∧ q ≤ U - p ∧ q ≤ R / 3 - p := by
    unfold q
    omega
  have hu : u ≤ U - p - q ∧ u ≤ (R - 3 * (p + q)) / 2 := by
    unfold u
    omega
  have ht : a - min a u ≤ M - H := by omega
  refine ⟨Nat.min_le_left _ _, hq.1, hp.1, ?_, ?_, hv, ?_, ?_⟩
  · unfold H at hm ht
    omega
  · unfold U at hp hq hu
    omega
  · omega
  · unfold R at hp hq hu
    omega

/-- Moving to a smaller exponent never requires more exact lifts. -/
private theorem residual {x y t : Nat} (h : x ≤ y) :
    x - min x t ≤ y - t := by omega

theorem subbox {M W v c B a y z d u q p a' y' z' d' : Nat}
    (h : Fits M W v c B a y z d u q p)
    (ha : a' ≤ a) (hy : y' ≤ y) (hz : z' ≤ z) (hd : d' ≤ d) :
    Fits M W v c B a' y' z' d' (min a' u) (min y' q) (min z' p) := by
  have h₀ := residual (t := u) ha
  have h₁ := residual (t := q) hy
  have h₂ := residual (t := p) hz
  unfold Fits at *
  omega

/-- For a relation of weight at most w on slots of weights 1,2,3,4,
these are the costs of lifting the relation exactly. -/
theorem relation {a y z d w : Nat} (h : a + 2 * y + 3 * z + 4 * d ≤ w) :
    a + y + z + d ≤ w ∧ y + 2 * z + 3 * d ≤ 3 * w / 4 ∧
    d ≤ w / 4 ∧ 2 * y + 5 * z + 8 * d ≤ 2 * w := by omega

#print axioms corner
#print axioms subbox
#print axioms relation

/-- At one extra error, test the exact threshold for the number of sites
needed to recover positive surplus. All inputs are natural numbers. -/
def threshold (m L A R S Z gain sites : Nat) : Bool :=
  let newL := m * (A - 1)
  let loss := (L - newL) * Z
  let rank := 2 ^ 30 * R
  decide (0 < gain ∧ gain < R ∧ newL ≤ L ∧ loss ≤ S ∧
    S + sites * gain ≤ rank + loss ∧ rank + loss < S + (sites + 1) * gain)

theorem limit_2_38 :
    threshold 136080 98716191202318 725427625
      75122175534731974880364 80661821781512774616543764719361
      2015063966911618164 505707932251505904993 511 = true := by
  decide +kernel

theorem limit_2_364 :
    threshold 136080 98716191202318 725427625
      75122175534731974880364 80661821781512774616543764719361
      2015063966911618164 53360175938150401152 4848 = true := by
  decide +kernel

theorem limit_4_37 :
    threshold 221032 105778453378757 478566241
      1886764475337013395874756 2025897929206795011067332309004278
      47996026721942040474 14655748166828631136809 717 = true := by
  decide +kernel

theorem limit_4_343 :
    threshold 221032 105778453378757 478566241
      1886764475337013395874756 2025897929206795011067332309004278
      47996026721942040474 1599666685601012080813 6573 = true := by
  decide +kernel

theorem limit_8_39 :
    threshold 204000 64467673425545 316018007
      2095566829204016278055239 2250097749503487074711291405798187
      86261144315895925445 16203625973838167552415 1072 = true := by
  decide +kernel

theorem limit_8_390 :
    threshold 204000 64467673425545 316018007
      2095566829204016278055239 2250097749503487074711291405798187
      86261144315895925445 1633002463665244968528 10646 = true := by
  decide +kernel

theorem limit_16_44 :
    threshold 180300 37822053507337 209772898
      1788795705108400107944353 1920704763166495928260333996601239
      122896362821455460764 13354446685767072123101 1640 = true := by
  decide +kernel

theorem limit_16_510 :
    threshold 180300 37822053507337 209772898
      1788795705108400107944353 1920704763166495928260333996601239
      122896362821455460764 1163078574146152628800 18833 = true := by
  decide +kernel

#print axioms limit_2_38
#print axioms limit_2_364
#print axioms limit_4_37
#print axioms limit_4_343
#print axioms limit_8_39
#print axioms limit_8_390
#print axioms limit_16_44
#print axioms limit_16_510

end ProximityGap.ContactBox
