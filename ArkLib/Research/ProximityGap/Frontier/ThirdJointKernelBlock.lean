/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointKernelRank

/-! # Twelve independent kernels on the joint high-jet block

The old common-parent bound was 158. The following integral coefficient
certificate proves 156 over every field, with no characteristic exclusions.
The factors come from the written third-order flag basis. All expanded
identities and coefficient selectors below are checked by the Lean kernel.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointKernelBlock
open MvPolynomial Finset Module ThirdTaylorParent ThirdJointKernelRank
noncomputable section
variable {F : Type*} [Field F]

/-- The third Taylor difference. -/
def linear3 : MvPolynomial (Fin 4) F := -X 0 + X 1 - X 2 + X 3
/-- The two quadrics with initial monomial `uv`. -/
def quadP : MvPolynomial (Fin 4) F := X 0 * X 1 + X 0 * X 2 - X 1 ^ 2
def quadQ : MvPolynomial (Fin 4) F := X 0 * X 3 - X 0 * X 1 - X 1 * X 2 + X 1 ^ 2
/-- The quadric with initial monomial `uw`. Its contact order is four. -/
def quadR : MvPolynomial (Fin 4) F := (X 1 - X 0) * (X 2 + X 3) - X 2 ^ 2

private theorem x_order (j : Fin 4) : taylor (X j : MvPolynomial (Fin 4) F) ∈
    restrictWeightedOrder outputWeight (![0,0,1,2] j) := by
  fin_cases j
  · change _ ∈ restrictWeightedOrder outputWeight 0
    rw [restrictWeightedOrder_zero]
    trivial
  all_goals simp only [taylor, bind₁_X_right, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
  all_goals exact X_mem_restrictWeightedOrder (R := F) outputWeight _ (by decide)

private theorem mul_order {a b : ℕ} {P Q : MvPolynomial (Fin 4) F}
    (hP : taylor P ∈ restrictWeightedOrder outputWeight a)
    (hQ : taylor Q ∈ restrictWeightedOrder outputWeight b) :
    taylor (P * Q) ∈ restrictWeightedOrder outputWeight (a + b) := by
  rw [map_mul]
  exact mul_mem_restrictWeightedOrder hP hQ

private theorem pow_order {a : ℕ} {P : MvPolynomial (Fin 4) F}
    (hP : taylor P ∈ restrictWeightedOrder outputWeight a) (k : ℕ) :
    taylor (P ^ k) ∈ restrictWeightedOrder outputWeight (k * a) := by
  rw [map_pow]
  exact pow_mem_restrictWeightedOrder hP k

private theorem linear3_order : taylor (linear3 : MvPolynomial (Fin 4) F) ∈
    restrictWeightedOrder outputWeight 3 := by
  have h : taylor (linear3 : MvPolynomial (Fin 4) F) = X 3 := by
    simp [linear3,taylor]; ring
  rw [h]
  exact X_mem_restrictWeightedOrder outputWeight _ (by decide)

private theorem quadP_order : taylor (quadP : MvPolynomial (Fin 4) F) ∈
    restrictWeightedOrder outputWeight 2 := by
  have h : taylor (quadP : MvPolynomial (Fin 4) F) =
      (X 0 + X 1) * (X 2 - X 3) - X 1 ^ 2 := by simp [quadP,taylor]; ring
  rw [h]
  apply Submodule.sub_mem
  · apply mul_mem_restrictWeightedOrder (a := 0) (b := 2)
    · rw [restrictWeightedOrder_zero]; trivial
    · exact Submodule.sub_mem _
        (X_mem_restrictWeightedOrder outputWeight (2 : Fin 4) (by decide))
        (X_mem_restrictWeightedOrder outputWeight (3 : Fin 4) (by decide))
  · simpa using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := F) outputWeight (1 : Fin 4)
        (by decide : 1 ≤ outputWeight 1)) 2

private theorem quadQ_order : taylor (quadQ : MvPolynomial (Fin 4) F) ∈
    restrictWeightedOrder outputWeight 3 := by
  have h : taylor (quadQ : MvPolynomial (Fin 4) F) =
      X 2 * (-X 1 + X 2) + X 3 * (X 0 - X 2) := by simp [quadQ,taylor]; ring
  rw [h]
  apply Submodule.add_mem
  · apply mul_mem_restrictWeightedOrder (a := 2) (b := 1)
    · exact X_mem_restrictWeightedOrder outputWeight (2 : Fin 4) (by decide)
    · exact Submodule.add_mem _
        (Submodule.neg_mem _ (X_mem_restrictWeightedOrder outputWeight (1 : Fin 4) (by decide)))
        (X_mem_restrictWeightedOrder outputWeight (2 : Fin 4) (by decide))
  · apply mul_mem_restrictWeightedOrder (a := 3) (b := 0)
    · exact X_mem_restrictWeightedOrder outputWeight (3 : Fin 4) (by decide)
    · rw [restrictWeightedOrder_zero]; trivial

private theorem quadR_order : taylor (quadR : MvPolynomial (Fin 4) F) ∈
    restrictWeightedOrder outputWeight 4 := by
  have h : taylor (quadR : MvPolynomial (Fin 4) F) =
      X 3 * (X 1 + X 2) - X 2 ^ 2 := by simp [quadR,taylor]; ring
  rw [h]
  apply Submodule.sub_mem
  · apply mul_mem_restrictWeightedOrder (a := 3) (b := 1)
    · exact X_mem_restrictWeightedOrder outputWeight (3 : Fin 4) (by decide)
    · exact Submodule.add_mem _
        (X_mem_restrictWeightedOrder outputWeight (1 : Fin 4) (by decide))
        (X_mem_restrictWeightedOrder outputWeight (2 : Fin 4) (by decide))
  · simpa using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := F) outputWeight (2 : Fin 4)
        (by decide : 2 ≤ outputWeight 2)) 2

/-- Unnormalized factored kernel family. -/
def raw : Fin 12 → MvPolynomial (Fin 4) F := ![
  X 1 ^ 2 * difference ^ 1 * linear3 ^ 1 * cubic ^ 4,
  X 1 ^ 1 * X 2 ^ 1 * difference ^ 3 * quadQ ^ 1 * cubic ^ 3,
  X 2 ^ 2 * difference ^ 5 * cubic ^ 3,
  X 3 ^ 1 * difference ^ 4 * quadP ^ 1 * cubic ^ 3,
  X 3 ^ 1 * difference ^ 3 * cubic ^ 4,
  X 1 ^ 1 * X 3 ^ 1 * difference ^ 2 * cubic ^ 4,
  X 0 ^ 1 * X 2 ^ 1 * X 3 ^ 1 * difference ^ 5 * quadP ^ 1 * cubic ^ 2,
  X 0 ^ 1 * X 2 ^ 1 * X 3 ^ 1 * difference ^ 4 * cubic ^ 3,
  X 0 ^ 2 * X 3 ^ 2 * difference ^ 6 * cubic ^ 2,
  X 0 ^ 2 * X 3 ^ 2 * difference ^ 4 * quadP ^ 1 * cubic ^ 2,
  X 0 ^ 2 * X 3 ^ 2 * difference ^ 3 * cubic ^ 3,
  X 0 ^ 4 * X 3 ^ 2 * difference ^ 5 * quadR ^ 1 * cubic ^ 1]

private theorem raw_order (i : Fin 12) : taylor (raw (F := F) i) ∈
    restrictWeightedOrder outputWeight 16 := by
  fin_cases i
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (pow_order (x_order (F := F) 1) 2)
        (difference_order (K := F) 1)) (pow_order (linear3_order (F := F)) 1)) (cubic_order (K
        := F) 4))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (mul_order (pow_order (x_order (F := F)
        1) 1) (pow_order (x_order (F := F) 2) 1)) (difference_order (K := F) 3)) (pow_order
        (quadQ_order (F := F)) 1)) (cubic_order (K := F) 3))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (pow_order (x_order (F := F) 2) 2) (difference_order
        (K := F) 5)) (cubic_order (K := F) 3))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 17)
    simpa [raw] using (mul_order (mul_order (mul_order (pow_order (x_order (F := F) 3) 1)
        (difference_order (K := F) 4)) (pow_order (quadP_order (F := F)) 1)) (cubic_order (K :=
        F) 3))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 17)
    simpa [raw] using (mul_order (mul_order (pow_order (x_order (F := F) 3) 1) (difference_order
        (K := F) 3)) (cubic_order (K := F) 4))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (pow_order (x_order (F := F) 1) 1)
        (pow_order (x_order (F := F) 3) 1)) (difference_order (K := F) 2)) (cubic_order (K := F)
        4))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (mul_order (mul_order (pow_order (x_order
        (F := F) 0) 1) (pow_order (x_order (F := F) 2) 1)) (pow_order (x_order (F := F) 3) 1))
        (difference_order (K := F) 5)) (pow_order (quadP_order (F := F)) 1)) (cubic_order (K :=
        F) 2))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (mul_order (pow_order (x_order (F := F)
        0) 1) (pow_order (x_order (F := F) 2) 1)) (pow_order (x_order (F := F) 3) 1))
        (difference_order (K := F) 4)) (cubic_order (K := F) 3))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (pow_order (x_order (F := F) 0) 2)
        (pow_order (x_order (F := F) 3) 2)) (difference_order (K := F) 6)) (cubic_order (K := F)
        2))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (mul_order (pow_order (x_order (F := F)
        0) 2) (pow_order (x_order (F := F) 3) 2)) (difference_order (K := F) 4)) (pow_order
        (quadP_order (F := F)) 1)) (cubic_order (K := F) 2))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (pow_order (x_order (F := F) 0) 2)
        (pow_order (x_order (F := F) 3) 2)) (difference_order (K := F) 3)) (cubic_order (K := F)
        3))
  · apply restrictWeightedOrder_anti outputWeight (by decide : 16 ≤ 16)
    simpa [raw] using (mul_order (mul_order (mul_order (mul_order (pow_order (x_order (F := F)
        0) 4) (pow_order (x_order (F := F) 3) 2)) (difference_order (K := F) 5)) (pow_order
        (quadR_order (F := F)) 1)) (cubic_order (K := F) 1))

/-- Integral column operations make the selected coefficient matrix the identity. -/
def inverse : Fin 12 → Fin 12 → ℤ := ![
  ![-1,0,0,0,0,0,0,0,0,0,0,0],
  ![4,1,0,0,0,0,0,0,0,0,0,0],
  ![-6,-3,-1,0,0,0,0,0,0,0,0,0],
  ![0,0,0,-1,0,0,0,0,0,0,0,0],
  ![4,0,0,8,1,0,0,0,0,0,0,0],
  ![8,0,0,28,7,1,0,0,0,0,0,0],
  ![0,0,0,3,0,0,1,0,0,0,0,0],
  ![-16,-3,0,-28,-4,0,-8,-1,0,0,0,0],
  ![0,0,0,0,0,0,0,0,1,0,0,0],
  ![0,0,0,3,0,0,0,0,8,1,0,0],
  ![-10,0,0,-32,-4,0,0,0,-28,-7,-1,0],
  ![0,0,0,0,0,0,0,0,2,0,0,1]]

def normalized (j : Fin 12) : MvPolynomial (Fin 4) F :=
  ∑ i, (inverse i j : F) • raw i

private theorem normalized_order (j : Fin 12) :
    taylor (normalized (F := F) j) ∈ restrictWeightedOrder outputWeight 16 := by
  unfold normalized
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (raw_order i)

set_option maxHeartbeats 2000000 in
-- The declaration expands the twelve sparse polynomials at integral coefficients.
/-- Expanded integral certificate, independently replayed by the probe. -/
def data : Fin 12 → Data := ![
  [
    ((0,14,2,0), 10), ((0,15,0,1), 5), ((0,15,1,0), -5), ((0,16,0,0), 1),
    ((1,12,3,0), -60), ((1,13,1,1), -60), ((1,13,2,0), -40), ((1,14,0,1), -25),
    ((1,14,1,0), 25), ((1,15,0,0), -6), ((2,10,4,0), 120), ((2,11,2,1), 270),
    ((2,11,3,0), 330), ((2,12,0,2), 30), ((2,12,1,1), 300), ((2,12,2,0), 60),
    ((2,13,0,1), 50), ((2,13,1,0), -50), ((2,14,0,0), 15), ((3,8,5,0), -80),
    ((3,9,3,1), -520), ((3,9,4,0), -680), ((3,10,1,2), -240), ((3,10,2,1), -1350),
    ((3,10,3,0), -830), ((3,11,0,2), -140), ((3,11,1,1), -620), ((3,11,2,0), -40),
    ((3,12,0,1), -50), ((3,12,1,0), 50), ((3,13,0,0), -20), ((4,7,4,1), 360),
    ((4,7,5,0), 440), ((4,8,2,2), 630), ((4,8,3,1), 2540), ((4,8,4,0), 1750),
    ((4,9,0,3), 60), ((4,9,1,2), 1080), ((4,9,2,1), 2880), ((4,9,3,0), 1260),
    ((4,10,0,2), 260), ((4,10,1,1), 680), ((4,10,2,0), 10), ((4,11,0,1), 25),
    ((4,11,1,0), -25), ((4,12,0,0), 15), ((5,6,3,2), -540), ((5,6,4,1), -1680),
    ((5,6,5,0), -1092), ((5,7,1,3), -300), ((5,7,2,2), -2700), ((5,7,3,1), -5380),
    ((5,7,4,0), -2660), ((5,8,0,3), -240), ((5,8,1,2), -1980), ((5,8,2,1), -3420),
    ((5,8,3,0), -1260), ((5,9,0,2), -240), ((5,9,1,1), -420), ((5,10,0,1), -5),
    ((5,10,1,0), 5), ((5,11,0,0), -6), ((6,5,2,3), 370), ((6,5,3,2), 2170),
    ((6,5,4,1), 3430), ((6,5,5,0), 1582), ((6,6,0,4), 50), ((6,6,1,3), 1120),
    ((6,6,2,2), 4800), ((6,6,3,1), 6440), ((6,6,4,0), 2590), ((6,7,0,3), 370),
    ((6,7,1,2), 1890), ((6,7,2,1), 2460), ((6,7,3,0), 840), ((6,8,0,2), 110),
    ((6,8,1,1), 140), ((6,10,0,0), 1), ((7,4,1,4), -120), ((7,4,2,3), -1270),
    ((7,4,3,2), -3670), ((7,4,4,1), -3970), ((7,4,5,0), -1450), ((7,5,0,4), -160),
    ((7,5,1,3), -1640), ((7,5,2,2), -4560), ((7,5,3,1), -4720), ((7,5,4,0), -1640),
    ((7,6,0,3), -270), ((7,6,1,2), -990), ((7,6,2,1), -1080), ((7,6,3,0), -360),
    ((7,7,0,2), -20), ((7,7,1,1), -20), ((8,3,0,5), 15), ((8,3,1,4), 345),
    ((8,3,2,3), 1740), ((8,3,3,2), 3360), ((8,3,4,1), 2805), ((8,3,5,0), 855),
    ((8,4,0,4), 185), ((8,4,1,3), 1180), ((8,4,2,2), 2460), ((8,4,3,1), 2120),
    ((8,4,4,0), 655), ((8,5,0,3), 90), ((8,5,1,2), 270), ((8,5,2,1), 270),
    ((8,5,3,0), 90), ((9,2,0,5), -35), ((9,2,1,4), -365), ((9,2,2,3), -1200),
    ((9,2,3,2), -1760), ((9,2,4,1), -1205), ((9,2,5,0), -315), ((9,3,0,4), -90),
    ((9,3,1,3), -420), ((9,3,2,2), -720), ((9,3,3,1), -540), ((9,3,4,0), -150),
    ((9,4,0,3), -10), ((9,4,1,2), -30), ((9,4,2,1), -30), ((9,4,3,0), -10),
    ((10,1,0,5), 26), ((10,1,1,4), 170), ((10,1,2,3), 420), ((10,1,3,2), 500),
    ((10,1,4,1), 290), ((10,1,5,0), 66), ((10,2,0,4), 15), ((10,2,1,3), 60),
    ((10,2,2,2), 90), ((10,2,3,1), 60), ((10,2,4,0), 15), ((11,0,0,5), -6),
    ((11,0,1,4), -30), ((11,0,2,3), -60), ((11,0,3,2), -60), ((11,0,4,1), -30),
    ((11,0,5,0), -6)
  ],
  [
    ((0,14,2,0), 4), ((0,15,1,0), -1), ((1,12,3,0), -24), ((1,13,1,1), -4),
    ((1,13,2,0), -24), ((1,14,1,0), 7), ((2,10,4,0), 48), ((2,11,2,1), 36),
    ((2,11,3,0), 156), ((2,12,1,1), 24), ((2,12,2,0), 60), ((2,13,1,0), -21),
    ((3,8,5,0), -32), ((3,9,3,1), -96), ((3,9,4,0), -304), ((3,10,1,2), -12),
    ((3,10,2,1), -216), ((3,10,3,0), -444), ((3,11,1,1), -60), ((3,11,2,0), -80),
    ((3,12,1,0), 35), ((4,7,4,1), 80), ((4,7,5,0), 192), ((4,8,2,2), 60),
    ((4,8,3,1), 552), ((4,8,4,0), 844), ((4,9,1,2), 66), ((4,9,2,1), 552),
    ((4,9,3,0), 726), ((4,10,1,1), 80), ((4,10,2,0), 60), ((4,11,1,0), -35),
    ((5,6,3,2), -72), ((5,6,4,1), -432), ((5,6,5,0), -504), ((5,7,1,3), -12),
    ((5,7,2,2), -312), ((5,7,3,1), -1356), ((5,7,4,0), -1344), ((5,8,1,2), -150),
    ((5,8,2,1), -780), ((5,8,3,0), -750), ((5,9,1,1), -60), ((5,9,2,0), -24),
    ((5,10,1,0), 21), ((6,5,2,3), 28), ((6,5,3,2), 348), ((6,5,4,1), 996),
    ((6,5,5,0), 756), ((6,6,1,3), 56), ((6,6,2,2), 672), ((6,6,3,1), 1848),
    ((6,6,4,0), 1344), ((6,7,1,2), 180), ((6,7,2,1), 660), ((6,7,3,0), 504),
    ((6,8,1,1), 24), ((6,8,2,0), 4), ((6,9,1,0), -7), ((7,4,1,4), -4),
    ((7,4,2,3), -120), ((7,4,3,2), -696), ((7,4,4,1), -1272), ((7,4,5,0), -708),
    ((7,5,1,3), -104), ((7,5,2,2), -768), ((7,5,3,1), -1512), ((7,5,4,0), -864),
    ((7,6,1,2), -120), ((7,6,2,1), -336), ((7,6,3,0), -216), ((7,7,1,1), -4),
    ((7,8,1,0), 1), ((8,3,1,4), 15), ((8,3,2,3), 204), ((8,3,3,2), 738),
    ((8,3,4,1), 972), ((8,3,5,0), 423), ((8,4,1,3), 96), ((8,4,2,2), 492),
    ((8,4,3,1), 744), ((8,4,4,0), 348), ((8,5,1,2), 42), ((8,5,2,1), 96),
    ((8,5,3,0), 54), ((9,2,1,4), -21), ((9,2,2,3), -172), ((9,2,3,2), -438),
    ((9,2,4,1), -444), ((9,2,5,0), -157), ((9,3,1,3), -44), ((9,3,2,2), -168),
    ((9,3,3,1), -204), ((9,3,4,0), -80), ((9,4,1,2), -6), ((9,4,2,1), -12),
    ((9,4,3,0), -6), ((10,1,1,4), 13), ((10,1,2,3), 72), ((10,1,3,2), 138),
    ((10,1,4,1), 112), ((10,1,5,0), 33), ((10,2,1,3), 8), ((10,2,2,2), 24),
    ((10,2,3,1), 24), ((10,2,4,0), 8), ((11,0,1,4), -3), ((11,0,2,3), -12),
    ((11,0,3,2), -18), ((11,0,4,1), -12), ((11,0,5,0), -3)
  ],
  [
    ((0,14,2,0), 1), ((1,12,3,0), -6), ((1,13,2,0), -8), ((2,10,4,0), 12),
    ((2,11,2,1), 3), ((2,11,3,0), 45), ((2,12,2,0), 28), ((3,8,5,0), -8),
    ((3,9,3,1), -12), ((3,9,4,0), -84), ((3,10,2,1), -21), ((3,10,3,0), -147),
    ((3,11,2,0), -56), ((4,7,4,1), 12), ((4,7,5,0), 52), ((4,8,2,2), 3),
    ((4,8,3,1), 78), ((4,8,4,0), 255), ((4,9,2,1), 63), ((4,9,3,0), 273),
    ((4,10,2,0), 70), ((5,6,3,2), -6), ((5,6,4,1), -72), ((5,6,5,0), -146),
    ((5,7,2,2), -18), ((5,7,3,1), -216), ((5,7,4,0), -438), ((5,8,2,1), -105),
    ((5,8,3,0), -315), ((5,9,2,0), -56), ((6,5,2,3), 1), ((6,5,3,2), 33),
    ((6,5,4,1), 183), ((6,5,5,0), 231), ((6,6,2,2), 45), ((6,6,3,1), 330),
    ((6,6,4,0), 465), ((6,7,2,1), 105), ((6,7,3,0), 231), ((6,8,2,0), 28),
    ((7,4,2,3), -5), ((7,4,3,2), -75), ((7,4,4,1), -255), ((7,4,5,0), -225),
    ((7,5,2,2), -60), ((7,5,3,1), -300), ((7,5,4,0), -312), ((7,6,2,1), -63),
    ((7,6,3,0), -105), ((7,7,2,0), -8), ((8,3,2,3), 10), ((8,3,3,2), 90),
    ((8,3,4,1), 210), ((8,3,5,0), 138), ((8,4,2,2), 45), ((8,4,3,1), 162),
    ((8,4,4,0), 129), ((8,5,2,1), 21), ((8,5,3,0), 27), ((8,6,2,0), 1),
    ((9,2,2,3), -10), ((9,2,3,2), -60), ((9,2,4,1), -102), ((9,2,5,0), -52),
    ((9,3,2,2), -18), ((9,3,3,1), -48), ((9,3,4,0), -30), ((9,4,2,1), -3),
    ((9,4,3,0), -3), ((10,1,2,3), 5), ((10,1,3,2), 21), ((10,1,4,1), 27),
    ((10,1,5,0), 11), ((10,2,2,2), 3), ((10,2,3,1), 6), ((10,2,4,0), 3),
    ((11,0,2,3), -1), ((11,0,3,2), -3), ((11,0,4,1), -3), ((11,0,5,0), -1)
  ],
  [
    ((0,15,0,1), 21), ((1,13,1,1), -192), ((1,14,0,1), -120), ((2,11,2,1), 651),
    ((2,12,0,2), 112), ((2,12,1,1), 1040), ((2,13,0,1), 280), ((3,9,3,1), -972),
    ((3,10,1,2), -750), ((3,10,2,1), -3312), ((3,11,0,2), -560), ((3,11,1,1), -2320),
    ((3,12,0,1), -336), ((4,7,4,1), 540), ((4,8,2,2), 1662), ((4,8,3,1), 4602),
    ((4,9,0,3), 213), ((4,9,1,2), 3486), ((4,9,2,1), 6990), ((4,10,0,2), 1120),
    ((4,10,1,1), 2720), ((4,11,0,1), 210), ((5,6,3,2), -1220), ((5,6,4,1), -2356),
    ((5,7,1,3), -936), ((5,7,2,2), -7110), ((5,7,3,1), -9110), ((5,8,0,3), -894),
    ((5,8,1,2), -6510), ((5,8,2,1), -7884), ((5,9,0,2), -1120), ((5,9,1,1), -1760),
    ((5,10,0,1), -56), ((6,5,2,3), 1023), ((6,5,3,2), 4750), ((6,5,4,1), 4343),
    ((6,6,0,4), 174), ((6,6,1,3), 3570), ((6,6,2,2), 12294), ((6,6,3,1), 9786),
    ((6,7,0,3), 1443), ((6,7,1,2), 6174), ((6,7,2,1), 5088), ((6,8,0,2), 560),
    ((6,8,1,1), 592), ((7,4,1,4), -378), ((7,4,2,3), -3498), ((7,4,3,2), -7550),
    ((7,4,4,1), -4414), ((7,5,0,4), -582), ((7,5,1,3), -5250), ((7,5,2,2), -10974),
    ((7,5,3,1), -6174), ((7,6,0,3), -1092), ((7,6,1,2), -3066), ((7,6,2,1), -1848),
    ((7,7,0,2), -112), ((7,7,1,1), -80), ((8,3,0,5), 52), ((8,3,1,4), 1112),
    ((8,3,2,3), 4650), ((8,3,3,2), 6316), ((8,3,4,1), 2690), ((8,4,0,4), 700),
    ((8,4,1,3), 3684), ((8,4,2,2), 5322), ((8,4,3,1), 2286), ((8,5,0,3), 363),
    ((8,5,1,2), 714), ((8,5,2,1), 330), ((8,7,0,1), 1), ((9,2,0,5), -128),
    ((9,2,1,4), -1180), ((9,2,2,3), -3024), ((9,2,3,2), -2960), ((9,2,4,1), -988),
    ((9,3,0,4), -348), ((9,3,1,3), -1212), ((9,3,2,2), -1314), ((9,3,3,1), -450),
    ((9,4,0,3), -30), ((9,4,1,2), -42), ((9,4,2,1), -12), ((10,1,0,5), 100),
    ((10,1,1,4), 536), ((10,1,2,3), 975), ((10,1,3,2), 742), ((10,1,4,1), 203),
    ((10,2,0,4), 54), ((10,2,1,3), 138), ((10,2,2,2), 114), ((10,2,3,1), 30),
    ((10,3,0,3), -3), ((10,3,1,2), -6), ((10,3,2,1), -3), ((11,0,0,5), -24),
    ((11,0,1,4), -90), ((11,0,2,3), -126), ((11,0,3,2), -78), ((11,0,4,1), -18),
    ((11,1,0,4), 2), ((11,1,1,3), 6), ((11,1,2,2), 6), ((11,1,3,1), 2)
  ],
  [
    ((0,15,0,1), 6), ((1,13,1,1), -52), ((1,14,0,1), -35), ((2,11,2,1), 168),
    ((2,12,0,2), 28), ((2,12,1,1), 284), ((2,13,0,1), 84), ((3,9,3,1), -240),
    ((3,10,1,2), -180), ((3,10,2,1), -852), ((3,11,0,2), -140), ((3,11,1,1), -640),
    ((3,12,0,1), -105), ((4,7,4,1), 128), ((4,8,2,2), 384), ((4,8,3,1), 1120),
    ((4,9,0,3), 48), ((4,9,1,2), 828), ((4,9,2,1), 1788), ((4,10,0,2), 280),
    ((4,10,1,1), 760), ((4,11,0,1), 70), ((5,6,3,2), -272), ((5,6,4,1), -544),
    ((5,7,1,3), -204), ((5,7,2,2), -1608), ((5,7,3,1), -2172), ((5,8,0,3), -198),
    ((5,8,1,2), -1524), ((5,8,2,1), -1998), ((5,9,0,2), -280), ((5,9,1,1), -500),
    ((5,10,0,1), -21), ((6,5,2,3), 216), ((6,5,3,2), 1024), ((6,5,4,1), 968),
    ((6,6,0,4), 36), ((6,6,1,3), 756), ((6,6,2,2), 2700), ((6,6,3,1), 2268),
    ((6,7,0,3), 312), ((6,7,1,2), 1416), ((6,7,2,1), 1272), ((6,8,0,2), 140),
    ((6,8,1,1), 172), ((7,4,1,4), -76), ((7,4,2,3), -708), ((7,4,3,2), -1556),
    ((7,4,4,1), -940), ((7,5,0,4), -116), ((7,5,1,3), -1068), ((7,5,2,2), -2316),
    ((7,5,3,1), -1380), ((7,6,0,3), -228), ((7,6,1,2), -684), ((7,6,2,1), -456),
    ((7,7,0,2), -28), ((7,7,1,1), -24), ((7,8,0,1), 1), ((8,3,0,5), 10),
    ((8,3,1,4), 212), ((8,3,2,3), 888), ((8,3,3,2), 1228), ((8,3,4,1), 542),
    ((8,4,0,4), 132), ((8,4,1,3), 708), ((8,4,2,2), 1068), ((8,4,3,1), 492),
    ((8,5,0,3), 72), ((8,5,1,2), 156), ((8,5,2,1), 84), ((9,2,0,5), -23),
    ((9,2,1,4), -208), ((9,2,2,3), -534), ((9,2,3,2), -536), ((9,2,4,1), -187),
    ((9,3,0,4), -60), ((9,3,1,3), -216), ((9,3,2,2), -252), ((9,3,3,1), -96),
    ((9,4,0,3), -6), ((9,4,1,2), -12), ((9,4,2,1), -6), ((10,1,0,5), 16),
    ((10,1,1,4), 84), ((10,1,2,3), 156), ((10,1,3,2), 124), ((10,1,4,1), 36),
    ((10,2,0,4), 8), ((10,2,1,3), 24), ((10,2,2,2), 24), ((10,2,3,1), 8),
    ((11,0,0,5), -3), ((11,0,1,4), -12), ((11,0,2,3), -18), ((11,0,3,2), -12),
    ((11,0,4,1), -3)
  ],
  [
    ((0,15,0,1), 1), ((1,13,1,1), -8), ((1,14,0,1), -6), ((2,11,2,1), 24),
    ((2,12,0,2), 4), ((2,12,1,1), 44), ((2,13,0,1), 15), ((3,9,3,1), -32),
    ((3,10,1,2), -24), ((3,10,2,1), -120), ((3,11,0,2), -20), ((3,11,1,1), -100),
    ((3,12,0,1), -20), ((4,7,4,1), 16), ((4,8,2,2), 48), ((4,8,3,1), 144),
    ((4,9,0,3), 6), ((4,9,1,2), 108), ((4,9,2,1), 246), ((4,10,0,2), 40),
    ((4,10,1,1), 120), ((4,11,0,1), 15), ((5,6,3,2), -32), ((5,6,4,1), -64),
    ((5,7,1,3), -24), ((5,7,2,2), -192), ((5,7,3,1), -264), ((5,8,0,3), -24),
    ((5,8,1,2), -192), ((5,8,2,1), -264), ((5,9,0,2), -40), ((5,9,1,1), -80),
    ((5,10,0,1), -6), ((6,5,2,3), 24), ((6,5,3,2), 112), ((6,5,4,1), 104),
    ((6,6,0,4), 4), ((6,6,1,3), 84), ((6,6,2,2), 300), ((6,6,3,1), 252),
    ((6,7,0,3), 36), ((6,7,1,2), 168), ((6,7,2,1), 156), ((6,8,0,2), 20),
    ((6,8,1,1), 28), ((6,9,0,1), 1), ((7,4,1,4), -8), ((7,4,2,3), -72),
    ((7,4,3,2), -152), ((7,4,4,1), -88), ((7,5,0,4), -12), ((7,5,1,3), -108),
    ((7,5,2,2), -228), ((7,5,3,1), -132), ((7,6,0,3), -24), ((7,6,1,2), -72),
    ((7,6,2,1), -48), ((7,7,0,2), -4), ((7,7,1,1), -4), ((8,3,0,5), 1),
    ((8,3,1,4), 20), ((8,3,2,3), 78), ((8,3,3,2), 100), ((8,3,4,1), 41),
    ((8,4,0,4), 12), ((8,4,1,3), 60), ((8,4,2,2), 84), ((8,4,3,1), 36),
    ((8,5,0,3), 6), ((8,5,1,2), 12), ((8,5,2,1), 6), ((9,2,0,5), -2),
    ((9,2,1,4), -16), ((9,2,2,3), -36), ((9,2,3,2), -32), ((9,2,4,1), -10),
    ((9,3,0,4), -4), ((9,3,1,3), -12), ((9,3,2,2), -12), ((9,3,3,1), -4),
    ((10,1,0,5), 1), ((10,1,1,4), 4), ((10,1,2,3), 6), ((10,1,3,2), 4),
    ((10,1,4,1), 1)
  ],
  [
    ((1,13,1,1), -7), ((2,11,2,1), 43), ((2,12,1,1), 48), ((3,9,3,1), -88),
    ((3,10,1,2), -22), ((3,10,2,1), -275), ((3,11,1,1), -140), ((4,7,4,1), 60),
    ((4,8,2,2), 90), ((4,8,3,1), 522), ((4,9,1,2), 130), ((4,9,2,1), 745),
    ((4,10,1,1), 224), ((5,6,3,2), -92), ((5,6,4,1), -328), ((5,7,1,3), -23),
    ((5,7,2,2), -490), ((5,7,3,1), -1307), ((5,8,1,2), -318), ((5,8,2,1), -1103),
    ((5,9,1,1), -210), ((6,5,2,3), 47), ((6,5,3,2), 458), ((6,5,4,1), 755),
    ((6,6,1,3), 114), ((6,6,2,2), 1098), ((6,6,3,1), 1784), ((6,7,1,2), 410),
    ((6,7,2,1), 955), ((6,8,1,1), 112), ((7,4,1,4), -8), ((7,4,2,3), -211),
    ((7,4,3,2), -934), ((7,4,4,1), -947), ((7,5,1,3), -225), ((7,5,2,2), -1290),
    ((7,5,3,1), -1425), ((7,6,1,2), -290), ((7,6,2,1), -473), ((7,7,1,1), -28),
    ((8,3,1,4), 32), ((8,3,2,3), 374), ((8,3,3,2), 996), ((8,3,4,1), 698),
    ((8,4,1,3), 220), ((8,4,2,2), 830), ((8,4,3,1), 658), ((8,5,1,2), 102),
    ((8,5,2,1), 115), ((9,2,1,4), -48), ((9,2,2,3), -326), ((9,2,3,2), -584),
    ((9,2,4,1), -302), ((9,3,1,3), -105), ((9,3,2,2), -270), ((9,3,3,1), -157),
    ((9,4,1,2), -10), ((9,4,2,1), -5), ((9,5,1,1), 1), ((10,1,1,4), 32),
    ((10,1,2,3), 139), ((10,1,3,2), 178), ((10,1,4,1), 71), ((10,2,1,3), 18),
    ((10,2,2,2), 30), ((10,2,3,1), 12), ((10,3,1,2), -2), ((10,3,2,1), -2),
    ((11,0,1,4), -8), ((11,0,2,3), -23), ((11,0,3,2), -22), ((11,0,4,1), -7),
    ((11,1,1,3), 1), ((11,1,2,2), 2), ((11,1,3,1), 1)
  ],
  [
    ((1,13,1,1), -1), ((2,11,2,1), 6), ((2,12,1,1), 7), ((3,9,3,1), -12),
    ((3,10,1,2), -3), ((3,10,2,1), -39), ((3,11,1,1), -21), ((4,7,4,1), 8),
    ((4,8,2,2), 12), ((4,8,3,1), 72), ((4,9,1,2), 18), ((4,9,2,1), 108),
    ((4,10,1,1), 35), ((5,6,3,2), -12), ((5,6,4,1), -44), ((5,7,1,3), -3),
    ((5,7,2,2), -66), ((5,7,3,1), -183), ((5,8,1,2), -45), ((5,8,2,1), -165),
    ((5,9,1,1), -35), ((6,5,2,3), 6), ((6,5,3,2), 60), ((6,5,4,1), 102),
    ((6,6,1,3), 15), ((6,6,2,2), 150), ((6,6,3,1), 255), ((6,7,1,2), 60),
    ((6,7,2,1), 150), ((6,8,1,1), 21), ((7,4,1,4), -1), ((7,4,2,3), -27),
    ((7,4,3,2), -123), ((7,4,4,1), -129), ((7,5,1,3), -30), ((7,5,2,2), -180),
    ((7,5,3,1), -210), ((7,6,1,2), -45), ((7,6,2,1), -81), ((7,7,1,1), -7),
    ((8,3,1,4), 4), ((8,3,2,3), 48), ((8,3,3,2), 132), ((8,3,4,1), 96),
    ((8,4,1,3), 30), ((8,4,2,2), 120), ((8,4,3,1), 102), ((8,5,1,2), 18),
    ((8,5,2,1), 24), ((8,6,1,1), 1), ((9,2,1,4), -6), ((9,2,2,3), -42),
    ((9,2,3,2), -78), ((9,2,4,1), -42), ((9,3,1,3), -15), ((9,3,2,2), -42),
    ((9,3,3,1), -27), ((9,4,1,2), -3), ((9,4,2,1), -3), ((10,1,1,4), 4),
    ((10,1,2,3), 18), ((10,1,3,2), 24), ((10,1,4,1), 10), ((10,2,1,3), 3),
    ((10,2,2,2), 6), ((10,2,3,1), 3), ((11,0,1,4), -1), ((11,0,2,3), -3),
    ((11,0,3,2), -3), ((11,0,4,1), -1)
  ],
  [
    ((2,12,0,2), 21), ((3,10,1,2), -132), ((3,11,0,2), -120), ((4,8,2,2), 278),
    ((4,9,0,3), 68), ((4,9,1,2), 696), ((4,10,0,2), 280), ((5,6,3,2), -196),
    ((5,7,1,3), -288), ((5,7,2,2), -1348), ((5,8,0,3), -324), ((5,8,1,2), -1488),
    ((5,9,0,2), -336), ((6,5,2,3), 306), ((6,5,3,2), 870), ((6,6,0,4), 75),
    ((6,6,1,3), 1254), ((6,6,2,2), 2645), ((6,7,0,3), 600), ((6,7,1,2), 1620),
    ((6,8,0,2), 210), ((7,4,1,4), -160), ((7,4,2,3), -1210), ((7,4,3,2), -1570),
    ((7,5,0,4), -290), ((7,5,1,3), -2116), ((7,5,2,2), -2650), ((7,6,0,3), -520),
    ((7,6,1,2), -900), ((7,7,0,2), -56), ((8,3,0,5), 28), ((8,3,1,4), 556),
    ((8,3,2,3), 1864), ((8,3,3,2), 1472), ((8,4,0,4), 409), ((8,4,1,3), 1682),
    ((8,4,2,2), 1379), ((8,5,0,3), 180), ((8,5,1,2), 192), ((9,2,0,5), -84),
    ((9,2,1,4), -708), ((9,2,2,3), -1392), ((9,2,3,2), -756), ((9,3,0,4), -236),
    ((9,3,1,3), -568), ((9,3,2,2), -304), ((9,4,0,3), 12), ((9,4,1,2), 24),
    ((10,1,0,5), 84), ((10,1,1,4), 388), ((10,1,2,3), 502), ((10,1,3,2), 202),
    ((10,2,0,4), 29), ((10,2,1,3), 10), ((10,2,2,2), -13), ((10,3,0,3), -16),
    ((10,3,1,2), -12), ((10,4,0,2), 1), ((11,0,0,5), -28), ((11,0,1,4), -76),
    ((11,0,2,3), -70), ((11,0,3,2), -22), ((11,1,0,4), 14), ((11,1,1,3), 28),
    ((11,1,2,2), 14), ((12,0,0,4), -1), ((12,0,1,3), -2), ((12,0,2,2), -1)
  ],
  [
    ((2,12,0,2), 6), ((3,10,1,2), -37), ((3,11,0,2), -35), ((4,8,2,2), 76),
    ((4,9,0,3), 19), ((4,9,1,2), 199), ((4,10,0,2), 84), ((5,6,3,2), -52),
    ((5,7,1,3), -78), ((5,7,2,2), -374), ((5,8,0,3), -93), ((5,8,1,2), -438),
    ((5,9,0,2), -105), ((6,5,2,3), 80), ((6,5,3,2), 232), ((6,6,0,4), 20),
    ((6,6,1,3), 346), ((6,6,2,2), 750), ((6,7,0,3), 180), ((6,7,1,2), 500),
    ((6,8,0,2), 70), ((7,4,1,4), -41), ((7,4,2,3), -318), ((7,4,3,2), -421),
    ((7,5,0,4), -79), ((7,5,1,3), -602), ((7,5,2,2), -779), ((7,6,0,3), -170),
    ((7,6,1,2), -305), ((7,7,0,2), -21), ((8,3,0,5), 7), ((8,3,1,4), 143),
    ((8,3,2,3), 493), ((8,3,3,2), 397), ((8,4,0,4), 116), ((8,4,1,3), 508),
    ((8,4,2,2), 436), ((8,5,0,3), 75), ((8,5,1,2), 87), ((9,2,0,5), -21),
    ((9,2,1,4), -183), ((9,2,2,3), -371), ((9,2,3,2), -205), ((9,3,0,4), -74),
    ((9,3,1,3), -202), ((9,3,2,2), -120), ((9,4,0,3), -9), ((9,4,1,2), -4),
    ((9,5,0,2), 1), ((10,1,0,5), 21), ((10,1,1,4), 101), ((10,1,2,3), 135),
    ((10,1,3,2), 55), ((10,2,0,4), 16), ((10,2,1,3), 26), ((10,2,2,2), 10),
    ((10,3,0,3), -2), ((10,3,1,2), -2), ((11,0,0,5), -7), ((11,0,1,4), -20),
    ((11,0,2,3), -19), ((11,0,3,2), -6), ((11,1,0,4), 1), ((11,1,1,3), 2),
    ((11,1,2,2), 1)
  ],
  [
    ((2,12,0,2), 1), ((3,10,1,2), -6), ((3,11,0,2), -6), ((4,8,2,2), 12),
    ((4,9,0,3), 3), ((4,9,1,2), 33), ((4,10,0,2), 15), ((5,6,3,2), -8),
    ((5,7,1,3), -12), ((5,7,2,2), -60), ((5,8,0,3), -15), ((5,8,1,2), -75),
    ((5,9,0,2), -20), ((6,5,2,3), 12), ((6,5,3,2), 36), ((6,6,0,4), 3),
    ((6,6,1,3), 54), ((6,6,2,2), 123), ((6,7,0,3), 30), ((6,7,1,2), 90),
    ((6,8,0,2), 15), ((7,4,1,4), -6), ((7,4,2,3), -48), ((7,4,3,2), -66),
    ((7,5,0,4), -12), ((7,5,1,3), -96), ((7,5,2,2), -132), ((7,6,0,3), -30),
    ((7,6,1,2), -60), ((7,7,0,2), -6), ((8,3,0,5), 1), ((8,3,1,4), 21),
    ((8,3,2,3), 75), ((8,3,3,2), 63), ((8,4,0,4), 18), ((8,4,1,3), 84),
    ((8,4,2,2), 78), ((8,5,0,3), 15), ((8,5,1,2), 21), ((8,6,0,2), 1),
    ((9,2,0,5), -3), ((9,2,1,4), -27), ((9,2,2,3), -57), ((9,2,3,2), -33),
    ((9,3,0,4), -12), ((9,3,1,3), -36), ((9,3,2,2), -24), ((9,4,0,3), -3),
    ((9,4,1,2), -3), ((10,1,0,5), 3), ((10,1,1,4), 15), ((10,1,2,3), 21),
    ((10,1,3,2), 9), ((10,2,0,4), 3), ((10,2,1,3), 6), ((10,2,2,2), 3),
    ((11,0,0,5), -1), ((11,0,1,4), -3), ((11,0,2,3), -3), ((11,0,3,2), -1)
  ],
  [
    ((4,8,2,2), 1), ((4,9,0,3), -1), ((4,9,1,2), -1), ((5,6,3,2), -2),
    ((5,7,1,3), 2), ((5,7,2,2), -4), ((5,8,0,3), 7), ((5,8,1,2), 7),
    ((6,5,2,3), 1), ((6,5,3,2), 11), ((6,6,0,4), -1), ((6,6,1,3), -14),
    ((6,6,2,2), 2), ((6,7,0,3), -21), ((6,7,1,2), -21), ((7,4,2,3), -5),
    ((7,4,3,2), -25), ((7,5,0,4), 6), ((7,5,1,3), 42), ((7,5,2,2), 16),
    ((7,6,0,3), 35), ((7,6,1,2), 35), ((8,3,2,3), 10), ((8,3,3,2), 30),
    ((8,4,0,4), -15), ((8,4,1,3), -70), ((8,4,2,2), -40), ((8,5,0,3), -35),
    ((8,5,1,2), -35), ((9,2,2,3), -10), ((9,2,3,2), -20), ((9,3,0,4), 20),
    ((9,3,1,3), 70), ((9,3,2,2), 44), ((9,4,0,3), 21), ((9,4,1,2), 21),
    ((10,1,2,3), 5), ((10,1,3,2), 7), ((10,2,0,4), -15), ((10,2,1,3), -42),
    ((10,2,2,2), -26), ((10,3,0,3), -7), ((10,3,1,2), -7), ((11,0,2,3), -1),
    ((11,0,3,2), -1), ((11,1,0,4), 6), ((11,1,1,3), 14), ((11,1,2,2), 8),
    ((11,2,0,3), 1), ((11,2,1,2), 1), ((12,0,0,4), -1), ((12,0,1,3), -2),
    ((12,0,2,2), -1)
  ]
]

def pivot : Fin 12 → Key := ![(6,10,0,0), (7,8,1,0), (8,6,2,0), (8,7,0,1), (7,8,0,1), (6,9,0,1),
        (9,5,1,1), (8,6,1,1), (10,4,0,2), (9,5,0,2), (8,6,0,2), (11,2,1,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
-- Each of twelve polynomial identities is checked by expansion and ring normalization.
private theorem data_identity (j : Fin 12) :
    decode (F := F) (data j) = normalized j := by
  fin_cases j <;>
    simp [decode, data, normalized, inverse, raw, linear3, quadP, quadQ, quadR,
      cubic, difference, encode, exponent, monomial_eq, Finsupp.prod_fintype,
      Fin.prod_univ_succ, Fin.sum_univ_succ, smul_eq_C_mul] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- Check all support bounds and the 144 coefficient selectors in the kernel.
private theorem table_checks :
    (∀ i : Fin 12, ∀ a ∈ data i,
      a.1.1 + a.1.2.1 + a.1.2.2.1 + a.1.2.2.2 = 16 ∧
      10 ≤ a.1.2.1 + 2 * a.1.2.2.1 + 3 * a.1.2.2.2 ∧
      a.1.2.1 + 2 * a.1.2.2.1 + 3 * a.1.2.2.2 ≤ 18 ∧
      a.1.2.2.1 + a.1.2.2.2 ≤ 5) ∧
    (∀ i j : Fin 12, read (data j) (pivot i) = if i = j then 1 else 0) := by
  decide +kernel

/-- Twelve independent third-contact kernels save two further ranks relative
 to the single common-parent theorem. This theorem is uniform over all fields. -/
theorem rank_le_156 : ThirdTaylorParentBand.rank (F := F) 16 10 18 5 16 ≤ 156 := by
  have h := rank_of_integral_tables (F := F) (ThirdTaylorParentBand.band 16 10 18 5) 16
    data pivot (fun i => decode_support _ _ (by
      intro a ha
      apply (ThirdTaylorParentBand.mem_band _ _ _ _ _).mpr
      simpa [encode, exponent] using table_checks.1 i a ha))
    (fun j => by rw [data_identity]; exact normalized_order j) table_checks.2
  have hcard : (ThirdTaylorParentBand.band 16 10 18 5).card = 168 := by
    rw [ThirdTaylorParentBand.band_card]
    decide +kernel
  rw [hcard] at h
  change ThirdTaylorParentBand.rank (F := F) 16 10 18 5 16 + 12 ≤ 168 at h
  omega

/-- The twelve-dimensional kernel persists after every cubic/difference shift.
This is an infinite family of genuine truncated Taylor rank bounds, with a
joint high-jet cap; it does not assume a residual rank oracle. -/
theorem shifted_rank_defect (h k : ℕ) :
    ThirdTaylorParentBand.rank (F := F) (16 + (3 * k + h)) (10 + 2 * k)
      (18 + (3 * k + h)) (5 + k) (16 + (3 * k + h)) + 12 ≤
      (ThirdTaylorParentBand.triples (16 + (3 * k + h)) (10 + 2 * k)
        (18 + (3 * k + h)) (5 + k)).card := by
  classical
  let S := ThirdTaylorParentBand.band (16 + (3 * k + h)) (10 + 2 * k)
    (18 + (3 * k + h)) (5 + k)
  let U := ThirdTaylorParentBand.band 16 10 18 5
  have hmono (e : Exp) (he : e ∈ U) :
      ((mixed h k : MvPolynomial (Fin 4) F) * monomial e 1).support ⊆ S := by
    apply ThirdTaylorParentBand.mixed_containment
      (16 + (3 * k + h)) (10 + 2 * k) (18 + (3 * k + h)) (5 + k) h k
      (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using he
  have hmem : ∀ Q ∈ restrictSupport F (U : Set Exp),
      mixed h k * Q ∈ restrictSupport F (S : Set Exp) := by
    intro Q hQ
    rw [Q.as_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : mixed h k * monomial e (1 : F) ∈ restrictSupport F (S : Set Exp) :=
      hmono e (hQ he)
    have hh' := (restrictSupport F (S : Set Exp)).smul_mem (Q.coeff e) hh
    simpa only [← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one] using hh'
  let _ : Module.Finite F (restrictSupport F (S : Set Exp)) :=
    Module.Finite.of_basis (basisRestrictSupport F _)
  let _ : Module.Finite F (restrictSupport F (U : Set Exp)) :=
    Module.Finite.of_basis (basisRestrictSupport F _)
  have hr := polynomial_parent_rank (restrictSupport F (S : Set Exp))
    (restrictSupport F (U : Set Exp)) (mixed h k) (3 * k + h) (16 + (3 * k + h))
    (mixed_ne_zero h k) (mixed_order h k) hmem
  have hdim (V : Finset Exp) : finrank F (restrictSupport F (V : Set Exp)) = V.card := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hdim, hdim, Nat.add_sub_cancel] at hr
  have hu : U.card = 168 := by
    rw [ThirdTaylorParentBand.band_card]
    decide +kernel
  rw [hu] at hr
  change ThirdTaylorParentBand.rank (F := F) (16 + (3 * k + h)) (10 + 2 * k)
      (18 + (3 * k + h)) (5 + k) (16 + (3 * k + h)) + 168 ≤
    S.card + ThirdTaylorParentBand.rank (F := F) 16 10 18 5 16 at hr
  have hb := rank_le_156 (F := F)
  have hs : S.card = (ThirdTaylorParentBand.triples (16 + (3 * k + h)) (10 + 2 * k)
      (18 + (3 * k + h)) (5 + k)).card := ThirdTaylorParentBand.band_card ..
  omega

#print axioms data_identity
#print axioms table_checks
#print axioms rank_le_156
#print axioms shifted_rank_defect
end
end ProximityGap.ThirdJointKernelBlock
