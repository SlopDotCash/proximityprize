/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Kernel-verified BLS12-381 dimension-31 Bareiss / Gram-Schmidt certificate

Standalone Mathlib-only Lean `v4.36.0` kernel verification of the concrete `31 × 31` lattice
basis `basis31` and prime-power congruence parameters from `scripts/probes/bls_opposite_units.json`
(`docs/research/proximity-gap/bls-opposite-separation.md`, lines `83–103`), using **no**
`native_decide`, `bv_decide`, `sorry`, or custom axioms:

1. **Verified Bareiss recurrence soundness (`runBareiss_sound`):** connects the tail-recursive
   division-free Bareiss checker `runBareiss` directly to `listQuad (gramMat B) x` and the
   Euclidean squared norm `sumSq (vecMulB d x B)`.
2. **Concrete `basis31` certificate (`bls31_bareiss_det_eq_index_sq`):** proves in the Lean
   kernel (`decide`) that all `31` Bareiss pivots of `gramMat basis31` are strictly positive,
   all divisions are exact, every squared Gram-Schmidt ratio satisfies `4009 * D_{k-1} ≤ D_k`,
   and the final determinant equals `blsIndex ^ 2` (`421` bits).
3. **Headline separation theorems (`bls31_nonzero_norm_sq_ge_4009`, `bls31_box_four_eq_zero`):**
   every nonzero integer combination `v = x^T · basis31` (`x ∈ ℤ^{31} \ {0}`) has
   `sumSq v ≥ 4009 > 496 = 31 * 4 ^ 2`; hence `‖v‖_∞ ≤ 4` forces `x = 0` and `v = 0`.
4. **Congruence membership & modulus checks (`bls31_primes`, `bls31_pairwise_coprime`,
   `bls31_modulus_sq_gt_p`, `bls31_congruences_hold`, `bls31_index_eq`):** all `10` prime powers
   are pairwise coprime prime powers with `modulus ^ 2 > P_BLS`, every row of `basis31` satisfies
   all `10` dot-product congruences, and the product of row-image orders equals `blsIndex`.

Note: Standalone certificate verification. It does not kernel-check BLS12-381 primality, the
discrete-log exponentiations `pow(u, (P - 1) / m, P) = pow(g, a, P)` inside `check_logs`, the
dimension-63 `1,148,589`-node enumeration, the cotangent norm bound `< 2 ^ 225`, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.BlsOppositeDim31Cert

open Finset
open scoped BigOperators

/-- BLS12-381 scalar field modulus. -/
def blsPrime : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Certified lattice index for `basis31` (`211` bits). -/
def blsIndex : ℤ :=
  2066103864267099934576922052815691673739965068858630681252593664

/-- Concrete `31 × 31` basis rows from `scripts/probes/bls_opposite_units.json`. -/
def basis31 : List (List ℤ) := [
  [
    5, -55, 19, 4, 15, -16, -19, -41, -40, -24, 11, 25, 72, -25, 6, 14, -25, 11, 15, -25, -55,
    20, 55, 35, -23, 21, -29, 18, 16, 23, 4
  ],
  [
    -13, -14, -5, -13, -15, -6, 68, 16, -3, 22, -1, -34, -44, -56, -18, 33, 17, 4, -76, -36,
    -64, 13, -42, 48, -32, 36, 31, -23, 19, -15, 0
  ],
  [
    -18, -13, -50, -58, 13, -12, 27, 19, -41, -6, 23, 7, -4, -8, -12, 51, -19, 76, -4, 41, -65,
    14, -34, 22, -64, 27, -30, -77, 37, -3, 45
  ],
  [
    -1, -43, 50, 49, -12, 44, -26, 17, 4, -19, -19, 24, 54, 21, -13, 48, -24, -67, -67, -40, 14,
    -16, 12, 0, 9, 12, -12, 64, 19, 40, 45
  ],
  [
    -11, 5, -36, 21, -4, 54, 13, 9, 14, 58, -2, -4, -15, -26, -26, -21, 37, -32, 30, 70, 11,
    -18, 24, -14, -16, 7, -9, -61, 46, 59, 16
  ],
  [
    -10, 2, -44, -44, -44, -17, -12, -17, -46, -30, 61, 22, 33, -5, 9, -72, 19, 19, 43, 56, 13,
    20, 69, -29, 15, -18, -46, -46, 34, 86, 12
  ],
  [
    12, 6, 6, 73, -13, 0, 1, -44, 29, 18, -16, -18, 88, -21, 30, -24, -6, -49, -16, -23, 58,
    -19, 19, -31, 71, 16, -49, -6, 6, 56, 42
  ],
  [
    70, 29, 20, 59, 38, 50, -25, -35, 44, 52, -45, 10, 70, 13, 36, 38, 22, -41, -38, -2, 23, 7,
    -29, -27, 26, -26, 27, -1, 6, 18, -14
  ],
  [
    -1, 36, 37, -2, 19, -24, -25, -17, -15, -18, 48, 39, 23, -28, 6, -37, -33, 27, 47, -41, 52,
    -54, 88, 23, -23, -15, -85, -4, 34, 10, 17
  ],
  [
    90, 38, -34, 8, 3, 33, -7, -23, 19, 30, 21, 36, 15, -45, 14, -53, 53, -17, 53, -44, 54, -38,
    14, -34, -3, 5, 13, 15, 44, 12, -30
  ],
  [
    -14, -45, 31, 61, -30, -46, -33, -5, 4, 16, -24, 31, -38, 27, -23, 1, 29, -63, 51, 20, -18,
    46, 75, -10, 42, 25, -43, 58, -21, 60, -23
  ],
  [
    -9, 38, -78, -35, 14, -72, 35, 21, -8, -25, 31, -33, -66, 29, 39, -15, 33, -24, 35, -28, 26,
    5, -18, -55, -19, 48, 0, -46, -41, -8, 55
  ],
  [
    -52, 53, 37, 66, -45, -17, 27, 25, 46, 43, 16, -20, -36, -13, -18, -45, 61, 46, 19, 18, 21,
    3, 20, 53, 48, -20, -5, -27, 53, -8, 5
  ],
  [
    39, -6, -2, -36, 5, 42, -27, -26, -22, 9, 10, -56, -16, -41, -33, 32, -64, 21, -19, -32, -8,
    -4, -92, -7, -10, 32, 38, -35, -32, -50, 32
  ],
  [
    36, -7, -15, -104, 26, -19, 26, 53, 9, -28, 40, 46, -29, 2, 4, -53, 39, -32, 41, 49, 48,
    -48, 10, -44, -44, -53, 12, -40, -14, 21, -4
  ],
  [
    -13, 0, 4, 28, -56, 36, 46, 13, 22, 1, -5, 1, -68, -8, -14, -63, 10, -41, -65, 27, 17, -66,
    -5, -41, -26, 42, 1, 68, 25, -24, -6
  ],
  [
    64, -2, 3, 3, 5, -58, 26, 36, -19, -29, 38, 6, -18, -8, -30, 9, -28, 57, -28, 37, 37, 29,
    -63, -49, 2, -6, -20, 56, 9, -24, 9
  ],
  [
    -75, -27, 5, -25, -52, 12, -46, 29, -29, 35, 51, 73, 14, 17, -46, 46, 15, -15, 41, -3, -36,
    16, 81, -7, -8, 43, -27, -24, 80, 20, 51
  ],
  [
    10, -1, -21, -90, -30, 3, -20, 43, 3, 21, 7, -4, 14, 9, 23, 1, 3, 19, -17, -39, -23, 15, 4,
    -6, 29, -21, -12, 111, 24, -31, -97
  ],
  [
    -14, -62, 15, -47, -11, -19, -14, 58, -1, -45, 8, -42, -68, 24, 18, -12, 12, 111, 53, 20,
    -32, 38, 0, 20, 26, -22, -27, -30, 8, -17, 1
  ],
  [
    -50, -38, 1, -24, 16, 20, 26, -12, -37, -26, 13, 14, -17, 10, 24, -32, -21, 12, 15, 39, -93,
    -76, 75, 21, -4, 31, 19, -4, 19, 7, -22
  ],
  [
    -16, 5, 18, -39, 29, 7, 6, 36, -23, -102, 19, 55, 41, -37, -5, 28, -43, -31, -66, -43, -35,
    -37, -1, 68, -1, -36, -27, -27, -42, -4, 59
  ],
  [
    13, -48, -8, -31, -21, -7, 29, -16, 35, 35, 6, -32, 15, -6, -61, -17, 0, 7, 54, 13, -68,
    -26, 36, 7, 4, 72, 43, -68, 45, -20, 27
  ],
  [
    1, -28, 22, 16, -3, -3, -1, -16, -86, 27, 65, 61, -26, 2, -34, -48, 56, -54, 63, 11, -3,
    -40, 64, 8, -11, 19, 21, -4, 23, -8, 56
  ],
  [
    -47, 42, -12, 3, -56, -56, 24, 45, -13, 66, 35, -68, -44, -17, -4, -12, 75, -22, -48, 12,
    12, 30, 12, 59, 26, 14, -16, -44, 31, -20, -34
  ],
  [
    0, -55, -18, 6, 7, -2, -32, -10, -23, 50, -33, 72, 39, 27, 15, 4, -17, -26, -40, -30, 26,
    -6, 22, -21, 0, -6, -32, 25, 66, 29, -61
  ],
  [
    -94, -13, -15, -43, -14, 30, -25, 20, -39, -37, -74, 47, 20, -8, -65, 48, -50, 32, -24, -8,
    -82, 0, -14, 48, -61, 18, 3, 20, 39, -101, 51
  ],
  [
    -10, 8, -7, 75, -27, -25, 13, 10, 25, 88, -24, 4, -18, 5, -75, -31, -2, -8, 28, 37, 46, -20,
    62, 21, 85, -21, 17, -15, -56, 16, -58
  ],
  [
    -17, 27, 45, -43, -6, 24, -70, -12, -50, 23, -7, -8, -25, 62, -78, 37, 2, 7, 15, 19, -55,
    -40, 63, -19, -34, 32, -88, -4, 26, 24, 18
  ],
  [
    -5, 29, -6, -57, 66, 25, -19, -95, 11, -6, -72, 4, 42, 24, 43, -20, 11, -7, 30, 63, -19, 40,
    40, 21, -27, 16, -23, -39, -31, 1, -22
  ],
  [
    -40, -82, -87, -41, 12, -36, -41, -10, 15, -81, 25, 5, 28, -6, -13, -49, -2, 14, 62, 56, -7,
    16, 33, -15, 3, -37, -54, 55, 10, 25, 22
  ]
]

/-- Ten prime-power congruence rows `(q, e, row[1::2])` from `bls_opposite_units.json`. -/
def logs31 : List (ℕ × ℕ × List ℤ) := [
  (2, 32, [
    2796047700, 1933755076, 4112124172, 3651144632, 89867696, 2975473076, 3673041108, 615654552,
    2405543800, 3008332808, 200843508, 3351435160, 3503366648, 2307507800, 1775673180,
    2643145072, 145942504, 282490392, 3843047140, 3134294632, 1775576324, 270209752, 2552730432,
    2565906440, 147158236, 3827860900, 3425079360, 1609664296, 3525003480, 1356020892, 533841360
  ]),
  (3, 1, [
    0, 0, 1, 1, 2, 1, 2, 0, 1, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 2, 1, 1, 2, 2, 1, 1, 1, 0, 0, 1, 0
  ]),
  (11, 1, [
    8, 7, 0, 7, 1, 6, 8, 2, 6, 10, 9, 0, 2, 0, 7, 9, 9, 4, 3, 8, 10, 2, 7, 8, 5, 0, 2, 7, 1, 6,
    4
  ]),
  (19, 1, [
    7, 7, 11, 6, 5, 17, 10, 3, 4, 9, 15, 8, 14, 6, 12, 11, 0, 4, 8, 9, 3, 16, 0, 18, 4, 3, 17,
    6, 6, 10, 5
  ]),
  (10177, 1, [
    4870, 9823, 3307, 9353, 5659, 8402, 2145, 5757, 721, 8191, 7376, 9899, 2244, 2558, 5902,
    6974, 3428, 1756, 3448, 7332, 3388, 1418, 6855, 2381, 6950, 9639, 5407, 2325, 7155, 8055,
    1285
  ]),
  (125527, 1, [
    80156, 104874, 4643, 83919, 66382, 80713, 8102, 72897, 1269, 124161, 10886, 49605, 108179,
    90016, 100724, 76920, 25682, 95860, 104946, 59768, 57815, 23142, 8766, 17018, 11233, 38941,
    30897, 46062, 24412, 37340, 25945
  ]),
  (859267, 1, [
    372747, 547699, 788722, 179220, 336403, 219724, 689743, 66214, 499505, 217104, 661003,
    37260, 167231, 381437, 423695, 295552, 599558, 93952, 429569, 93749, 572875, 359541, 189057,
    401096, 268718, 522796, 481899, 137910, 719093, 399479, 293121
  ]),
  (906349, 2, [
    122585253085, 673745551559, 279341280831, 201429607572, 395230516102, 666494551445,
    197477978080, 242105197575, 615343694793, 99825862020, 782427914547, 793542404734,
    540224846035, 441117241731, 28274393025, 744504470379, 122071259382, 120304259248,
    21673889296, 69238661664, 146763278725, 97167834592, 721144689200, 738568600498,
    675177594901, 585123709289, 761800214780, 659004710540, 53656802833, 597973463772,
    802335984645
  ]),
  (52437899, 1, [
    3997011, 27146051, 21944785, 50246816, 37970883, 6658036, 28994290, 12096459, 34139576,
    48812148, 4535768, 12360260, 50160739, 8071686, 31167028, 14185722, 26597025, 37955820,
    26565515, 19577567, 48024035, 26665594, 31361133, 19469206, 6802825, 37913397, 38762894,
    8182152, 42853691, 37861314, 1462760
  ]),
  (254760293, 2, [
    51780233396574381, 58963795071733915, 10283925429564040, 33134582911279282,
    19754179008689889, 35021774650696032, 1262466342714119, 40922004921549935,
    59101543667523403, 52009996850936450, 34794037168394077, 32575770107173316,
    1939471748508510, 55312305980333505, 54168017934609461, 45878260952547004,
    12089748703419626, 34700531732634711, 53533973574596994, 9222210765072577,
    13557808886804288, 38087266318709319, 43789706631615435, 3872446301412824, 4582464069497942,
    38361699305282289, 35531011289043341, 27154743959455901, 14828085066347780,
    28755361332728789, 30812126175505509
  ])
]

/-- Integer dot product of two lists (truncated at shorter length). -/
def listDot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + listDot as bs

/-- Componentwise addition of equal-length integer lists. -/
def vecAdd : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

/-- Scalar multiplication of an integer list. -/
def vecScale (c : ℤ) (v : List ℤ) : List ℤ := v.map (c * ·)

/-- Integer linear combination `∑_i x_i * B_i` of length-`d` rows. -/
def vecMulB (d : ℕ) : List ℤ → List (List ℤ) → List ℤ
  | x :: xs, b :: bs => vecAdd (vecScale x b) (vecMulB d xs bs)
  | _, _ => List.replicate d 0

/-- Squared Euclidean norm `∑_j v_j ^ 2`. -/
def sumSq : List ℤ → ℤ
  | [] => 0
  | a :: as => a * a + sumSq as

/-- Gram matrix `B · B^T` computed directly from basis rows `B`. -/
def gramMat (B : List (List ℤ)) : List (List ℤ) :=
  B.map (fun a => B.map (fun b => listDot a b))

/-- Recursive quadratic form on a symmetric matrix represented as `List (List ℤ)`. -/
def listQuad : List (List ℤ) → List ℤ → ℚ
  | row :: rows, x0 :: xs =>
    (row.headD 0 : ℚ) * (x0 : ℚ) ^ 2 +
      2 * (x0 : ℚ) * (listDot row.tail xs : ℚ) +
      listQuad (rows.map List.tail) xs
  | _, _ => 0

/-- Shape and symmetry invariant for an `m × m` integer matrix stored as `List (List ℤ)`. -/
def IsSqSymm (m : ℕ) (A : List (List ℤ)) : Prop :=
  A.length = m ∧
  (∀ r ∈ A, r.length = m) ∧
  (∀ i j, i < m → j < m → (A.getD i []).getD j 0 = (A.getD j []).getD i 0)

/-- Tail-recursive inner Bareiss update for one trailing row. -/
def stepRowGo (prev piv aik : ℤ) (acc : List ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some acc.reverse
  | rkj :: rk', rij :: ri' =>
    let num := rij * piv - aik * rkj
    if num % prev == 0 then
      stepRowGo prev piv aik ((num / prev) :: acc) rk' ri'
    else none
  | _, _ => none

/-- Bareiss update for one trailing row starting with its column-`k` entry. -/
def stepRow (row_k : List ℤ) (prev piv : ℤ) : List ℤ → Option (List ℤ)
  | [] => none
  | aik :: rest => stepRowGo prev piv aik [] row_k rest

/-- Tail-recursive Bareiss update for all trailing rows. -/
def stepTail (prev piv : ℤ) (row_k : List ℤ) (acc : List (List ℤ)) :
    List (List ℤ) → Option (List (List ℤ))
  | [] => some acc.reverse
  | r :: rs =>
    match stepRow row_k prev piv r with
    | some r' => stepTail prev piv row_k (r' :: acc) rs
    | none => none

/-- Fuel-indexed division-free Bareiss verifier checking `piv > 0`, `floor * prev ≤ piv`,
and exact divisibility at every step. -/
def runBareiss (floor : ℕ) : ℕ → ℤ → List (List ℤ) → Option (ℤ × List (List ℤ))
  | 0, prev, mat => some (prev, mat)
  | _ + 1, prev, [] => some (prev, [])
  | fuel + 1, prev, (piv :: rk) :: rest =>
    if piv ≤ 0 then none
    else if (floor : ℤ) * prev > piv then none
    else match stepTail prev piv rk [] rest with
      | some rest' => runBareiss floor fuel piv rest'
      | none => none
  | _ + 1, _, [] :: _ => none

section NormAndQuad

private lemma getD_map_eq_zero {α : Type*} [Inhabited α] :
    ∀ (l : List α) (i : ℕ), l.length ≤ i → l.getD i default = default
  | [], _, _ => by simp [List.getD]
  | _ :: xs, 0, h => by simp at h
  | _ :: xs, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact getD_map_eq_zero xs i (by simpa using h)

private lemma listDot_replicate_zero : ∀ (u : List ℤ) (d : ℕ),
    listDot u (List.replicate d 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: as, d + 1 => by
    simp [List.replicate_succ, listDot, listDot_replicate_zero as d]

private lemma listDot_nil_left (v : List ℤ) : listDot [] v = 0 := rfl

private lemma listDot_nil_right (u : List ℤ) : listDot u [] = 0 := by
  cases u <;> rfl

private lemma listDot_comm : ∀ (u v : List ℤ), listDot u v = listDot v u
  | [], v => by rw [listDot_nil_left, listDot_nil_right]
  | u, [] => by rw [listDot_nil_left, listDot_nil_right]
  | a :: as, b :: bs => by
    simp only [listDot, mul_comm a b, listDot_comm as bs]

private lemma listDot_scale_left (c : ℤ) : ∀ (u v : List ℤ),
    listDot (vecScale c u) v = c * listDot u v
  | [], _ => by simp [vecScale, listDot]
  | _, [] => by simp [vecScale, listDot_nil_right]
  | a :: as, b :: bs => by
    change (c * a) * b + listDot (vecScale c as) bs = c * (a * b + listDot as bs)
    rw [listDot_scale_left c as bs]
    ring

private lemma listDot_add_right : ∀ (u v w : List ℤ),
    v.length = u.length → w.length = u.length →
    listDot u (vecAdd v w) = listDot u v + listDot u w
  | [], [], [], _, _ => rfl
  | a :: as, b :: bs, c :: cs, hv, hw => by
    simp only [vecAdd, listDot, listDot_add_right as bs cs (by simpa using hv) (by simpa using hw)]
    ring

private lemma sumSq_replicate_zero : ∀ d : ℕ, sumSq (List.replicate d 0) = 0
  | 0 => rfl
  | d + 1 => by simp [List.replicate_succ, sumSq, sumSq_replicate_zero d]

private lemma sumSq_scale (c : ℤ) : ∀ u : List ℤ, sumSq (vecScale c u) = c * c * sumSq u
  | [] => by simp [vecScale, sumSq]
  | a :: as => by
    change (c * a) * (c * a) + sumSq (vecScale c as) = c * c * (a * a + sumSq as)
    rw [sumSq_scale c as]
    ring

private lemma sumSq_add : ∀ (u v : List ℤ), v.length = u.length →
    sumSq (vecAdd u v) = sumSq u + 2 * listDot u v + sumSq v
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [vecAdd, sumSq, listDot, sumSq_add as bs (by simpa using h)]
    ring

private lemma vecAdd_length : ∀ (u v : List ℤ), v.length = u.length →
    (vecAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp [vecAdd, vecAdd_length as bs (by simpa using h)]

private lemma vecMulB_length (d : ℕ) : ∀ (xs : List ℤ) (B : List (List ℤ)),
    (∀ b ∈ B, b.length = d) → (vecMulB d xs B).length = d
  | [], _, _ => by simp [vecMulB]
  | _ :: _, [], _ => by simp [vecMulB]
  | x :: xs, b :: bs, hB => by
    have hb : b.length = d := hB b List.mem_cons_self
    have hxs : (vecMulB d xs bs).length = d :=
      vecMulB_length d xs bs (fun r hr => hB r (List.mem_cons_of_mem b hr))
    simp only [vecMulB]
    rw [vecAdd_length (vecScale x b) (vecMulB d xs bs) (by simpa [vecScale, hb] using hxs)]
    simp [vecScale, hb]

private lemma listDot_vecMulB (d : ℕ) (u : List ℤ) (hu : u.length = d) :
    ∀ (xs : List ℤ) (B : List (List ℤ)),
    (∀ b ∈ B, b.length = d) →
    listDot u (vecMulB d xs B) = listDot (B.map (listDot u)) xs
  | [], _, _ => by simp [vecMulB, listDot_replicate_zero, listDot_nil_right]
  | _, [], _ => by simp [vecMulB, listDot_replicate_zero, listDot_nil_left]
  | x :: xs, b :: bs, hB => by
    have hb : b.length = d := hB b List.mem_cons_self
    have hbs : ∀ r ∈ bs, r.length = d := fun r hr => hB r (List.mem_cons_of_mem b hr)
    have htail := vecMulB_length d xs bs hbs
    simp only [vecMulB, List.map_cons, listDot]
    rw [listDot_add_right u (vecScale x b) (vecMulB d xs bs)
          (by simp [vecScale, hb, hu]) (by rw [htail, hu])]
    rw [listDot_comm u (vecScale x b), listDot_scale_left, listDot_comm b u]
    rw [listDot_vecMulB d u hu xs bs hbs]
    ring

private lemma listDot_self_eq_sumSq : ∀ u : List ℤ, listDot u u = sumSq u
  | [] => rfl
  | a :: as => by simp [listDot, sumSq, listDot_self_eq_sumSq as]

private lemma gramMat_map_tail (b : List ℤ) (bs : List (List ℤ)) :
    (bs.map (fun a => listDot a b :: bs.map (fun c => listDot a c))).map List.tail =
      gramMat bs := by
  simp [gramMat, List.map_map, Function.comp_def]

/-- Exact connection between `listQuad (gramMat B) x` and the Euclidean squared norm of
`vecMulB d x B`. -/
theorem listQuad_gramMat_eq_sumSq (d : ℕ) :
    ∀ (B : List (List ℤ)) (x : List ℤ),
    (∀ b ∈ B, b.length = d) → x.length = B.length →
    listQuad (gramMat B) x = (sumSq (vecMulB d x B) : ℚ)
  | [], [], _, _ => by simp [gramMat, listQuad, vecMulB, sumSq_replicate_zero]
  | b :: bs, x0 :: xs, hB, hx => by
    have hb : b.length = d := hB b List.mem_cons_self
    have hbs : ∀ r ∈ bs, r.length = d := fun r hr => hB r (List.mem_cons_of_mem b hr)
    have hxs : xs.length = bs.length := by simpa using hx
    have ih := listQuad_gramMat_eq_sumSq d bs xs hbs hxs
    have hsq : sumSq (vecMulB d (x0 :: xs) (b :: bs)) =
        sumSq b * x0 * x0 + 2 * x0 * listDot (bs.map (listDot b)) xs +
          sumSq (vecMulB d xs bs) := by
      simp only [vecMulB]
      rw [sumSq_add (vecScale x0 b) (vecMulB d xs bs)
            (by rw [vecMulB_length d xs bs hbs]; simp [vecScale, hb])]
      rw [sumSq_scale, listDot_scale_left, listDot_vecMulB d b hb xs bs hbs]
      ring
    simp only [gramMat, List.map_cons, listQuad, List.headD_cons, List.tail_cons]
    rw [gramMat_map_tail, listDot_self_eq_sumSq, ih, hsq]
    push_cast
    ring

/-- Box squared-norm bound for lists: if every element has `|y| ≤ B`, then
`sumSq v ≤ v.length * B ^ 2`. -/
theorem sumSq_le_of_mem_abs_le (B : ℤ) :
    ∀ v : List ℤ, (∀ y ∈ v, |y| ≤ B) → sumSq v ≤ (v.length : ℤ) * B ^ 2
  | [], _ => by simp [sumSq]
  | a :: as, h => by
    have ha := h a List.mem_cons_self
    have has := sumSq_le_of_mem_abs_le B as (fun y hy => h y (List.mem_cons_of_mem a hy))
    have ha_sq : a * a ≤ B ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    simp only [sumSq, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma sumSq_eq_zero_iff : ∀ v : List ℤ, sumSq v = 0 ↔ ∀ y ∈ v, y = 0
  | [] => by simp [sumSq]
  | a :: as => by
    have hnonneg : ∀ l : List ℤ, 0 ≤ sumSq l := by
      intro l; induction l with
      | nil => simp [sumSq]
      | cons c cs ih => simp only [sumSq]; nlinarith
    simp only [sumSq, List.mem_cons]
    constructor
    · intro h
      have ha : a = 0 := by nlinarith [hnonneg as]
      have has : sumSq as = 0 := by nlinarith
      intro y hy
      rcases hy with rfl | hy
      · exact ha
      · exact (sumSq_eq_zero_iff as).mp has y hy
    · intro h
      have ha : a = 0 := h a (Or.inl rfl)
      have has : sumSq as = 0 := (sumSq_eq_zero_iff as).mpr (fun y hy => h y (Or.inr hy))
      simp [ha, has]

end NormAndQuad

section BareissSound

private lemma getD_reverse_append {α : Type*} [Inhabited α] (acc res : List α) :
    ∀ (j : ℕ), j < res.length → (acc.reverse ++ res).getD (acc.length + j) default =
      res.getD j default := by
  intro j _
  have hlen : acc.reverse.length = acc.length := List.length_reverse
  rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp [List.getD_eq_getElem?_getD]

private lemma stepRowGo_spec (prev piv aik : ℤ) (hprev : prev ≠ 0) :
    ∀ (acc rk ri res : List ℤ),
    stepRowGo prev piv aik acc rk ri = some res →
    rk.length = ri.length ∧
    res.length = acc.length + ri.length ∧
    ∀ j, j < rk.length →
      prev * res.getD (acc.length + j) 0 =
        ri.getD j 0 * piv - aik * rk.getD j 0
  | acc, [], [], res, h => by
    simp only [stepRowGo, Option.some.injEq] at h
    subst h
    simp
  | acc, rkj :: rk', rij :: ri', res, h => by
    simp only [stepRowGo] at h
    split_ifs at h with hmod
    · have hdiv : (rij * piv - aik * rkj) % prev = 0 := by
        simpa [beq_iff_eq] using hmod
      have hih := stepRowGo_spec prev piv aik hprev
        (((rij * piv - aik * rkj) / prev) :: acc) rk' ri' res h
      refine ⟨by simp [hih.1], by simp [hih.2.1]; omega, ?_⟩
      intro j hj
      cases j with
      | zero =>
        -- Recover `res = acc.reverse ++ q :: tail` via helper characterization below
        have hrev : ∀ (acc2 rk2 ri2 res2 : List ℤ),
            stepRowGo prev piv aik acc2 rk2 ri2 = some res2 →
            ∃ tl, res2 = acc2.reverse ++ tl ∧ tl.length = ri2.length := by
          intro acc2 rk2 ri2
          induction rk2 generalizing acc2 ri2 with
          | nil =>
            intro res2 hr
            cases ri2 with
            | nil =>
              simp only [stepRowGo, Option.some.injEq] at hr
              exact ⟨[], by simp [hr], rfl⟩
            | cons _ _ => simp [stepRowGo] at hr
          | cons a as ihs =>
            intro res2 hr
            cases ri2 with
            | nil => simp [stepRowGo] at hr
            | cons b bs =>
              simp only [stepRowGo] at hr
              split_ifs at hr with hm
              · obtain ⟨tl, htl, hlen⟩ := ihs (((b * piv - aik * a) / prev) :: acc2) bs res2 hr
                refine ⟨((b * piv - aik * a) / prev) :: tl, ?_, by simp [hlen]⟩
                simpa [List.reverse_cons, List.append_assoc] using htl
        obtain ⟨tl, htl, _⟩ := hrev
          (((rij * piv - aik * rkj) / prev) :: acc) rk' ri' res h
        have hres : res = acc.reverse ++ ((rij * piv - aik * rkj) / prev) :: tl := by
          simpa [List.reverse_cons, List.append_assoc] using htl
        rw [hres, add_zero]
        have hidx := getD_reverse_append acc (((rij * piv - aik * rkj) / prev) :: tl) 0 (by simp)
        change (acc.reverse ++ ((rij * piv - aik * rkj) / prev) :: tl).getD (acc.length + 0) 0 =
          (((rij * piv - aik * rkj) / prev) :: tl).getD 0 0 at hidx
        simp only [add_zero, List.getD_cons_zero] at hidx
        rw [hidx, List.getD_cons_zero, List.getD_cons_zero]
        exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv)
      | succ j' =>
        have hj' : j' < rk'.length := by simpa using hj
        have hstep := hih.2.2 j' hj'
        simp only [List.length_cons, List.getD_cons_succ] at hstep ⊢
        rw [show acc.length + 1 + j' = acc.length + (j' + 1) by omega] at hstep
        exact hstep
  | _, [], _ :: _, _, h => by simp [stepRowGo] at h
  | _, _ :: _, [], _, h => by simp [stepRowGo] at h

private lemma stepTail_spec (prev piv : ℤ) (rk : List ℤ) (hprev : prev ≠ 0) :
    ∀ (acc rs rs' : List (List ℤ)),
    stepTail prev piv rk acc rs = some rs' →
    rs'.length = acc.length + rs.length ∧
    ∀ i, i < rs.length →
      (rs'.getD (acc.length + i) []).length = rk.length ∧
      ∃ aik ri',
        rs.getD i [] = aik :: ri' ∧
        ri'.length = rk.length ∧
        ∀ j, j < rk.length →
          prev * (rs'.getD (acc.length + i) []).getD j 0 =
            ri'.getD j 0 * piv - aik * rk.getD j 0
  | acc, [], rs', h => by
    simp only [stepTail, Option.some.injEq] at h
    subst h
    simp
  | acc, r :: rs, rs', h => by
    simp only [stepTail] at h
    cases hsr : stepRow rk prev piv r with
    | none => simp [hsr] at h
    | some r' =>
      simp only [hsr] at h
      have hih := stepTail_spec prev piv rk hprev (r' :: acc) rs rs' h
      cases r with
      | nil => simp [stepRow] at hsr
      | cons aik ri' =>
        simp only [stepRow] at hsr
        have hr_spec := stepRowGo_spec prev piv aik hprev [] rk ri' r' hsr
        refine ⟨by simp [hih.1]; omega, ?_⟩
        intro i hi
        cases i with
        | zero =>
          have hrev : ∀ (acc2 rs2 rs2' : List (List ℤ)),
              stepTail prev piv rk acc2 rs2 = some rs2' →
              ∃ tl, rs2' = acc2.reverse ++ tl := by
            intro acc2 rs2
            induction rs2 generalizing acc2 with
            | nil =>
              intro rs2' ht
              simp only [stepTail, Option.some.injEq] at ht
              exact ⟨[], by simp [ht]⟩
            | cons s ss ihs =>
              intro rs2' ht
              simp only [stepTail] at ht
              cases hss : stepRow rk prev piv s with
              | none => simp [hss] at ht
              | some s' =>
                simp only [hss] at ht
                obtain ⟨tl, htl⟩ := ihs (s' :: acc2) rs2' ht
                exact ⟨s' :: tl, by simpa [List.reverse_cons, List.append_assoc] using htl⟩
          obtain ⟨tl, htl⟩ := hrev (r' :: acc) rs rs' h
          have hrs' : rs' = acc.reverse ++ r' :: tl := by
            simpa [List.reverse_cons, List.append_assoc] using htl
          rw [hrs', add_zero]
          have hidx : (acc.reverse ++ r' :: tl).getD acc.length [] = r' := by
            have := getD_reverse_append acc (r' :: tl) 0 (by simp)
            simp at this ⊢
          rw [hidx, List.getD_cons_zero]
          refine ⟨by rw [hr_spec.2.1]; simp [hr_spec.1],
            aik, ri', rfl, hr_spec.1.symm, ?_⟩
          intro j hj
          simpa using hr_spec.2.2 j hj
        | succ i' =>
          have hi' : i' < rs.length := by simpa using hi
          have hstep := hih.2 i' hi'
          simp only [List.length_cons, List.getD_cons_succ] at hstep ⊢
          rw [show acc.length + 1 + i' = acc.length + (i' + 1) by omega] at hstep
          exact hstep

private lemma listQuad_eq_double_sum :
    ∀ (m : ℕ) (A : List (List ℤ)) (x : List ℤ),
    IsSqSymm m A → x.length = m →
    listQuad A x =
      ∑ i ∈ range m, ∑ j ∈ range m,
        (x.getD i 0 : ℚ) * (((A.getD i []).getD j 0 : ℤ) : ℚ) * (x.getD j 0 : ℚ)
  | 0, [], [], _, _ => by simp [listQuad]
  | m + 1, row :: rows, x0 :: xs, hsym, hx => by
    have hrow_len : row.length = m + 1 := hsym.2.1 row List.mem_cons_self
    have hrows_len : rows.length = m := by simpa using hsym.1
    have hxs_len : xs.length = m := by simpa using hx
    cases row with
    | nil => simp at hrow_len
    | cons a00 rk =>
      have htail_sym : IsSqSymm m (rows.map List.tail) := by
        refine ⟨by simp [hrows_len], ?_, ?_⟩
        · intro r hr
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
          have hl : r0.length = m + 1 := hsym.2.1 r0 (List.mem_cons_of_mem _ hr0)
          simp [List.length_tail, hl]
        · intro i j hi hj
          have hget : ∀ k, k < m → (rows.map List.tail).getD k [] = (rows.getD k []).tail := by
            intro k hk
            simp [List.getD_eq_getElem?_getD, hk, hrows_len]
          rw [hget i hi, hget j hj]
          have hti : ((rows.getD i []).tail).getD j 0 = (rows.getD i []).getD (j + 1) 0 := by
            cases hr : rows.getD i [] with
            | nil =>
              have hi_mem : rows.getD i [] ∈ rows := by
                have hlt : i < rows.length := by omega
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                exact List.getElem_mem _
              have := hsym.2.1 _ (List.mem_cons_of_mem _ hi_mem)
              rw [hr] at this; simp at this
            | cons _ _ => simp
          have htj : ((rows.getD j []).tail).getD i 0 = (rows.getD j []).getD (i + 1) 0 := by
            cases hr : rows.getD j [] with
            | nil =>
              have hj_mem : rows.getD j [] ∈ rows := by
                have hlt : j < rows.length := by omega
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                exact List.getElem_mem _
              have := hsym.2.1 _ (List.mem_cons_of_mem _ hj_mem)
              rw [hr] at this; simp at this
            | cons _ _ => simp
          rw [hti, htj]
          have h := hsym.2.2 (i + 1) (j + 1) (by omega) (by omega)
          simpa using h
      have ih := listQuad_eq_double_sum m (rows.map List.tail) xs htail_sym hxs_len
      have hdot_sum : (listDot rk xs : ℚ) =
          ∑ j ∈ range m, (rk.getD j 0 : ℚ) * (xs.getD j 0 : ℚ) := by
        have haux : ∀ (l1 l2 : List ℤ), l1.length = l2.length →
            listDot l1 l2 = ∑ j ∈ range l1.length, l1.getD j 0 * l2.getD j 0 := by
          intro l1
          induction l1 with
          | nil => intro l2 h2; cases l2 <;> simp [listDot] at h2 ⊢
          | cons c cs ihc =>
            intro l2 h2
            cases l2 with
            | nil => simp at h2
            | cons d ds =>
              rw [List.length_cons, sum_range_succ']
              simp only [listDot, List.getD_cons_zero, List.getD_cons_succ,
                ihc ds (by simpa using h2)]
              ring
        have hrk : rk.length = m := by simpa using hrow_len
        have hsum := haux rk xs (hrk.trans hxs_len.symm)
        rw [hrk] at hsum
        exact_mod_cast hsum
      rw [listQuad, List.headD_cons, List.tail_cons, ih, hdot_sum]
      rw [sum_range_succ']
      have htop : ∑ j ∈ range (m + 1),
          ((x0 :: xs).getD 0 0 : ℚ) * ((((a00 :: rk) :: rows).getD 0 []).getD j 0 : ℚ) *
            ((x0 :: xs).getD j 0 : ℚ) =
          (a00 : ℚ) * (x0 : ℚ) ^ 2 +
            (x0 : ℚ) * ∑ j ∈ range m, (rk.getD j 0 : ℚ) * (xs.getD j 0 : ℚ) := by
        rw [sum_range_succ', mul_sum]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        have heq : ∑ j ∈ range m, (x0 : ℚ) * (rk.getD j 0 : ℚ) * (xs.getD j 0 : ℚ) =
            ∑ j ∈ range m, (x0 : ℚ) * ((rk.getD j 0 : ℚ) * (xs.getD j 0 : ℚ)) :=
          sum_congr rfl fun j _ => by ring
        rw [heq]; ring
      have hbot : ∑ i ∈ range m, ∑ j ∈ range (m + 1),
          ((x0 :: xs).getD (i + 1) 0 : ℚ) *
            ((((a00 :: rk) :: rows).getD (i + 1) []).getD j 0 : ℚ) *
            ((x0 :: xs).getD j 0 : ℚ) =
          (x0 : ℚ) * ∑ i ∈ range m, (rk.getD i 0 : ℚ) * (xs.getD i 0 : ℚ) +
          ∑ i ∈ range m, ∑ j ∈ range m,
            (xs.getD i 0 : ℚ) * (((rows.map List.tail).getD i []).getD j 0 : ℚ) *
              (xs.getD j 0 : ℚ) := by
        have hsplit : ∀ i ∈ range m, ∑ j ∈ range (m + 1),
            ((x0 :: xs).getD (i + 1) 0 : ℚ) *
              ((((a00 :: rk) :: rows).getD (i + 1) []).getD j 0 : ℚ) *
              ((x0 :: xs).getD j 0 : ℚ) =
            (x0 : ℚ) * ((rk.getD i 0 : ℚ) * (xs.getD i 0 : ℚ)) +
            ∑ j ∈ range m,
              (xs.getD i 0 : ℚ) * (((rows.map List.tail).getD i []).getD j 0 : ℚ) *
                (xs.getD j 0 : ℚ) := by
          intro i hi
          have him : i < m := mem_range.mp hi
          rw [sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          have hcol : (rows.getD i []).getD 0 0 = rk.getD i 0 := by
            have := hsym.2.2 (i + 1) 0 (by omega) (by omega)
            simpa using this
          have htl_eq : ∀ j ∈ range m,
              (rows.getD i []).getD (j + 1) 0 = ((rows.map List.tail).getD i []).getD j 0 := by
            intro j _
            have hm_eq : (rows.map List.tail).getD i [] = (rows.getD i []).tail := by
              simp [List.getD_eq_getElem?_getD, him, hrows_len]
            rw [hm_eq]
            cases hr : rows.getD i [] with
            | nil =>
              have hi_mem : rows.getD i [] ∈ rows := by
                have hlt : i < rows.length := by omega
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                exact List.getElem_mem _
              have := hsym.2.1 _ (List.mem_cons_of_mem _ hi_mem)
              rw [hr] at this; simp at this
            | cons _ _ => simp
          rw [hcol]
          have htail_sum :
              ∑ j ∈ range m, (xs.getD i 0 : ℚ) * ((rows.getD i []).getD (j + 1) 0 : ℚ) *
                (xs.getD j 0 : ℚ) =
              ∑ j ∈ range m, (xs.getD i 0 : ℚ) * (((rows.map List.tail).getD i []).getD j 0 : ℚ) *
                (xs.getD j 0 : ℚ) :=
            sum_congr rfl fun j hj => by rw [htl_eq j hj]
          rw [htail_sum]; ring
        rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum]
      rw [htop, hbot]; ring
  | m + 1, [], _, hsym, _ => by have := hsym.1; simp at this
  | m + 1, _ :: _, [], _, hx => by simp at hx

private lemma listQuad_replicate_zero :
    ∀ (m : ℕ) (A : List (List ℤ)), IsSqSymm m A →
    listQuad A (List.replicate m 0) = 0
  | 0, [], _ => by simp [listQuad]
  | m + 1, row :: rows, hsym => by
    rw [List.replicate_succ, listQuad]
    have htail : IsSqSymm m (rows.map List.tail) := by
      have hrows_len : rows.length = m := by simpa using hsym.1
      refine ⟨by simp [hrows_len], ?_, ?_⟩
      · intro r hr
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        have hl : r0.length = m + 1 := hsym.2.1 r0 (List.mem_cons_of_mem _ hr0)
        simp [List.length_tail, hl]
      · intro i j hi hj
        have hget : ∀ k, k < m → (rows.map List.tail).getD k [] = (rows.getD k []).tail := by
          intro k hk; simp [List.getD_eq_getElem?_getD, hk, hrows_len]
        have hshift : ∀ a b, a < m →
            ((rows.getD a []).tail).getD b 0 = (rows.getD a []).getD (b + 1) 0 := by
          intro a b ha
          cases hr : rows.getD a [] with
          | nil =>
            have ha_mem : rows.getD a [] ∈ rows := by
              have hlt : a < rows.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              exact List.getElem_mem _
            have := hsym.2.1 _ (List.mem_cons_of_mem _ ha_mem)
            rw [hr] at this; simp at this
          | cons _ _ => simp
        rw [hget i hi, hget j hj, hshift i j hi, hshift j i hj]
        simpa using hsym.2.2 (i + 1) (j + 1) (by omega) (by omega)
    simp [listQuad_replicate_zero m (rows.map List.tail) htail]

/-- Soundness of `runBareiss`: if `runBareiss floor fuel prev A = some (finalD, [])` on a
symmetric `m × m` matrix (`m ≤ fuel`) with `0 < prev`, then every nonzero integer vector
`x : List ℤ` of length `m` satisfies `(floor : ℚ) ≤ listQuad A x / (prev : ℚ)`. -/
theorem runBareiss_sound (floor : ℕ) :
    ∀ (fuel m : ℕ) (prev : ℤ) (A : List (List ℤ)) (finalD : ℤ),
    m ≤ fuel → 0 < prev → IsSqSymm m A →
    runBareiss floor fuel prev A = some (finalD, []) →
    ∀ (x : List ℤ), x.length = m → x ≠ List.replicate m 0 →
      (floor : ℚ) ≤ listQuad A x / (prev : ℚ)
  | _, 0, _, _, _, _, _, _, _, x, hx, hne => by
    cases x with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hx
  | 0, m + 1, _, _, _, hmf, _, _, _, _, _, _ => by omega
  | fuel + 1, m + 1, prev, [], _, _, _, hsym, _, _, _, _ => by
    have := hsym.1; simp at this
  | fuel + 1, m + 1, prev, [] :: _, _, _, _, hsym, _, _, _, _ => by
    have := hsym.2.1 [] List.mem_cons_self; simp at this
  | fuel + 1, m + 1, prev, (piv :: rk) :: rest, finalD, hmf, hprev, hsym, hrun, x, hx, hne => by
    simp only [runBareiss] at hrun
    split_ifs at hrun with hpiv_le hfl_gt
    cases hst : stepTail prev piv rk [] rest with
    | none => simp [hst] at hrun
    | some rest' =>
      simp only [hst] at hrun
      have hpiv_pos : 0 < piv := by omega
      have hfloor_le : (floor : ℤ) * prev ≤ piv := by omega
      have hrest_len : rest.length = m := by simpa using hsym.1
      have hrk_len : rk.length = m := by
        have := hsym.2.1 (piv :: rk) List.mem_cons_self; simpa using this
      have hspec := stepTail_spec prev piv rk hprev.ne' [] rest rest' hst
      have hrest'_sym : IsSqSymm m rest' := by
        refine ⟨by simpa [hrest_len] using hspec.1, ?_, ?_⟩
        · intro r hr
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
          have hi_m : i < m := by
            have := hspec.1; simp [hrest_len] at this; omega
          have := (hspec.2 i (by omega)).1
          simpa [List.getD_eq_getElem?_getD, hi, hrk_len] using this
        · intro i j hi hj
          obtain ⟨ai, ri', hri_eq, _, hri_sp⟩ := (hspec.2 i (by omega)).2
          obtain ⟨aj, rj', hrj_eq, _, hrj_sp⟩ := (hspec.2 j (by omega)).2
          have h1 := hri_sp j (by omega)
          have h2 := hrj_sp i (by omega)
          have hai : ai = rk.getD i 0 := by
            have h := hsym.2.2 (i + 1) 0 (by omega) (by omega)
            rw [List.getD_cons_succ, List.getD_cons_zero, hri_eq, List.getD_cons_zero,
              List.getD_cons_succ] at h
            exact h
          have haj : aj = rk.getD j 0 := by
            have h := hsym.2.2 (j + 1) 0 (by omega) (by omega)
            rw [List.getD_cons_succ, List.getD_cons_zero, hrj_eq, List.getD_cons_zero,
              List.getD_cons_succ] at h
            exact h
          have hdiag : ri'.getD j 0 = rj'.getD i 0 := by
            have h := hsym.2.2 (i + 1) (j + 1) (by omega) (by omega)
            rw [List.getD_cons_succ, List.getD_cons_succ, hri_eq, hrj_eq,
              List.getD_cons_succ, List.getD_cons_succ] at h
            exact h
          have heq : prev * (rest'.getD i []).getD j 0 = prev * (rest'.getD j []).getD i 0 := by
            simp only [List.length_nil, zero_add] at h1 h2
            rw [h1, h2, hai, haj, hdiag]; ring
          exact mul_left_cancel₀ hprev.ne' heq
      cases x with
      | nil => simp at hx
      | cons x0 xs =>
        have hxs_len : xs.length = m := by simpa using hx
        have hprev_q : (0 : ℚ) < (prev : ℚ) := by exact_mod_cast hprev
        have hpiv_q : (0 : ℚ) < (piv : ℚ) := by exact_mod_cast hpiv_pos
        have hfloor_q : (floor : ℚ) ≤ (piv : ℚ) / (prev : ℚ) := by
          rw [le_div_iff₀ hprev_q]; exact_mod_cast hfloor_le
        have hdot_sum : (listDot rk xs : ℚ) =
            ∑ i ∈ range m, (rk.getD i 0 : ℚ) * (xs.getD i 0 : ℚ) := by
          have haux : ∀ (l1 l2 : List ℤ), l1.length = l2.length →
              listDot l1 l2 = ∑ j ∈ range l1.length, l1.getD j 0 * l2.getD j 0 := by
            intro l1
            induction l1 with
            | nil => intro l2 h2; cases l2 <;> simp [listDot] at h2 ⊢
            | cons c cs ihc =>
              intro l2 h2
              cases l2 with
              | nil => simp at h2
              | cons d ds =>
                rw [List.length_cons, sum_range_succ']
                simp only [listDot, List.getD_cons_zero, List.getD_cons_succ,
                  ihc ds (by simpa using h2)]
                ring
          have hsum := haux rk xs (hrk_len.trans hxs_len.symm)
          rw [hrk_len] at hsum
          exact_mod_cast hsum
        have htail_sym : IsSqSymm m (rest.map List.tail) := by
          refine ⟨by simp [hrest_len], ?_, ?_⟩
          · intro r hr
            obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
            have hl := hsym.2.1 r0 (List.mem_cons_of_mem _ hr0)
            simp [List.length_tail, hl]
          · intro i j hi hj
            have hget : ∀ k, k < m → (rest.map List.tail).getD k [] = (rest.getD k []).tail := by
              intro k hk; simp [List.getD_eq_getElem?_getD, hk, hrest_len]
            have hsh : ∀ a b, a < m →
                ((rest.getD a []).tail).getD b 0 = (rest.getD a []).getD (b + 1) 0 := by
              intro a b ha
              obtain ⟨_, ri', hri_eq, _, _⟩ := (hspec.2 a (by omega)).2
              rw [hri_eq]; rfl
            rw [hget i hi, hget j hj, hsh i j hi, hsh j i hj]
            simpa using hsym.2.2 (i + 1) (j + 1) (by omega) (by omega)
        have hschur_quad : (prev : ℚ) * listQuad rest' xs =
            (piv : ℚ) * listQuad (rest.map List.tail) xs - (listDot rk xs : ℚ) ^ 2 := by
          rw [listQuad_eq_double_sum m rest' xs hrest'_sym hxs_len,
              listQuad_eq_double_sum m (rest.map List.tail) xs htail_sym hxs_len,
              hdot_sum, mul_sum, mul_sum]
          have hstep_sum :
              ∑ i ∈ range m, (prev : ℚ) * ∑ j ∈ range m,
                (xs.getD i 0 : ℚ) * (((rest'.getD i []).getD j 0 : ℤ) : ℚ) *
                  (xs.getD j 0 : ℚ) =
              ∑ i ∈ range m, ∑ j ∈ range m,
                ((piv : ℚ) *
                  ((xs.getD i 0 : ℚ) *
                    ((((rest.map List.tail).getD i []).getD j 0 : ℤ) : ℚ) *
                    (xs.getD j 0 : ℚ)) -
                 ((rk.getD i 0 : ℚ) * (xs.getD i 0 : ℚ)) *
                   ((rk.getD j 0 : ℚ) * (xs.getD j 0 : ℚ))) := by
            refine sum_congr rfl fun i hi => ?_
            have him : i < m := mem_range.mp hi
            rw [mul_sum]
            refine sum_congr rfl fun j hj => ?_
            have hjm : j < m := mem_range.mp hj
            obtain ⟨ai, ri', hri_eq, _, hri_sp⟩ := (hspec.2 i (by omega)).2
            have he := hri_sp j (by omega)
            simp only [List.length_nil, zero_add] at he
            have hai : ai = rk.getD i 0 := by
              have h := hsym.2.2 (i + 1) 0 (by omega) (by omega)
              rw [List.getD_cons_succ, List.getD_cons_zero, hri_eq, List.getD_cons_zero,
                List.getD_cons_succ] at h
              exact h
            have htl : ((rest.map List.tail).getD i []).getD j 0 = ri'.getD j 0 := by
              have hm_eq : (rest.map List.tail).getD i [] = (rest.getD i []).tail := by
                simp [List.getD_eq_getElem?_getD, him, hrest_len]
              rw [hm_eq, hri_eq]; rfl
            have heq : (prev : ℚ) * (((rest'.getD i []).getD j 0 : ℤ) : ℚ) =
                (ri'.getD j 0 : ℚ) * (piv : ℚ) - (rk.getD i 0 : ℚ) * (rk.getD j 0 : ℚ) := by
              rw [← hai]; exact_mod_cast he
            rw [htl]
            calc (prev : ℚ) * ((xs.getD i 0 : ℚ) *
                    (((rest'.getD i []).getD j 0 : ℤ) : ℚ) * (xs.getD j 0 : ℚ))
                = (xs.getD i 0 : ℚ) *
                    ((prev : ℚ) * (((rest'.getD i []).getD j 0 : ℤ) : ℚ)) *
                    (xs.getD j 0 : ℚ) := by ring
              _ = (xs.getD i 0 : ℚ) *
                    ((ri'.getD j 0 : ℚ) * (piv : ℚ) - (rk.getD i 0 : ℚ) * (rk.getD j 0 : ℚ)) *
                    (xs.getD j 0 : ℚ) := by rw [heq]
              _ = _ := by ring
          rw [hstep_sum]
          simp_rw [sum_sub_distrib, ← mul_sum]
          rw [← sum_mul, sq]
        have hdecomp : listQuad ((piv :: rk) :: rest) (x0 :: xs) / (prev : ℚ) =
            ((piv : ℚ) * (x0 : ℚ) + (listDot rk xs : ℚ)) ^ 2 / ((prev : ℚ) * (piv : ℚ)) +
              listQuad rest' xs / (piv : ℚ) := by
          simp only [listQuad, List.headD_cons, List.tail_cons]
          field_simp [hprev_q.ne', hpiv_q.ne']
          linarith [hschur_quad]
        rw [hdecomp]
        by_cases hxs0 : xs = List.replicate m 0
        · have hx0_ne : x0 ≠ 0 := by
            intro hx0; exact hne (by simp [hx0, hxs0, List.replicate_succ])
          have hdot0 : listDot rk xs = 0 := by rw [hxs0, listDot_replicate_zero]
          have hq0 : listQuad rest' xs = 0 := by
            rw [hxs0]; exact listQuad_replicate_zero m rest' hrest'_sym
          have hx0_sq : (1 : ℚ) ≤ (x0 : ℚ) ^ 2 := by
            have hz : (1 : ℤ) ≤ x0 ^ 2 := by nlinarith [Int.one_le_abs hx0_ne, sq_abs x0]
            exact_mod_cast hz
          rw [hdot0, hq0]
          simp only [Int.cast_zero, add_zero, zero_div]
          have hterm_eq : ((piv : ℚ) * (x0 : ℚ)) ^ 2 / ((prev : ℚ) * (piv : ℚ)) =
              (x0 : ℚ) ^ 2 * ((piv : ℚ) / (prev : ℚ)) := by
            field_simp [hprev_q.ne', hpiv_q.ne']
          rw [hterm_eq]
          nlinarith [div_pos hpiv_q hprev_q]
        · have ih := runBareiss_sound floor fuel m piv rest' finalD
            (by omega) hpiv_pos hrest'_sym hrun xs hxs_len hxs0
          have hsq_nn : 0 ≤ ((piv : ℚ) * (x0 : ℚ) + (listDot rk xs : ℚ)) ^ 2 /
              ((prev : ℚ) * (piv : ℚ)) :=
            div_nonneg (sq_nonneg _) (mul_pos hprev_q hpiv_q).le
          linarith

end BareissSound

private lemma gramMat_isSqSymm (B : List (List ℤ)) : IsSqSymm B.length (gramMat B) := by
  refine ⟨by simp [gramMat], ?_, ?_⟩
  · intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp
  · intro i j hi hj
    simp only [gramMat, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    exact listDot_comm _ _

/-- Shape verification: `basis31` has `31` rows of length `31`. -/
theorem basis31_shape : basis31.length = 31 ∧ ∀ b ∈ basis31, b.length = 31 := by
  decide

/-- Concrete kernel-verified Bareiss certificate for `basis31`:
all `31` pivots are strictly positive, all divisions are exact, every squared Gram-Schmidt
length ratio satisfies `4009 * D_{k-1} ≤ D_k`, and `D_31 = blsIndex ^ 2`. -/
theorem bls31_bareiss_det_eq_index_sq :
    runBareiss 4009 31 1 (gramMat basis31) = some (blsIndex * blsIndex, []) := by
  decide

/-- Every nonzero integer combination `v = x^T · basis31` (`x ∈ ℤ^31 \ {0}`) has squared
Euclidean norm at least `4009`. -/
theorem bls31_nonzero_norm_sq_ge_4009 (x : List ℤ) (hx : x.length = 31)
    (hne : x ≠ List.replicate 31 0) :
    (4009 : ℤ) ≤ sumSq (vecMulB 31 x basis31) := by
  have hlen : basis31.length = 31 := basis31_shape.1
  have hsym : IsSqSymm 31 (gramMat basis31) := by
    simpa [hlen] using gramMat_isSqSymm basis31
  have hq := runBareiss_sound 4009 31 31 1 (gramMat basis31) (blsIndex * blsIndex)
    (le_refl 31) Int.one_pos hsym bls31_bareiss_det_eq_index_sq x hx hne
  simp only [Int.cast_one, div_one] at hq
  rw [listQuad_gramMat_eq_sumSq 31 basis31 x basis31_shape.2 (by rw [hlen, hx])] at hq
  exact_mod_cast hq

/-- BLS12-381 dimension-31 box exclusion: any lattice vector `v = x^T · basis31` with
`‖v‖_∞ ≤ 4` satisfies `x = 0` and `v = 0` (since `31 * 4 ^ 2 = 496 < 4009`). -/
theorem bls31_box_four_eq_zero (x : List ℤ) (hx : x.length = 31)
    (hbox : ∀ y ∈ vecMulB 31 x basis31, |y| ≤ 4) :
    x = List.replicate 31 0 ∧ ∀ y ∈ vecMulB 31 x basis31, y = 0 := by
  have hx0 : x = List.replicate 31 0 := by
    by_contra hne
    have hge := bls31_nonzero_norm_sq_ge_4009 x hx hne
    have hlen_v : (vecMulB 31 x basis31).length = 31 := vecMulB_length 31 x basis31 basis31_shape.2
    have hle := sumSq_le_of_mem_abs_le 4 (vecMulB 31 x basis31) hbox
    rw [hlen_v] at hle
    omega
  refine ⟨hx0, ?_⟩
  rw [hx0]
  have hv_sq : sumSq (vecMulB 31 (List.replicate 31 0) basis31) = 0 := by
    have hq := listQuad_gramMat_eq_sumSq 31 basis31 (List.replicate 31 0)
      basis31_shape.2 (by rw [basis31_shape.1, List.length_replicate])
    have hsym : IsSqSymm 31 (gramMat basis31) := by
      simpa [basis31_shape.1] using gramMat_isSqSymm basis31
    rw [listQuad_replicate_zero 31 (gramMat basis31) hsym] at hq
    exact_mod_cast hq.symm
  exact (sumSq_eq_zero_iff _).mp hv_sq

/-- All `10` base moduli in `logs31` are prime numbers. -/
theorem bls31_primes : ∀ t ∈ logs31, t.1.Prime := by
  intro t ht
  simp only [logs31, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The `10` prime-power moduli in `logs31` are pairwise coprime. -/
theorem bls31_pairwise_coprime :
    (logs31.map (fun t => t.1 ^ t.2.1)).Pairwise Nat.Coprime := by
  decide

/-- The product of the `10` prime-power moduli satisfies `modulus ^ 2 > blsPrime`. -/
theorem bls31_modulus_sq_gt_p :
    ((logs31.map (fun t => t.1 ^ t.2.1)).prod) ^ 2 > blsPrime := by
  decide

/-- Every row of `basis31` satisfies all `10` prime-power congruence constraints. -/
theorem bls31_congruences_hold :
    ∀ t ∈ logs31, ∀ b ∈ basis31, listDot b t.2.2 % ((t.1 ^ t.2.1 : ℕ) : ℤ) = 0 := by
  decide

/-- Product of individual row-image orders equals `blsIndex`. -/
theorem bls31_index_eq :
    (logs31.map (fun t =>
      let m := t.1 ^ t.2.1
      m / t.2.2.foldl (fun g w => Nat.gcd g w.natAbs) m)).prod = blsIndex.toNat := by
  decide

end ProximityGap.BlsOppositeDim31Cert
