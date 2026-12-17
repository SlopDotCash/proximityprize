/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Init

/-!
# The half-rate ladder ceiling at 722 million agreements

This checks the arithmetic for the 268 cases in residual-synthesis.md.
The reduction to one regular factor and the geometric multiplicity
estimate from separant-ladder.md are inputs to the final implication.
-/

namespace ProximityGap.LadderCeiling

/-- Last degree, weight and total degree intervals in the residual table. -/
def rows : List (Nat × Nat × Nat × Nat) :=
  [(1,8,21,49), (1,9,24,47), (1,10,22,45), (1,11,22,42),
   (1,12,22,40), (1,13,22,37), (1,14,22,33), (1,15,22,28),
   (2,10,22,45), (2,11,22,42), (2,12,22,40), (2,13,22,36),
   (2,14,22,33), (2,15,22,28), (3,14,22,32), (3,15,22,28)]

/-- The triples accepted by the single-factor reduction. -/
def cases : List (Nat × Nat × Nat) :=
  rows.flatMap fun (q,w,lo,hi) =>
    (List.range (hi + 1 - lo)).map fun i => (q,w,lo + i)

/-- The three mixed derivatives of the chamber polynomial, summed
with factorial weights and scaled by 576 to clear denominators. -/
def scaled (q w d : Nat) : Nat :=
  let E := d - 1
  let G := w - 3
  let b := w - 4
  let c := w - 8
  let x := 12 * d * G + 48 * E * w - 25 * w * G
  let y := 12 * (d * b + E * w) * G + 36 * E * w * b - 25 * w * b * G
  let z := 12 * (d * b * c + E * w * c + (d-2) * w * b) * G +
    24 * E * w * b * c - 25 * w * b * c * G
  2 * x * G ^ 3 + (if 2 ≤ q then 2 * y * G ^ 2 else 0) +
    (if 3 ≤ q then z * G else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    cases.length = 268 ∧
    (cases.all fun (q,w,d) => decide (scaled q w d ≤ 144 * 1027299)) = true ∧
    scaled 3 15 28 = 144 * 1027299 := by decide +kernel

private theorem member_test {α : Type} (xs : List α) (f : α → Bool) (x : α)
    (h : xs.all f = true) (hx : x ∈ xs) : f x = true :=
  List.all_eq_true.mp h _ hx

set_option maxHeartbeats 1600000 in
/-- Uniform count, assuming the population split and the isolated graph estimate. -/
theorem uniform {listSize remaining q w d : Nat}
    (hcase : (q,w,d) ∈ cases)
    (hremove : listSize ≤ remaining +
      6480995765648818804262219516799435850 + 854248302679247313960229538420326400)
    (hgraph : 576 * remaining ≤ (2^29 + 4)^4 * scaled q w d) :
    listSize ≤ 21343501361839496933251847219279510502666 := by
  have h : scaled q w d ≤ 144 * 1027299 :=
    of_decide_eq_true (member_test cases
      (fun (a,b,c) => decide (scaled a b c ≤ 144 * 1027299)) (q,w,d) certificate.2.1 hcase)
  have ht := Nat.le_trans hgraph (Nat.mul_le_mul_left ((2^29 + 4)^4) h)
  omega

set_option exponentiation.threshold 270 in
/-- Prize budget consequence of the uniform count. -/
theorem budget {listSize p : Nat}
    (h : listSize ≤ 21343501361839496933251847219279510502666)
    (hp : 2^262 ≤ p) : listSize ≤ p / 2^128 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr
  exact Nat.le_trans (Nat.mul_le_mul_right (2^128) h) (Nat.le_trans (by decide) hp)

#print axioms certificate
#print axioms uniform
#print axioms budget

end ProximityGap.LadderCeiling
